#!/usr/bin/env python3
"""
Windows ME OEM Full Floppy Disk Set Builder
===========================================

Converts a Windows Millennium Edition (ME) OEM Full CD-ROM (either a `.iso`
image directly or an extracted CD-ROM folder) into a complete, bootable floppy
disk image set in either:
  - 1.68 MB Microsoft DMF FAT12 (default: boot.ima + disk 1.ima in 1.44 MB,
    disk 2..87.ima in 1.68 MB DMF — 88 disks total), OR
  - 1.44 MB standard FAT12 (boot.ima + disk 1..102.ima — 103 disks total).

Modeled directly on Microsoft's official Windows 98 FE floppy distribution layout
and verified end-to-end through full Typical and Custom (all components) setups
to the Windows ME desktop in QEMU/SeaBIOS.

How it works:
  1. Accepts either a Windows ME `.iso` (pure-Python ISO 9660 + El Torito
     reader) or an extracted folder containing `win9x/` and `[BOOT]/Boot-1.44M.img`.
  2. Builds a bootable 1.44 MB FAT12 floppy (`boot.ima`) using Windows ME's
     real-mode EBD boot sector, IO.SYS, MSDOS.SYS, COMMAND.COM, FORMAT.COM,
     FDISK.EXE, and a custom RAM-resident `BOOTMENU.COM` launcher (replacing
     Windows ME's CD-ROM-only OEMSETUP.EXE). For DMF sets, also installs
     `DMF13.COM` (a 16-bit NEC uPD765 FDC + ISA DMA Ch2 INT 13h TSR) so
     BIOSes hardcoded to 18 sectors/track (e.g. QEMU/UTM SeaBIOS) read
     21-sector DMF disks seamlessly during DOS & Mini-Windows setup.
  3. Losslessly reads Windows ME's LZX:21-compressed CAB chains (BASE2, NET3-4,
     DRIVER5-7, WIN_8-22) without decompressing or recompressing, and re-slices
     their folders into chained floppy-sized CABs.
  4. Packs loose/oversized installer files (CATALOG.CAB, W9XSETUP.BIN,
     SUBACK.BIN, SETUP.TXT, SETUP0.WAV, MINI.CAB, WIN_OL.CAB, etc.) into
     chained CABs so zero unlabeled `cab#=0` entries remain in LAYOUT*.INF.
  5. Rewrites LAYOUT.INF, LAYOUT1.INF, LAYOUT2.INF, PREDRV.INF, COPY.INF,
     COPY1.INF, and SETUPC.INF, and patches SUWIN.EXE to skip CD-ROM-only
     all-CAB preflight checks and `C:\\WINDOWS\\OPTIONS\\INSTALL` caching.
  6. Writes all disk images into the output folder labeled:
     `boot.ima`, `disk 1.ima`, `disk 2.ima`, ...

Requirements:
  - Python 3.8+ (standard library only)
  - One of: `cabextract`, `7z`/`7zz`, or Windows built-in `expand.exe` on PATH
    (used once to extract PRECOPY1.CAB for INF updates)
"""

import argparse
import dataclasses
import math
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import zlib
from typing import Dict, List, Optional, Tuple


# ---------------------------------------------------------------------------
# Constants: Floppy geometries & FAT12/DMF layout
# ---------------------------------------------------------------------------

SECTOR_SIZE = 512

# Standard 1.44 MB floppy (80 tracks x 2 heads x 18 sectors/track)
FAT144_TOTAL_SECTORS = 2880
FAT144_SPC = 1
FAT144_RESERVED = 1
FAT144_NFATS = 2
FAT144_SPF = 9
FAT144_ROOT_ENTRIES = 224
FAT144_SPT = 18
FAT144_HEADS = 2
FAT144_MEDIA = 0xF0
FAT144_ROOT_SECTORS = (FAT144_ROOT_ENTRIES * 32) // SECTOR_SIZE  # 14
FAT144_DATA_START_SECTOR = FAT144_RESERVED + FAT144_NFATS * FAT144_SPF + FAT144_ROOT_SECTORS  # 33
FAT144_DATA_SECTORS = FAT144_TOTAL_SECTORS - FAT144_DATA_START_SECTOR  # 2847
FAT144_CLUSTER_SIZE = FAT144_SPC * SECTOR_SIZE  # 512
FAT144_USABLE_BYTES = FAT144_DATA_SECTORS * SECTOR_SIZE  # 1,457,664

# Microsoft 1.68 MB DMF floppy (80 tracks x 2 heads x 21 sectors/track)
DMF_TOTAL_SECTORS = 3360
DMF_SPC = 4
DMF_RESERVED = 1
DMF_NFATS = 2
DMF_SPF = 3
DMF_ROOT_ENTRIES = 16
DMF_SPT = 21
DMF_HEADS = 2
DMF_MEDIA = 0xF0
DMF_ROOT_SECTORS = (DMF_ROOT_ENTRIES * 32) // SECTOR_SIZE  # 1
DMF_DATA_START_SECTOR = DMF_RESERVED + DMF_NFATS * DMF_SPF + DMF_ROOT_SECTORS  # 8
DMF_DATA_SECTORS = DMF_TOTAL_SECTORS - DMF_DATA_START_SECTOR  # 3352
DMF_CLUSTER_SIZE = DMF_SPC * SECTOR_SIZE  # 2048
DMF_USABLE_BYTES = (DMF_DATA_SECTORS // DMF_SPC) * DMF_CLUSTER_SIZE  # 1,716,224

# MS-CAB constants
CAB_COMP_NONE = 0x0000
CAB_COMP_MSZIP = 0x0001
IFOLD_CONTINUED_FROM_PREV = 0xFFFD
IFOLD_CONTINUED_TO_NEXT = 0xFFFE
IFOLD_CONTINUED_PREV_AND_NEXT = 0xFFFF

# Original Windows ME DOS timestamp (2000-06-08 17:00:00)
ME_DOS_DATE = ((2000 - 1980) << 9) | (6 << 5) | 8
ME_DOS_TIME = (17 << 11) | (0 << 5) | 0


# ---------------------------------------------------------------------------
# Pure-Python ISO 9660 + El Torito Extractor & Cross-Platform CAB Extractor
# ---------------------------------------------------------------------------

def _iso_read_dir_records(iso_file, extent_lba: int, data_len: int) -> List[Tuple[str, int, int, bool]]:
    """Parse ISO 9660 directory records from an extent. Returns [(name, lba, size, is_dir)]."""
    iso_file.seek(extent_lba * 2048)
    buf = iso_file.read(data_len)
    entries: List[Tuple[str, int, int, bool]] = []
    pos = 0
    while pos < len(buf):
        rec_len = buf[pos]
        if rec_len == 0:
            # Advance to next 2048-byte sector boundary
            pos = ((pos // 2048) + 1) * 2048
            continue
        rec = buf[pos : pos + rec_len]
        pos += rec_len
        if len(rec) < 34:
            continue
        lba = struct.unpack_from("<I", rec, 2)[0]
        size = struct.unpack_from("<I", rec, 10)[0]
        flags = rec[25]
        name_len = rec[32]
        raw_name = rec[33 : 33 + name_len]
        if raw_name in (b"\x00", b"\x01"):
            continue
        name = raw_name.decode("latin1").split(";")[0].rstrip(".")
        is_dir = bool(flags & 0x02)
        entries.append((name, lba, size, is_dir))
    return entries


def extract_winme_iso(iso_path: str, dest_dir: str) -> None:
    """Extract El Torito Boot-1.44M.img and WIN9X/ files from a Windows ME ISO (pure Python)."""
    win9x_out = os.path.join(dest_dir, "win9x")
    boot_out_dir = os.path.join(dest_dir, "[BOOT]")
    os.makedirs(win9x_out, exist_ok=True)
    os.makedirs(boot_out_dir, exist_ok=True)

    with open(iso_path, "rb") as iso:
        root_lba = None
        root_size = None
        boot_cat_lba = None

        for sec in range(16, 40):
            iso.seek(sec * 2048)
            vd = iso.read(2048)
            if len(vd) < 2048 or vd[1:6] != b"CD001":
                break
            vtype = vd[0]
            if vtype == 255:
                break
            elif vtype == 1:  # Primary Volume Descriptor
                root_lba = struct.unpack_from("<I", vd, 156 + 2)[0]
                root_size = struct.unpack_from("<I", vd, 156 + 10)[0]
            elif vtype == 0 and b"EL TORITO SPECIFICATION" in vd[7:39]:
                boot_cat_lba = struct.unpack_from("<I", vd, 0x47)[0]

        if root_lba is None or root_size is None:
            raise RuntimeError(f"Not a valid ISO 9660 image: {iso_path}")
        if boot_cat_lba is None:
            raise RuntimeError(f"ISO does not contain an El Torito boot image: {iso_path}")

        # Extract El Torito 1.44 MB boot image
        iso.seek(boot_cat_lba * 2048)
        cat = iso.read(2048)
        boot_ind, media_type, _, _, _, _, load_rba = struct.unpack_from("<BBHBBHI", cat, 32)
        if boot_ind != 0x88 or media_type != 2:
            raise RuntimeError(
                f"Expected 1.44 MB El Torito floppy boot entry (0x88, type=2), got ({boot_ind:#x}, type={media_type})"
            )
        iso.seek(load_rba * 2048)
        boot_img = iso.read(1474560)
        if len(boot_img) != 1474560:
            raise RuntimeError("Truncated El Torito boot image inside ISO")
        with open(os.path.join(boot_out_dir, "Boot-1.44M.img"), "wb") as bf:
            bf.write(boot_img)

        # Locate WIN9X directory (case-insensitive)
        root_entries = _iso_read_dir_records(iso, root_lba, root_size)
        win9x_rec = next((e for e in root_entries if e[3] and e[0].lower() == "win9x"), None)
        if win9x_rec is None:
            raise RuntimeError(f"Could not find WIN9X directory inside ISO: {iso_path}")

        win9x_entries = _iso_read_dir_records(iso, win9x_rec[1], win9x_rec[2])
        for name, lba, size, is_dir in win9x_entries:
            if is_dir:
                continue
            iso.seek(lba * 2048)
            with open(os.path.join(win9x_out, name), "wb") as outf:
                remaining = size
                while remaining > 0:
                    chunk = iso.read(min(1024 * 1024, remaining))
                    if not chunk:
                        break
                    outf.write(chunk)
                    remaining -= len(chunk)


def extract_cab_to_dir(cab_path: str, dest_dir: str) -> None:
    """Extract a CAB archive using cabextract, 7z/7zz, or Windows expand.exe."""
    if shutil.which("cabextract"):
        subprocess.run(["cabextract", "-q", "-d", dest_dir, cab_path], check=True)
        return
    for sz in ("7z", "7zz", "7za"):
        if shutil.which(sz):
            subprocess.run([sz, "x", "-y", f"-o{dest_dir}", cab_path], stdout=subprocess.DEVNULL, check=True)
            return
    if os.name == "nt" and shutil.which("expand"):
        subprocess.run(["expand", cab_path, "-F:*", dest_dir], stdout=subprocess.DEVNULL, check=True)
        return
    raise RuntimeError(
        "A CAB extractor (`cabextract`, `7z`, or Windows `expand.exe`) is required on PATH "
        "to extract PRECOPY1.CAB for INF updates."
    )


def _find_case_insensitive(directory: str, target_name: str) -> str:
    """Resolve a filename inside `directory` case-insensitively (for Linux/macOS/ISO casing)."""
    direct = os.path.join(directory, target_name)
    if os.path.exists(direct):
        return direct
    low = target_name.lower()
    for fn in os.listdir(directory):
        if fn.lower() == low:
            return os.path.join(directory, fn)
    raise FileNotFoundError(f"Missing required Windows ME file '{target_name}' in {directory}")


# ---------------------------------------------------------------------------
# Pure-Python FAT12 reader (for extracting files from Boot-1.44M.img)
# ---------------------------------------------------------------------------

def read_fat12_files(img_path: str) -> Tuple[bytes, Dict[str, Tuple[bytes, int, int, int]]]:
    """Read boot sector and root-directory files from a 1.44 MB FAT12 image.

    Returns:
      (boot_sector_512, {UPPER_NAME: (data, attr, dos_time, dos_date)})
    """
    img = open(img_path, "rb").read()
    boot_sec = img[:512]
    bps, spc, rsvd, nfats, root_ent, tot16, media, spf = struct.unpack_from("<HBHBHHBH", boot_sec, 11)
    fat_off = rsvd * bps
    fat = img[fat_off : fat_off + spf * bps]
    root_off = (rsvd + nfats * spf) * bps
    root_bytes = root_ent * 32
    data_off = root_off + root_bytes
    cluster_size = spc * bps

    def next_cluster(c: int) -> int:
        byte_idx = (c * 3) // 2
        val = struct.unpack_from("<H", fat, byte_idx)[0]
        return (val >> 4) if (c & 1) else (val & 0x0FFF)

    files: Dict[str, Tuple[bytes, int, int, int]] = {}
    for i in range(root_ent):
        ent = img[root_off + i * 32 : root_off + (i + 1) * 32]
        if ent[0] == 0x00:
            break
        if ent[0] == 0xE5:
            continue
        attr = ent[11]
        if attr == 0x0F or (attr & 0x08) or (attr & 0x10):
            continue
        name = ent[:8].decode("ascii", "replace").rstrip(" ")
        ext = ent[8:11].decode("ascii", "replace").rstrip(" ")
        fname = f"{name}.{ext}" if ext else name
        wtime, wdate, start_clus, fsize = struct.unpack_from("<HHHI", ent, 22)
        chunks = []
        c = start_clus
        rem = fsize
        while rem > 0 and 2 <= c < 0xFF8:
            off = data_off + (c - 2) * cluster_size
            take = min(rem, cluster_size)
            chunks.append(img[off : off + take])
            rem -= take
            c = next_cluster(c)
        files[fname.upper()] = (b"".join(chunks), attr, wtime, wdate)
    return boot_sec, files


# ---------------------------------------------------------------------------
# Pure-Python FAT12 / DMF Disk Image Writer
# ---------------------------------------------------------------------------

def _encode_83_name(filename: str) -> bytes:
    base = os.path.basename(filename).upper()
    if "." in base:
        name, ext = base.rsplit(".", 1)
    else:
        name, ext = base, ""
    if len(name) > 8 or len(ext) > 3:
        raise ValueError(f"Filename not valid 8.3 DOS name: {filename}")
    return name.ljust(8, " ").encode("ascii") + ext.ljust(3, " ").encode("ascii")


def _encode_volume_label(label: str) -> bytes:
    return label.upper()[:11].ljust(11, " ").encode("ascii")


def _build_nonsys_boot_sector(
    oem: bytes,
    spc: int,
    rsvd: int,
    nfats: int,
    root_ent: int,
    tot_sec: int,
    media: int,
    spf: int,
    spt: int,
    heads: int,
    vol_id: int,
    vol_label: bytes,
) -> bytes:
    """Create a valid non-bootable FAT12/DMF boot sector with proper BPB."""
    sec = bytearray(512)
    # JMP SHORT 0x3E; NOP
    sec[0:3] = b"\xEB\x3C\x90"
    sec[3:11] = oem[:8].ljust(8, b" ")
    struct.pack_into(
        "<HBHBHHBHHHII",
        sec,
        11,
        SECTOR_SIZE,
        spc,
        rsvd,
        nfats,
        root_ent,
        tot_sec,
        media,
        spf,
        spt,
        heads,
        0,
        0,
    )
    sec[36] = 0x00  # drive number
    sec[37] = 0x00  # reserved
    sec[38] = 0x29  # extended boot signature
    struct.pack_into("<I", sec, 39, vol_id)
    sec[43:54] = vol_label
    sec[54:62] = b"FAT12   "

    # Tiny 16-bit x86 stub at 0x3E: print message and wait for keypress, then INT 19h
    msg = b"\r\nNon-System disk or disk error\r\nReplace and press any key when ready\r\n\x00"
    code = bytearray([
        0xFA,                   # cli
        0x33, 0xC0,             # xor ax, ax
        0x8E, 0xD8,             # mov ds, ax
        0x8E, 0xD0,             # mov ss, ax
        0xBC, 0x00, 0x7C,       # mov sp, 7C00h
        0xFB,                   # sti
        0xBE, 0x60, 0x7C,       # mov si, 7C60h (message offset = 0x60)
        0xAC,                   # lodsb
        0x08, 0xC0,             # or al, al
        0x74, 0x09,             # jz wait_key
        0xB4, 0x0E,             # mov ah, 0Eh
        0xBB, 0x07, 0x00,       # mov bx, 0007h
        0xCD, 0x10,             # int 10h
        0xEB, 0xF2,             # jmp loop
        0x30, 0xE4,             # xor ah, ah
        0xCD, 0x16,             # int 16h
        0xCD, 0x19,             # int 19h
    ])
    sec[0x3E : 0x3E + len(code)] = code
    assert 0x3E + len(code) <= 0x60
    sec[0x60 : 0x60 + len(msg)] = msg
    sec[510] = 0x55
    sec[511] = 0xAA
    return bytes(sec)


def write_fat_image(
    out_path: str,
    files: List[Tuple[str, bytes, int, int, int]],
    vol_label: str,
    vol_id: int,
    dmf: bool = False,
    boot_sector_template: Optional[bytes] = None,
) -> None:
    """Write a complete 1.44 MB FAT12 or 1.68 MB DMF floppy disk image.

    `files` is a list of (filename_83, content_bytes, dos_attr, dos_time, dos_date).
    """
    lbl = _encode_volume_label(vol_label)

    if dmf:
        tot_sec = DMF_TOTAL_SECTORS
        spc = DMF_SPC
        rsvd = DMF_RESERVED
        nfats = DMF_NFATS
        spf = DMF_SPF
        root_ent = DMF_ROOT_ENTRIES
        spt = DMF_SPT
        heads = DMF_HEADS
        media = DMF_MEDIA
        oem = b"MSDMF3.2"
    else:
        tot_sec = FAT144_TOTAL_SECTORS
        spc = FAT144_SPC
        rsvd = FAT144_RESERVED
        nfats = FAT144_NFATS
        spf = FAT144_SPF
        root_ent = FAT144_ROOT_ENTRIES
        spt = FAT144_SPT
        heads = FAT144_HEADS
        media = FAT144_MEDIA
        oem = b"MSWIN4.1"

    cluster_size = spc * SECTOR_SIZE
    root_sectors = (root_ent * 32) // SECTOR_SIZE
    data_start_sec = rsvd + nfats * spf + root_sectors
    max_clusters = (tot_sec - data_start_sec) // spc

    if len(files) + 1 > root_ent:
        raise ValueError(f"Too many root directory entries ({len(files) + 1} > {root_ent}) for {out_path}")

    img = bytearray(tot_sec * SECTOR_SIZE)

    # Boot sector
    if boot_sector_template is not None:
        if dmf:
            raise ValueError("Cannot use 1.44 MB boot sector template on DMF image")
        bs = bytearray(boot_sector_template)
        struct.pack_into("<I", bs, 39, vol_id)
        bs[43:54] = lbl
        img[:512] = bs
    else:
        img[:512] = _build_nonsys_boot_sector(
            oem, spc, rsvd, nfats, root_ent, tot_sec, media, spf, spt, heads, vol_id, lbl
        )

    # FAT12 array (logical entries 0..max_clusters+1)
    fat_entries = [0] * (max_clusters + 2)
    fat_entries[0] = 0xF00 | media
    fat_entries[1] = 0xFFF

    root_off = (rsvd + nfats * spf) * SECTOR_SIZE
    data_off = data_start_sec * SECTOR_SIZE

    dir_idx = 0
    next_clus = 2

    # For bootable disks, place IO.SYS and MSDOS.SYS BEFORE the volume label entry
    # so the Win9x/ME boot loader finds IO.SYS at root dir entry 0 and cluster 2.
    def add_vol_label_entry() -> None:
        nonlocal dir_idx
        ent_off = root_off + dir_idx * 32
        img[ent_off : ent_off + 11] = lbl
        img[ent_off + 11] = 0x08  # Volume Label
        struct.pack_into("<HH", img, ent_off + 22, ME_DOS_TIME, ME_DOS_DATE)
        dir_idx += 1

    label_placed = False
    if boot_sector_template is None:
        add_vol_label_entry()
        label_placed = True

    for fname, content, attr, wtime, wdate in files:
        if not label_placed and fname.upper() not in ("IO.SYS", "MSDOS.SYS"):
            add_vol_label_entry()
            label_placed = True

        n_clus = (len(content) + cluster_size - 1) // cluster_size if len(content) > 0 else 0
        if n_clus > 0:
            if next_clus + n_clus - 2 > max_clusters:
                raise ValueError(
                    f"Disk overflow writing {fname} ({len(content)} bytes) to {out_path}: "
                    f"need cluster {next_clus + n_clus - 1}, max {max_clusters + 1}"
                )
            start_clus = next_clus
            for ci in range(n_clus):
                c = start_clus + ci
                fat_entries[c] = (c + 1) if (ci + 1 < n_clus) else 0xFFF
                chunk = content[ci * cluster_size : (ci + 1) * cluster_size]
                coff = data_off + (c - 2) * cluster_size
                img[coff : coff + len(chunk)] = chunk
            next_clus += n_clus
        else:
            start_clus = 0

        ent_off = root_off + dir_idx * 32
        img[ent_off : ent_off + 11] = _encode_83_name(fname)
        img[ent_off + 11] = attr
        struct.pack_into("<HHHI", img, ent_off + 22, wtime, wdate, start_clus, len(content))
        dir_idx += 1

    if not label_placed:
        add_vol_label_entry()

    # Encode 12-bit FAT table
    fat_bytes = bytearray(spf * SECTOR_SIZE)
    for c in range(0, len(fat_entries), 2):
        v0 = fat_entries[c] & 0xFFF
        v1 = (fat_entries[c + 1] & 0xFFF) if (c + 1 < len(fat_entries)) else 0
        packed = v0 | (v1 << 12)
        boff = (c // 2) * 3
        if boff + 3 <= len(fat_bytes):
            fat_bytes[boff] = packed & 0xFF
            fat_bytes[boff + 1] = (packed >> 8) & 0xFF
            fat_bytes[boff + 2] = (packed >> 16) & 0xFF

    for fi in range(nfats):
        foff = (rsvd + fi * spf) * SECTOR_SIZE
        img[foff : foff + len(fat_bytes)] = fat_bytes

    with open(out_path, "wb") as f:
        f.write(img)


# ---------------------------------------------------------------------------
# Pure-Python 16-bit DOS Boot Launcher (BOOTMENU.COM)
# ---------------------------------------------------------------------------

def build_bootmenu_com() -> bytes:
    """Assemble a tiny 16-bit real-mode DOS .COM program for boot.ima.

    Why: Windows ME's CD-ROM OEMSETUP.EXE has a bug when no CD-ROM/MSCDEX is
    present (it loops indefinitely calling INT 2Fh/AX=150Bh with an underflowed
    drive index). A RAM-resident .COM launcher cleanly:
      1. Shrinks its own memory block to 1 KB so >600 KB remains free for Setup.
      2. Offers [ENTER] to start Windows Me Setup or [F] to exit to DOS for
         FDISK / FORMAT C: on blank hard disks.
      3. Prompts the user to swap in "Windows Me Disk 1", checks for
         A:\\SETUP.EXE (re-prompting if missing), and EXECs A:\\SETUP.EXE
         directly from RAM without triggering COMMAND.COM's batch-file prompt.
    """
    code = bytearray()
    labels: Dict[str, int] = {}
    fixups: List[Tuple[int, str, str]] = []  # (offset, label, kind: 'abs16'|'rel8')

    ORG = 0x0100

    def label(name: str) -> None:
        labels[name] = ORG + len(code)

    def emit(*bs: int) -> None:
        code.extend(bs)

    def emit_abs16(target: str) -> None:
        fixups.append((len(code), target, "abs16"))
        code.extend(b"\x00\x00")

    def emit_rel8(op: int, target: str) -> None:
        code.append(op)
        fixups.append((len(code), target, "rel8"))
        code.append(0)

    # --- Entry point at 0100h (CS=DS=ES=SS=PSP) ---
    # mov sp, 0x07FE
    emit(0xBC, 0xFE, 0x07)
    # mov ah, 0x4A; mov bx, 0x0080; int 0x21  (shrink MCB to 2 KB)
    emit(0xB4, 0x4A, 0xBB, 0x80, 0x00, 0xCD, 0x21)

    # Clear screen: mov ax, 0x0003; int 0x10
    emit(0xB8, 0x03, 0x00, 0xCD, 0x10)

    # Print welcome banner: mov ah, 0x09; mov dx, offset msg_welcome; int 0x21
    emit(0xB4, 0x09, 0xBA); emit_abs16("msg_welcome"); emit(0xCD, 0x21)

    # Wait for ENTER (0x0D) or 'F'/'f'/ESC (0x1B)
    label("wait_menu")
    emit(0x30, 0xE4, 0xCD, 0x16)       # xor ah, ah; int 16h
    emit(0x3C, 0x0D)                   # cmp al, 0x0D (ENTER)
    emit_rel8(0x74, "prompt_d1")       # je prompt_d1
    emit(0x3C, 0x1B)                   # cmp al, 0x1B (ESC)
    emit_rel8(0x74, "exit_dos")        # je exit_dos
    emit(0x0C, 0x20)                   # or al, 0x20 (lowercase)
    emit(0x3C, ord("f"))               # cmp al, 'f'
    emit_rel8(0x74, "exit_dos")        # je exit_dos
    emit_rel8(0xEB, "wait_menu")       # jmp wait_menu

    # Disk 1 prompt loop
    label("prompt_d1")
    emit(0xB4, 0x09, 0xBA); emit_abs16("msg_insert_d1"); emit(0xCD, 0x21)

    label("wait_d1_key")
    emit(0x30, 0xE4, 0xCD, 0x16)       # xor ah, ah; int 16h
    emit(0x3C, 0x1B)                   # cmp al, 0x1B (ESC)
    emit_rel8(0x74, "exit_dos")        # je exit_dos
    emit(0x3C, 0x0D)                   # cmp al, 0x0D (ENTER)
    emit_rel8(0x75, "wait_d1_key")     # jne wait_d1_key

    # Flush DOS disk buffers: mov ah, 0x0D; int 0x21
    emit(0xB4, 0x0D, 0xCD, 0x21)
    # Check A:\SETUP.EXE exists: mov ax, 0x4300; mov dx, offset str_setup; int 0x21
    emit(0xB8, 0x00, 0x43, 0xBA); emit_abs16("str_setup"); emit(0xCD, 0x21)
    emit_rel8(0x73, "run_setup")       # jnc run_setup

    # Not found -> print error and re-prompt
    emit(0xB4, 0x09, 0xBA); emit_abs16("msg_not_found"); emit(0xCD, 0x21)
    emit_rel8(0xEB, "wait_d1_key")     # jmp wait_d1_key

    # EXEC A:\SETUP.EXE via INT 21h / AX=4B00h
    label("run_setup")
    # Fill CS segment into exec_pb (at +4, +8, +12)
    emit(0x8C, 0xC8)                   # mov ax, cs
    emit(0xA3); emit_abs16("pb_cmd_seg")
    emit(0xA3); emit_abs16("pb_fcb1_seg")
    emit(0xA3); emit_abs16("pb_fcb2_seg")
    # mov bx, offset exec_pb; mov dx, offset str_setup; mov ax, 0x4B00; int 0x21
    emit(0xBB); emit_abs16("exec_pb")
    emit(0xBA); emit_abs16("str_setup")
    emit(0xB8, 0x00, 0x4B, 0xCD, 0x21)
    # Exit cleanly if SETUP returns: mov ax, 0x4C00; int 0x21
    emit(0xB8, 0x00, 0x4C, 0xCD, 0x21)

    # Exit to DOS with helpful instructions
    label("exit_dos")
    emit(0xB4, 0x09, 0xBA); emit_abs16("msg_dos_hint"); emit(0xCD, 0x21)
    emit(0xB8, 0x00, 0x4C, 0xCD, 0x21)

    # --- Data section ---
    label("str_setup")
    code.extend(b"A:\\SETUP.EXE\x00")

    label("cmd_tail")
    code.extend(b"\x00\r")

    label("exec_pb")
    code.extend(struct.pack("<H", 0))  # wEnvSeg = 0 (inherit)
    emit_abs16("cmd_tail")
    label("pb_cmd_seg")
    code.extend(b"\x00\x00")
    code.extend(struct.pack("<H", 0x005C))
    label("pb_fcb1_seg")
    code.extend(b"\x00\x00")
    code.extend(struct.pack("<H", 0x006C))
    label("pb_fcb2_seg")
    code.extend(b"\x00\x00")

    label("msg_welcome")
    code.extend((
        "========================================================================\r\n"
        "                 Microsoft Windows Me Floppy Setup\r\n"
        "========================================================================\r\n"
        "\r\n"
        "  [ENTER]  Start Windows Me Setup (from Setup Disk 1)\r\n"
        "  [F]      Exit to DOS prompt (run FDISK / FORMAT C: for a new drive)\r\n"
        "\r\n"
        "Make your selection: $"
    ).encode("ascii"))

    label("msg_insert_d1")
    code.extend((
        "\r\n\r\n"
        "Remove the Boot Disk, insert \"Windows Me Disk 1\" into drive A:,\r\n"
        "and press ENTER to start Setup (or ESC to quit to DOS)...\r\n$"
    ).encode("ascii"))

    label("msg_not_found")
    code.extend((
        "A:\\SETUP.EXE was not found in drive A:.\r\n"
        "Please insert \"Windows Me Disk 1\" into drive A: and press ENTER...\r\n$"
    ).encode("ascii"))

    label("msg_dos_hint")
    code.extend((
        "\r\n\r\n"
        "To prepare a blank hard disk, run FDISK, reboot, and run FORMAT C:.\r\n"
        "When ready, insert Disk 1 into drive A: and run A:\\SETUP.EXE.\r\n$"
    ).encode("ascii"))

    # Apply fixups
    for off, target, kind in fixups:
        taddr = labels[target]
        if kind == "abs16":
            struct.pack_into("<H", code, off, taddr)
        elif kind == "rel8":
            rel = taddr - (ORG + off + 1)
            if not (-128 <= rel <= 127):
                raise RuntimeError(f"rel8 jump out of range to {target}: {rel}")
            code[off] = rel & 0xFF

    if len(code) > 0x0600:
        raise RuntimeError(f"BOOTMENU.COM exceeded 2 KB memory block ({len(code)} bytes)")
    return bytes(code)


def build_dmf13_com() -> bytes:
    """Assemble a tiny 16-bit real-mode DOS TSR (DMF13.COM) that hooks INT 13h
    for Drive A: (DL=0) and reads 21-sector Microsoft DMF tracks directly via
    the NEC uPD765 Floppy Disk Controller (0x3F2-0x3F7) + ISA DMA Channel 2
    whenever the system BIOS INT 13h rejects sectors 19..21 (e.g., SeaBIOS/QEMU
    and other BIOSes hardcoded to 18 sectors/track for 1.44 MB drives).

    All normal 1.44 MB reads (sectors 1..18) and DMF-capable BIOSes pass
    through the original BIOS INT 13h untouched.
    """
    code = bytearray()
    labels: Dict[str, int] = {}
    fixups: List[Tuple[int, str, str]] = []  # (offset, label, 'abs16'|'rel8'|'rel16')
    ORG = 0x0100

    def lbl(name: str) -> None:
        labels[name] = ORG + len(code)

    def em(*bs: int) -> None:
        code.extend(bs)

    def abs16(target: str) -> None:
        fixups.append((len(code), target, "abs16"))
        code.extend(b"\x00\x00")

    def rel8(op: int, target: str) -> None:
        code.append(op)
        fixups.append((len(code), target, "rel8"))
        code.append(0)

    def rel16(op: int, target: str) -> None:
        code.append(op)
        fixups.append((len(code), target, "rel16"))
        code.extend(b"\x00\x00")

    # Entry point: jump to one-time installer
    rel16(0xE9, "install")

    # --- Resident data ---
    lbl("old13_off"); em(0, 0)
    lbl("old13_seg"); em(0, 0)
    lbl("saved_al");  em(0)
    lbl("cur_cyl");   em(0)
    lbl("cur_head");  em(0)
    lbl("cur_sec");   em(0)
    lbl("rem_cnt");   em(0)
    lbl("retries");   em(0)
    lbl("dst_off");   em(0, 0)
    lbl("dst_seg");   em(0, 0)
    lbl("dma_lo");    em(0)
    lbl("dma_hi");    em(0)
    lbl("dma_page");  em(0)
    lbl("dma_off");   em(0, 0)

    # --- Resident INT 13h ISR ---
    lbl("int13_isr")
    # Only intercept Drive A (DL == 0), Read Sectors (AH == 02h)
    em(0x80, 0xFA, 0x00)               # cmp dl, 0
    rel8(0x75, "chain_old")            # jne chain_old
    em(0x80, 0xFC, 0x02)               # cmp ah, 2
    rel8(0x75, "chain_old")            # jne chain_old

    # Check if (CL & 0x3F) + AL - 1 > 18 (i.e. touches DMF sectors 19..21)
    em(0x50, 0x51, 0x80, 0xE1, 0x3F, 0x00, 0xC8, 0x3C, 0x13, 0x59, 0x58)
    rel8(0x76, "chain_old")            # jbe chain_old (all sectors <= 18)

    # Try original BIOS INT 13h first (native speed on DMF-capable BIOSes)
    em(0x50, 0x9C, 0x2E, 0xFF, 0x1E); abs16("old13_off")
    rel8(0x72, "bios_failed")          # jc bios_failed
    em(0x83, 0xC4, 0x02, 0xF8, 0xCA, 0x02, 0x00)  # add sp, 2; clc; retf 2

    lbl("chain_old")
    em(0x2E, 0xFF, 0x2E); abs16("old13_off")  # jmp far cs:[old13_off]

    lbl("bios_failed")
    em(0x58)                           # pop ax (restore original AH=02, AL=count)
    em(0x53, 0x51, 0x52, 0x56, 0x57, 0x1E, 0x06)  # push bx,cx,dx,si,di,ds,es
    em(0x0E, 0x1F)                     # push cs; pop ds
    em(0xA2); abs16("saved_al")
    em(0xA2); abs16("rem_cnt")
    em(0x88, 0x2E); abs16("cur_cyl")
    em(0x88, 0x36); abs16("cur_head")
    em(0x88, 0xC8, 0x24, 0x3F)
    em(0xA2); abs16("cur_sec")
    em(0x89, 0x1E); abs16("dst_off")
    em(0x8C, 0x06); abs16("dst_seg")

    # Ensure Drive A motor is on, update BDA motor status/timeout, CCR=500kbps
    em(0xB8, 0x40, 0x00, 0x8E, 0xC0)   # mov ax, 0040h; mov es, ax
    em(0x26, 0x80, 0x0E, 0x3F, 0x00, 0x01)  # or byte es:[003Fh], 01h (motor A on)
    em(0x26, 0xC6, 0x06, 0x40, 0x00, 0x25)  # mov byte es:[0040h], 25h
    em(0xBA, 0xF2, 0x03, 0xB0, 0x1C, 0xEE)  # DOR = 0x1C (Motor A, DMA/IRQ, Reset=1, Drv 0)
    em(0xBA, 0xF7, 0x03, 0xB0, 0x00, 0xEE)  # CCR = 0x00 (500 kbps HD)

    # Seek to cur_cyl
    rel16(0xE8, "do_seek")

    # Loop: read 1 sector (512 bytes) at a time with up to 3 retries
    lbl("sec_loop")
    em(0x80, 0x3E); abs16("rem_cnt"); em(0x00)
    em(0x0F); rel16(0x84, "sec_done")

    em(0xC6, 0x06); abs16("retries"); em(0x03)

    lbl("sec_try")
    # Program 8237A ISA DMA Channel 2 for 512-byte transfer (FDC -> CS:dma_off)
    em(0xFA)                           # cli
    em(0xB0, 0x06, 0xE6, 0x0A)         # mask ch 2
    em(0xB0, 0x00, 0xE6, 0x0C)         # clear flip-flop
    em(0xA0); abs16("dma_lo");   em(0xE6, 0x04)
    em(0xA0); abs16("dma_hi");   em(0xE6, 0x04)
    em(0xA0); abs16("dma_page"); em(0xE6, 0x81)
    em(0xB0, 0x00, 0xE6, 0x0C)         # clear flip-flop
    em(0xB0, 0xFF, 0xE6, 0x05)         # count lo = 0xFF (511)
    em(0xB0, 0x01, 0xE6, 0x05)         # count hi = 0x01
    em(0xB0, 0x46, 0xE6, 0x0B)         # single, inc, write-to-mem, ch 2
    em(0xB0, 0x02, 0xE6, 0x0A)         # unmask ch 2
    em(0xFB)                           # sti

    rel16(0xE8, "clear_irq6")
    # NEC 765 Read Data (MFM): 0x46, (H<<2)|0, C, H, R, N=2, EOT=21(0x15), GPL=0x0C, DTL=0xFF
    em(0xB0, 0x46); rel16(0xE8, "fdc_write")
    em(0xA0); abs16("cur_head"); em(0xC0, 0xE0, 0x02); rel16(0xE8, "fdc_write")
    em(0xA0); abs16("cur_cyl");  rel16(0xE8, "fdc_write")
    em(0xA0); abs16("cur_head"); rel16(0xE8, "fdc_write")
    em(0xA0); abs16("cur_sec");  rel16(0xE8, "fdc_write")
    em(0xB0, 0x02); rel16(0xE8, "fdc_write")
    em(0xB0, 0x15); rel16(0xE8, "fdc_write")  # EOT = 21 (DMF)
    em(0xB0, 0x0C); rel16(0xE8, "fdc_write")  # GPL = 0x0C (DMF)
    em(0xB0, 0xFF); rel16(0xE8, "fdc_write")  # DTL = 0xFF

    rel16(0xE8, "wait_irq6")
    # Read 7 result bytes: ST0, ST1, ST2, C, H, R, N
    rel16(0xE8, "fdc_read"); em(0x88, 0xC3)   # bl = ST0
    rel16(0xE8, "fdc_read"); em(0x88, 0xC7)   # bh = ST1
    rel16(0xE8, "fdc_read"); em(0x08, 0xC7)   # bh |= ST2
    em(0xB9, 0x04, 0x00)
    lbl("res_loop")
    rel16(0xE8, "fdc_read")
    em(0xE2); fixups.append((len(code), "res_loop", "rel8")); code.append(0)

    # Check (ST0 & 0xC0) == 0 and (ST1 | ST2) == 0
    em(0xF6, 0xC3, 0xC0)               # test bl, 0xC0
    rel8(0x75, "sec_retry")
    em(0x08, 0xFF)                     # or bh, bh
    rel8(0x75, "sec_retry")

    # Success: copy 512 bytes CS:[dma_off] -> [dst_seg]:[dst_off]
    em(0x8B, 0x36); abs16("dma_off")
    em(0x8B, 0x3E); abs16("dst_off")
    em(0x8E, 0x06); abs16("dst_seg")
    em(0xB9, 0x00, 0x01)               # 256 words = 512 bytes
    em(0xFC, 0xF3, 0xA5)               # cld; rep movsw
    em(0x81, 0x06); abs16("dst_off"); em(0x00, 0x02)
    em(0xFE, 0x06); abs16("cur_sec")
    em(0xFE, 0x0E); abs16("rem_cnt")
    rel16(0xE9, "sec_loop")

    lbl("sec_retry")
    em(0xFE, 0x0E); abs16("retries")
    rel8(0x74, "fdc_err")
    # Recalibrate (0x07, 0) and re-seek before retrying
    rel16(0xE8, "clear_irq6")
    em(0xB0, 0x07); rel16(0xE8, "fdc_write")
    em(0xB0, 0x00); rel16(0xE8, "fdc_write")
    rel16(0xE8, "wait_irq6")
    em(0xB0, 0x08); rel16(0xE8, "fdc_write")
    rel16(0xE8, "fdc_read")
    rel16(0xE8, "fdc_read")
    rel16(0xE8, "do_seek")
    rel16(0xE9, "sec_try")

    lbl("sec_done")
    em(0xB8, 0x40, 0x00, 0x8E, 0xC0)
    em(0x26, 0xC6, 0x06, 0x40, 0x00, 0x25)
    em(0xA0); abs16("saved_al")
    em(0xB4, 0x00)
    em(0x07, 0x1F, 0x5F, 0x5E, 0x5A, 0x59, 0x5B)
    em(0xF8, 0xCA, 0x02, 0x00)

    lbl("fdc_err")
    em(0xB8, 0x00, 0x04)               # AH=04h (sector not found)
    em(0x07, 0x1F, 0x5F, 0x5E, 0x5A, 0x59, 0x5B)
    em(0xF9, 0xCA, 0x02, 0x00)

    # --- Helpers ---
    lbl("do_seek")
    rel16(0xE8, "clear_irq6")
    em(0xB0, 0x0F); rel16(0xE8, "fdc_write")
    em(0xA0); abs16("cur_head"); em(0xC0, 0xE0, 0x02); rel16(0xE8, "fdc_write")
    em(0xA0); abs16("cur_cyl");  rel16(0xE8, "fdc_write")
    rel16(0xE8, "wait_irq6")
    em(0xB0, 0x08); rel16(0xE8, "fdc_write")
    rel16(0xE8, "fdc_read")
    rel16(0xE8, "fdc_read")
    em(0xC3)

    lbl("clear_irq6")
    em(0x06, 0x50, 0xB8, 0x40, 0x00, 0x8E, 0xC0)
    em(0x26, 0x80, 0x26, 0x3E, 0x00, 0x7F)
    em(0x58, 0x07, 0xC3)

    lbl("wait_irq6")
    em(0x06, 0x50, 0xFB, 0xB8, 0x40, 0x00, 0x8E, 0xC0)
    lbl("w6_spin")
    em(0x26, 0xF6, 0x06, 0x3E, 0x00, 0x80)
    rel8(0x74, "w6_spin")
    em(0x58, 0x07, 0xC3)

    lbl("fdc_write")
    em(0x50, 0x52, 0xBA, 0xF4, 0x03)
    lbl("fw_wait")
    em(0xEC, 0x24, 0xC0, 0x3C, 0x80)
    rel8(0x75, "fw_wait")
    em(0x5A, 0x58, 0x52, 0xBA, 0xF5, 0x03, 0xEE, 0x5A, 0xC3)

    lbl("fdc_read")
    em(0x52, 0xBA, 0xF4, 0x03)
    lbl("fr_wait")
    em(0xEC, 0x24, 0xC0, 0x3C, 0xC0)
    rel8(0x75, "fr_wait")
    em(0xBA, 0xF5, 0x03, 0xEC, 0x5A, 0xC3)

    # 1024-byte raw bounce buffer guarantees a 512-byte slice not crossing a 64 KB DMA boundary
    lbl("bounce_raw")
    code.extend(b"\x00" * 1024)
    lbl("resident_end")

    # --- One-time Installer (discarded on TSR exit) ---
    lbl("install")
    em(0x8C, 0xC8, 0x89, 0xC2, 0xC1, 0xE0, 0x04, 0xC1, 0xEA, 0x0C)
    em(0xBB); abs16("bounce_raw")
    em(0x01, 0xD8, 0x80, 0xD2, 0x00, 0x3D, 0x00, 0xFE)
    rel8(0x76, "dma_ok")
    em(0x05, 0x00, 0x02, 0x80, 0xD2, 0x00, 0x81, 0xC3, 0x00, 0x02)
    lbl("dma_ok")
    em(0xA2); abs16("dma_lo")
    em(0x88, 0x26); abs16("dma_hi")
    em(0x88, 0x16); abs16("dma_page")
    em(0x89, 0x1E); abs16("dma_off")

    em(0xB8, 0x13, 0x35, 0xCD, 0x21)   # GET INT 13h
    em(0x89, 0x1E); abs16("old13_off")
    em(0x8C, 0x06); abs16("old13_seg")

    em(0xBA); abs16("int13_isr")
    em(0xB8, 0x13, 0x25, 0xCD, 0x21)   # SET INT 13h

    em(0xBA); abs16("resident_end")
    em(0x83, 0xC2, 0x0F, 0xC1, 0xEA, 0x04)
    em(0xB8, 0x00, 0x31, 0xCD, 0x21)   # TSR exit

    for off, target, kind in fixups:
        t = labels[target]
        if kind == "abs16":
            struct.pack_into("<H", code, off, t)
        elif kind == "rel8":
            rel = t - (ORG + off + 1)
            if not (-128 <= rel <= 127):
                raise RuntimeError(f"DMF13 rel8 out of range to {target}: {rel}")
            code[off] = rel & 0xFF
        elif kind == "rel16":
            rel = t - (ORG + off + 2)
            struct.pack_into("<h", code, off, rel)
    return bytes(code)


# ---------------------------------------------------------------------------
# MS-CAB Data Structures, Lossless Reader, MSZIP/Stored Builder & Slicer
# ---------------------------------------------------------------------------

def cab_csum(data: bytes, seed: int = 0) -> int:
    """Microsoft CAB CFDATA checksum algorithm."""
    csum = seed
    n = len(data)
    limit = n & ~3
    for i in range(0, limit, 4):
        csum ^= struct.unpack_from("<I", data, i)[0]
    rem = n - limit
    if rem == 3:
        csum ^= (data[limit] << 16) | (data[limit + 1] << 8) | data[limit + 2]
    elif rem == 2:
        csum ^= (data[limit] << 8) | data[limit + 1]
    elif rem == 1:
        csum ^= data[limit]
    return csum & 0xFFFFFFFF


@dataclasses.dataclass
class CabFileEntry:
    name: str
    cb_file: int
    uoff: int
    date: int
    time: int
    attribs: int


@dataclasses.dataclass
class CFDataBlock:
    ab: bytes
    cb_uncomp: int


@dataclasses.dataclass
class LogicalFolder:
    group: str
    comp_type: int
    blocks: List[CFDataBlock]
    files: List[CabFileEntry]

    def total_uncomp(self) -> int:
        return sum(b.cb_uncomp for b in self.blocks)


def read_cab_chain(cab_specs: List[Tuple[str, str]]) -> List[LogicalFolder]:
    """Read a chain of CAB files and merge any cross-cabinet folders back into
    intact LogicalFolder objects (preserving original LZX:21 compressed blocks).

    `cab_specs` is a list of (group_prefix, cab_path).
    """
    logical_folders: List[LogicalFolder] = []

    for group, path in cab_specs:
        d = open(path, "rb").read()
        sig, r1, cb_cab, r2, coff_files, r3, v_min, v_maj, c_folders, c_files, flags, set_id, i_cab = struct.unpack_from(
            "<4sIIIIIBBHHHHH", d, 0
        )
        if sig != b"MSCF":
            raise ValueError(f"Not a valid MSCF cabinet: {path}")
        off = 36
        cb_f_res = cb_d_res = 0
        if flags & 4:
            cb_h_res, cb_f_res, cb_d_res = struct.unpack_from("<HBB", d, off)
            off += 4 + cb_h_res

        def _rcstr(o: int) -> Tuple[str, int]:
            e = d.index(b"\x00", o)
            return d[o:e].decode("ascii"), e + 1

        if flags & 1:
            _, off = _rcstr(off)
            _, off = _rcstr(off)
        if flags & 2:
            _, off = _rcstr(off)
            _, off = _rcstr(off)

        raw_folders = []
        for _ in range(c_folders):
            start, nblk, comp = struct.unpack_from("<IHH", d, off)
            off += 8 + cb_f_res
            blocks: List[CFDataBlock] = []
            p = start
            for _ in range(nblk):
                _csum, cb_data, cb_uncomp = struct.unpack_from("<IHH", d, p)
                ab = d[p + 8 + cb_d_res : p + 8 + cb_d_res + cb_data]
                blocks.append(CFDataBlock(ab=ab, cb_uncomp=cb_uncomp))
                p += 8 + cb_d_res + cb_data
            raw_folders.append((comp, blocks))

        # Parse CFFILE entries
        off = coff_files
        files_by_local: Dict[int, List[CabFileEntry]] = {}
        cont_prev_files: List[CabFileEntry] = []
        cont_next_files: List[CabFileEntry] = []
        cont_both_files: List[CabFileEntry] = []
        for _ in range(c_files):
            cb_file, uoff, i_folder, date, time, attribs = struct.unpack_from("<IIHHHH", d, off)
            off += 16
            end = d.index(b"\x00", off)
            name = d[off:end].decode("ascii")
            off = end + 1
            fe = CabFileEntry(name=name, cb_file=cb_file, uoff=uoff, date=date, time=time, attribs=attribs)
            if i_folder == IFOLD_CONTINUED_FROM_PREV:
                cont_prev_files.append(fe)
            elif i_folder == IFOLD_CONTINUED_TO_NEXT:
                cont_next_files.append(fe)
            elif i_folder == IFOLD_CONTINUED_PREV_AND_NEXT:
                cont_both_files.append(fe)
            else:
                files_by_local.setdefault(i_folder, []).append(fe)

        folder0_is_cont = bool(cont_prev_files or cont_both_files)

        for fi, (comp, blocks) in enumerate(raw_folders):
            if fi == 0 and folder0_is_cont:
                # Merge onto previous logical folder!
                prev_lf = logical_folders[-1]
                assert prev_lf.comp_type == comp
                if prev_lf.blocks and prev_lf.blocks[-1].cb_uncomp == 0:
                    # Rejoin split CFDATA block across original CD CAB boundary
                    part1 = prev_lf.blocks.pop()
                    part2 = blocks[0]
                    merged_blk = CFDataBlock(ab=part1.ab + part2.ab, cb_uncomp=part2.cb_uncomp)
                    prev_lf.blocks.append(merged_blk)
                    prev_lf.blocks.extend(blocks[1:])
                else:
                    prev_lf.blocks.extend(blocks)
                # All files of prev_lf were already added when prev_lf started in its first CAB!
                # Verify consistency:
                existing_keys = {(f.name.lower(), f.uoff) for f in prev_lf.files}
                for fe in cont_prev_files + cont_both_files:
                    if (fe.name.lower(), fe.uoff) not in existing_keys:
                        prev_lf.files.append(fe)
                        existing_keys.add((fe.name.lower(), fe.uoff))
            else:
                f_list = list(files_by_local.get(fi, []))
                if fi == c_folders - 1 and cont_next_files:
                    f_list.extend(cont_next_files)
                logical_folders.append(
                    LogicalFolder(group=group, comp_type=comp, blocks=blocks, files=f_list)
                )

    # Sanity check: no remaining partial (cb_uncomp == 0) blocks!
    for lf in logical_folders:
        for blk in lf.blocks:
            if blk.cb_uncomp == 0:
                raise RuntimeError(f"Unmerged partial CFDATA block in group {lf.group}")
    return logical_folders


def build_mszip_folder(
    group: str,
    file_items: List[Tuple[str, bytes, int, int, int]],
) -> LogicalFolder:
    """Create a LogicalFolder compressed with MSZIP (0x0001)."""
    stream = bytearray()
    entries: List[CabFileEntry] = []
    for name, data, date, time, attribs in file_items:
        entries.append(
            CabFileEntry(name=name, cb_file=len(data), uoff=len(stream), date=date, time=time, attribs=attribs)
        )
        stream.extend(data)

    blocks: List[CFDataBlock] = []
    pos = 0
    n = len(stream)
    while pos < n:
        chunk_len = min(32768, n - pos)
        chunk = bytes(stream[pos : pos + chunk_len])
        co = zlib.compressobj(9, zlib.DEFLATED, -15)
        comp = b"CK" + co.compress(chunk) + co.flush()
        # FDI enforces max MSZIP CFDATA cbData <= 32768 + 12 (32780)
        if len(comp) > 32780:
            # Fallback to slightly smaller uncompressed chunk using stored deflate
            chunk_len = min(32700, n - pos)
            chunk = bytes(stream[pos : pos + chunk_len])
            co = zlib.compressobj(0, zlib.DEFLATED, -15)
            comp = b"CK" + co.compress(chunk) + co.flush()
        blocks.append(CFDataBlock(ab=comp, cb_uncomp=chunk_len))
        pos += chunk_len

    return LogicalFolder(group=group, comp_type=CAB_COMP_MSZIP, blocks=blocks, files=entries)


def build_stored_folder(
    group: str,
    file_items: List[Tuple[str, bytes, int, int, int]],
) -> LogicalFolder:
    """Create an uncompressed (NONE = 0x0000) LogicalFolder (ideal for already-compressed CABs)."""
    stream = bytearray()
    entries: List[CabFileEntry] = []
    for name, data, date, time, attribs in file_items:
        entries.append(
            CabFileEntry(name=name, cb_file=len(data), uoff=len(stream), date=date, time=time, attribs=attribs)
        )
        stream.extend(data)

    blocks: List[CFDataBlock] = []
    for pos in range(0, len(stream), 32768):
        chunk = bytes(stream[pos : pos + 32768])
        blocks.append(CFDataBlock(ab=chunk, cb_uncomp=len(chunk)))

    return LogicalFolder(group=group, comp_type=CAB_COMP_NONE, blocks=blocks, files=entries)


@dataclasses.dataclass
class FolderSlice:
    lf: LogicalFolder
    blocks: List[CFDataBlock]  # exact CFDATA blocks for this cabinet (last may have cb_uncomp=0)
    from_prev: bool            # True if this slice continues a folder from the previous CAB
    to_next: bool              # True if this slice continues into the next CAB
    u_cab0_end: int            # uncompressed byte boundary of CAB_0 of this folder (0 if not split or if CAB_0 had only partial block)


@dataclasses.dataclass
class BuiltCab:
    cab_num: int       # 1-based cab# for [SourceDisksNames]
    disk_num: int      # 1-based disk#
    filename: str      # e.g. BASE5.CAB
    group: str         # e.g. BASE
    set_id: int
    i_cab: int         # 0-based index within set_id chain
    slices: List[FolderSlice]
    prev_cab: Optional[Tuple[str, str]] = None
    next_cab: Optional[Tuple[str, str]] = None
    raw_bytes: bytes = b""
    first_files: List[str] = dataclasses.field(default_factory=list)


def _slice_files(fs: FolderSlice, local_folder_idx: int) -> List[Tuple[CabFileEntry, int]]:
    """Return list of (CabFileEntry, iFolder) for a FolderSlice following exact MS-CAB / FDI rules."""
    if not fs.from_prev and not fs.to_next:
        return [(f, local_folder_idx) for f in fs.lf.files]

    result: List[Tuple[CabFileEntry, int]] = []
    for f in fs.lf.files:
        f_end = f.uoff + f.cb_file
        finished_in_cab0 = (fs.u_cab0_end > 0) and (f_end <= fs.u_cab0_end)
        if not fs.from_prev:
            # First CAB of a split folder
            if finished_in_cab0:
                result.append((f, local_folder_idx))
            else:
                result.append((f, IFOLD_CONTINUED_TO_NEXT))
        else:
            # Middle or final CAB of a split folder: only files not finished in CAB_0
            if finished_in_cab0:
                continue
            ifold = IFOLD_CONTINUED_PREV_AND_NEXT if fs.to_next else IFOLD_CONTINUED_FROM_PREV
            result.append((f, ifold))
    return result


def _cffile_table_size(lf: LogicalFolder, from_prev: bool, u_cab0_end: int) -> int:
    """Exact byte size of CFFILE entries for a slice of `lf`."""
    total = 0
    for f in lf.files:
        if from_prev and (u_cab0_end > 0) and (f.uoff + f.cb_file <= u_cab0_end):
            continue
        total += 16 + len(f.name) + 1
    return total


def serialize_cab(bc: BuiltCab) -> bytes:
    """Serialize a BuiltCab into exact MSCF binary format."""
    flags = 0
    extra = bytearray()
    if bc.prev_cab is not None:
        flags |= 1
        extra.extend(bc.prev_cab[0].encode("ascii") + b"\x00")
        extra.extend(bc.prev_cab[1].encode("ascii") + b"\x00")
    if bc.next_cab is not None:
        flags |= 2
        extra.extend(bc.next_cab[0].encode("ascii") + b"\x00")
        extra.extend(bc.next_cab[1].encode("ascii") + b"\x00")

    c_folders = len(bc.slices)
    all_file_entries: List[Tuple[CabFileEntry, int]] = []
    for fi, fs in enumerate(bc.slices):
        all_file_entries.extend(_slice_files(fs, fi))
    c_files = len(all_file_entries)

    coff_files = 36 + len(extra) + 8 * c_folders
    cffile_buf = bytearray()
    for fe, ifold in all_file_entries:
        cffile_buf.extend(struct.pack("<IIHHHH", fe.cb_file, fe.uoff, ifold, fe.date, fe.time, fe.attribs))
        cffile_buf.extend(fe.name.encode("ascii") + b"\x00")

    data_start = coff_files + len(cffile_buf)
    folder_table = bytearray()
    cfdata_buf = bytearray()
    cur_data_off = data_start
    for fs in bc.slices:
        blks = fs.blocks
        folder_table.extend(struct.pack("<IHH", cur_data_off, len(blks), fs.lf.comp_type))
        for blk in blks:
            cb_data = len(blk.ab)
            cb_uncomp = blk.cb_uncomp
            csum = cab_csum(blk.ab, cab_csum(struct.pack("<HH", cb_data, cb_uncomp)))
            cfdata_buf.extend(struct.pack("<IHH", csum, cb_data, cb_uncomp))
            cfdata_buf.extend(blk.ab)
            cur_data_off += 8 + cb_data

    cb_cab = cur_data_off
    header = struct.pack(
        "<4sIIIIIBBHHHHH",
        b"MSCF",
        0,
        cb_cab,
        0,
        coff_files,
        0,
        3,  # versionMinor
        1,  # versionMajor
        c_folders,
        c_files,
        flags,
        bc.set_id,
        bc.i_cab,
    )
    out = bytes(header) + bytes(extra) + bytes(folder_table) + bytes(cffile_buf) + bytes(cfdata_buf)
    assert len(out) == cb_cab
    return out


def _cab_filename(group: str, cab_num: int) -> str:
    # Ensure strict 8.3 DOS filenames for every cab number (even >= 100)
    if group == "PRECOPY":
        return f"PRECOPY{cab_num}.CAB"
    elif group == "CATALOG":
        return f"CAT{cab_num}.CAB"
    elif group == "BASE":
        return f"BASE{cab_num}.CAB"
    elif group == "NET":
        return f"NET{cab_num}.CAB"
    elif group == "DRIVER":
        return f"DRIVER{cab_num}.CAB" if cab_num < 100 else f"DRV_{cab_num}.CAB"
    elif group == "WIN_":
        return f"WIN_{cab_num}.CAB"
    else:
        return f"{group}{cab_num}.CAB"


def pack_folder_chain(
    folders: List[LogicalFolder],
    start_cab_num: int,
    start_disk_num: int,
    first_disk_budget: int,
    subsequent_disk_budget: int,
    set_id: int,
    cluster_size: int = DMF_CLUSTER_SIZE,
    first_disk_cluster_size: Optional[int] = None,
) -> Tuple[List[BuiltCab], int, int]:
    """Pack a sequence of LogicalFolders into chained CABs across disks.

    Respects group boundaries (starts a new CAB on the SAME disk when group
    changes, matching Microsoft's Windows 98 FE floppy layout) and splits
    folders across cabinet boundaries with a partial CFDATA block (cbUncomp=0)
    matching Microsoft Diamond/MakeCAB and FDI/libmspack requirements.

    Returns:
      (built_cabs, last_disk_num, remaining_bytes_on_last_disk)
    """
    if first_disk_cluster_size is None:
        first_disk_cluster_size = cluster_size

    built: List[BuiltCab] = []
    cab_num = start_cab_num
    disk_num = start_disk_num
    disk_rem = first_disk_budget
    cur_csize = first_disk_cluster_size

    # Reserve worst-case prev/next string overhead when estimating fit (40 bytes)
    MAX_LINK_OVERHEAD = 40

    def advance_disk() -> None:
        nonlocal disk_num, disk_rem, cur_csize
        disk_num += 1
        disk_rem = subsequent_disk_budget
        cur_csize = cluster_size

    def align_up(sz: int, cs: int) -> int:
        return ((sz + cs - 1) // cs) * cs

    cur_slices: List[FolderSlice] = []
    cur_group: Optional[str] = None
    cur_fixed_overhead = 36 + MAX_LINK_OVERHEAD  # header + link strings
    cur_files_bytes = 0
    cur_data_bytes = 0

    def flush_cab(move_to_next_disk: bool) -> None:
        nonlocal cab_num, disk_rem, cur_slices, cur_group, cur_fixed_overhead, cur_files_bytes, cur_data_bytes
        if not cur_slices:
            if move_to_next_disk:
                advance_disk()
            return
        fname = _cab_filename(cur_group, cab_num)
        bc = BuiltCab(
            cab_num=cab_num,
            disk_num=disk_num,
            filename=fname,
            group=cur_group,
            set_id=set_id,
            i_cab=len(built),
            slices=cur_slices,
        )
        # Track files whose folder starts in this CAB (for LAYOUT*.INF!)
        for fs in cur_slices:
            if not fs.from_prev:
                for fe in fs.lf.files:
                    bc.first_files.append(fe.name.lower())
        built.append(bc)

        used_est = cur_fixed_overhead + 8 * len(cur_slices) + cur_files_bytes + cur_data_bytes
        used_aligned = align_up(used_est, cur_csize)
        if used_aligned > disk_rem:
            raise RuntimeError(f"Internal packing overflow for {fname}: {used_aligned} > {disk_rem}")
        disk_rem -= used_aligned

        cab_num += 1
        cur_slices = []
        cur_group = None
        cur_fixed_overhead = 36 + MAX_LINK_OVERHEAD
        cur_files_bytes = 0
        cur_data_bytes = 0

        if move_to_next_disk:
            advance_disk()

    for lf in folders:
        # If group changed, flush current CAB on the SAME disk (like BASE6 + NET7 on Disk 4 in Win98 FE)
        if cur_group is not None and lf.group != cur_group:
            flush_cab(move_to_next_disk=False)

        # Queue of remaining CFDataBlocks for this logical folder
        rem_blocks = list(lf.blocks)
        from_prev = False
        u_cab0_end = 0

        while rem_blocks:
            f_table_sz = _cffile_table_size(lf, from_prev, u_cab0_end)
            # Minimum bytes to put at least 1 byte of the next CFDATA block in this CAB
            min_needed = (
                cur_fixed_overhead
                + 8 * (len(cur_slices) + 1)
                + cur_files_bytes
                + f_table_sz
                + cur_data_bytes
                + 8
                + 1
            )
            # If starting a brand-new folder, ensure enough room for either the whole first block or a meaningful split (>= 64 bytes)
            if not from_prev and min_needed + 63 > disk_rem:
                flush_cab(move_to_next_disk=True)
                min_needed = cur_fixed_overhead + 8 + f_table_sz + 8 + 1

            base_sz = (
                cur_fixed_overhead
                + 8 * (len(cur_slices) + 1)
                + cur_files_bytes
                + f_table_sz
                + cur_data_bytes
            )
            avail = disk_rem - base_sz
            if avail < 9:
                flush_cab(move_to_next_disk=True)
                base_sz = cur_fixed_overhead + 8 + f_table_sz
                avail = disk_rem - base_sz
                if avail < 9:
                    raise RuntimeError(f"CFFILE table exceeds disk capacity ({base_sz} > {disk_rem})")

            cur_group = lf.group
            slice_blocks: List[CFDataBlock] = []
            used_data = 0
            u_whole_in_this_cab = 0

            # Greedily add whole blocks while they fit
            while rem_blocks:
                blk = rem_blocks[0]
                bsz = 8 + len(blk.ab)
                if used_data + bsz <= avail:
                    slice_blocks.append(blk)
                    used_data += bsz
                    u_whole_in_this_cab += blk.cb_uncomp
                    rem_blocks.pop(0)
                else:
                    break

            to_next = False
            if rem_blocks:
                # Folder continues onto next disk -> MUST end this CAB with a partial CFDATA block (cb_uncomp=0)!
                to_next = True
                rem_space = avail - used_data
                next_blk = rem_blocks[0]
                # Need room for 8-byte CFDATA header + at least 1 byte (and leave >= 1 byte for next CAB!)
                if rem_space >= 9 and len(next_blk.ab) >= 2:
                    take = min(rem_space - 8, len(next_blk.ab) - 1)
                    slice_blocks.append(CFDataBlock(ab=next_blk.ab[:take], cb_uncomp=0))
                    used_data += 8 + take
                    rem_blocks[0] = CFDataBlock(ab=next_blk.ab[take:], cb_uncomp=next_blk.cb_uncomp)
                else:
                    # Back off the last whole block we added and split IT so the slice ends with cb_uncomp=0!
                    if not slice_blocks:
                        raise RuntimeError("Cannot split folder: insufficient space for partial CFDATA block")
                    prev_blk = slice_blocks.pop()
                    used_data -= 8 + len(prev_blk.ab)
                    u_whole_in_this_cab -= prev_blk.cb_uncomp
                    # Split prev_blk roughly in half (or leave 1+ byte for next CAB)
                    take = max(1, len(prev_blk.ab) // 2)
                    slice_blocks.append(CFDataBlock(ab=prev_blk.ab[:take], cb_uncomp=0))
                    used_data += 8 + take
                    rem_blocks.insert(0, CFDataBlock(ab=prev_blk.ab[take:], cb_uncomp=prev_blk.cb_uncomp))

            if not from_prev:
                u_cab0_end = u_whole_in_this_cab

            cur_slices.append(
                FolderSlice(
                    lf=lf,
                    blocks=slice_blocks,
                    from_prev=from_prev,
                    to_next=to_next,
                    u_cab0_end=u_cab0_end,
                )
            )
            cur_files_bytes += f_table_sz
            cur_data_bytes += used_data

            if to_next:
                from_prev = True
                flush_cab(move_to_next_disk=True)

    # Flush final CAB on current disk
    if cur_slices:
        flush_cab(move_to_next_disk=False)

    # Link prev_cab / next_cab and serialize!
    for i, bc in enumerate(built):
        if i > 0:
            prev = built[i - 1]
            bc.prev_cab = (prev.filename, str(prev.disk_num))
        if i + 1 < len(built):
            nxt = built[i + 1]
            bc.next_cab = (nxt.filename, str(nxt.disk_num))
        bc.raw_bytes = serialize_cab(bc)

    return built, disk_num, disk_rem


# ---------------------------------------------------------------------------
# INF Rewriters (LAYOUT.INF, LAYOUT1.INF, LAYOUT2.INF, COPY.INF, COPY1.INF)
# ---------------------------------------------------------------------------

def rewrite_layout_inf(
    orig_bytes: bytes,
    source_disks_names: List[Tuple[int, int, str]],
    file_to_cab: Dict[str, int],
    extra_files: Optional[List[Tuple[str, int, int]]] = None,
    strip_blank_lines: bool = True,
) -> bytes:
    """Rewrite [SourceDisksNames] and [SourceDisksFiles] in a LAYOUT*.INF file."""
    text = orig_bytes.decode("latin1")
    lines = text.splitlines()

    sdn_lines = [
        "[SourceDisksNames]",
        "; Cabinet file names and associated disks",
        "; <cab#> = <disk#>,<cabinet filename>, ID (Unused, must be 0)",
    ]
    for cab_num, disk_num, cab_fname in source_disks_names:
        sdn_lines.append(f'{cab_num}="Windows Me Disk {disk_num}","{cab_fname}",0')

    out_lines: List[str] = []
    section = ""
    in_sdn = False
    added_extra = False

    for line in lines:
        stripped = line.strip()
        if stripped.startswith("[") and stripped.endswith("]"):
            if section == "sourcedisksfiles" and extra_files and not added_extra:
                for fname, cab_num, fsize in extra_files:
                    out_lines.append(f"{fname}={cab_num},,{fsize}")
                added_extra = True

            sec_low = stripped[1:-1].strip().lower()
            section = sec_low
            if sec_low == "sourcedisksnames":
                in_sdn = True
                out_lines.extend(sdn_lines)
                continue
            else:
                in_sdn = False
                out_lines.append(line)
                continue

        if in_sdn:
            continue

        if strip_blank_lines and stripped == "":
            continue

        if section == "sourcedisksfiles" and stripped and not stripped.startswith(";"):
            eq_idx = line.find("=")
            if eq_idx != -1:
                fname = line[:eq_idx].strip()
                rhs = line[eq_idx + 1 :]
                parts = rhs.split(",")
                low = fname.lower()
                if low in file_to_cab:
                    parts[0] = str(file_to_cab[low])
                    out_lines.append(f"{fname}={','.join(parts)}")
                    continue
        out_lines.append(line)

    if section == "sourcedisksfiles" and extra_files and not added_extra:
        for fname, cab_num, fsize in extra_files:
            out_lines.append(f"{fname}={cab_num},,{fsize}")

    result = ("\r\n".join(out_lines) + "\r\n").encode("latin1")
    if len(result) >= 65000:
        raise RuntimeError(f"Rewritten LAYOUT INF too large for 16-bit SETUPX.DLL ({len(result)} bytes >= 65000)")
    return result


def rewrite_copy_inf(
    orig_bytes: bytes,
    group_map: Dict[str, List[str]],
) -> bytes:
    """Update BASE/NET/DRIVER CAB references in COPY.INF / COPY1.INF.

    `group_map` maps uppercase prefix (e.g., "BASE", "DRIVER", "NET") to the
    replacement list of CAB filenames for that prefix.
    """
    text = orig_bytes.decode("latin1")
    lines = text.splitlines()
    pat = re.compile(r"^(" + "|".join(group_map.keys()) + r")\d+\.CAB=11,PRECOPY$", re.I)

    out_lines: List[str] = []
    inserted: set = set()
    for line in lines:
        m = pat.match(line.strip())
        if m:
            key = m.group(1).upper()
            if key not in inserted:
                for cname in group_map[key]:
                    out_lines.append(f"{cname}=11,PRECOPY")
                inserted.add(key)
            continue
        out_lines.append(line)
    return ("\r\n".join(out_lines) + "\r\n").encode("latin1")


def rewrite_predrv_inf(
    orig_bytes: bytes,
    base_cabs: List[str],
    net_cabs: List[str],
    driver_cabs: List[str],
    all_main_cabs: List[str],
) -> bytes:
    """Update [BaseCab.CopyFiles], [NetCab.CopyFiles], [DriverCab.CopyFiles], and [Setup.CABS.CRC] in PREDRV.INF."""
    text = orig_bytes.decode("latin1")
    lines = text.splitlines()
    replacements = {
        "basecab.copyfiles": base_cabs,
        "netcab.copyfiles": net_cabs,
        "drivercab.copyfiles": driver_cabs,
        "setup.cabs.crc": [f"{c},0" for c in all_main_cabs],
    }

    out_lines: List[str] = []
    skip_section = False
    for line in lines:
        stripped = line.strip()
        if stripped.startswith("[") and stripped.endswith("]"):
            sec_low = stripped[1:-1].strip().lower()
            out_lines.append(line)
            if sec_low in replacements:
                out_lines.extend(replacements[sec_low])
                skip_section = True
            else:
                skip_section = False
            continue
        if skip_section:
            continue
        out_lines.append(line)
    return ("\r\n".join(out_lines) + "\r\n").encode("latin1")


def rewrite_setupc_inf(
    orig_bytes: bytes,
    all_cabs: List[str],
) -> bytes:
    """Update CAB names in [Setup.Source.Files] of SETUPC.INF."""
    text = orig_bytes.decode("latin1")
    lines = text.splitlines()
    cab_pat = re.compile(r"^(catalog|precopy|base|net|driver|win_|mini)\d*\.cab$", re.I)

    out_lines: List[str] = []
    in_src = False
    inserted = False
    for line in lines:
        stripped = line.strip()
        if stripped.startswith("[") and stripped.endswith("]"):
            in_src = stripped[1:-1].strip().lower() == "setup.source.files"
            out_lines.append(line)
            continue
        if in_src and cab_pat.match(stripped):
            if not inserted:
                for cname in all_cabs:
                    out_lines.append(cname.lower())
                inserted = True
            continue
        out_lines.append(line)
    return ("\r\n".join(out_lines) + "\r\n").encode("latin1")


# ---------------------------------------------------------------------------
# Main Builder
# ---------------------------------------------------------------------------

def _resolve_winme_dirs(source_dir: str) -> Tuple[str, str]:
    """Locate (win9x_dir, boot_img_path) case-insensitively inside an extracted CD folder."""
    win9x_dir = None
    boot_dir = None
    for entry in os.listdir(source_dir):
        full = os.path.join(source_dir, entry)
        if os.path.isdir(full):
            low = entry.lower()
            if low == "win9x":
                win9x_dir = full
            elif low == "[boot]":
                boot_dir = full
    if win9x_dir is None:
        raise FileNotFoundError(f"Expected win9x directory inside: {source_dir}")
    if boot_dir is None:
        raise FileNotFoundError(f"Expected [BOOT] directory inside: {source_dir}")
    boot_img_path = _find_case_insensitive(boot_dir, "Boot-1.44M.img")
    return win9x_dir, boot_img_path


def build_winme_floppy_set(source_dir: str, output_dir: str, disk_format: str = "dmf") -> None:
    if disk_format not in ("144", "dmf"):
        raise ValueError(f"Unsupported disk format: {disk_format} (expected '144' or 'dmf')")

    # If caller passed an .iso file directly to build_winme_floppy_set, extract to a temp dir
    if os.path.isfile(source_dir) and source_dir.lower().endswith(".iso"):
        with tempfile.TemporaryDirectory(prefix="winme_iso_") as iso_tmp:
            print(f"[0/6] Extracting Windows ME ISO: {source_dir}")
            extract_winme_iso(source_dir, iso_tmp)
            build_winme_floppy_set(iso_tmp, output_dir, disk_format=disk_format)
            return

    use_dmf = disk_format == "dmf"
    data_disk_budget = DMF_USABLE_BYTES if use_dmf else FAT144_USABLE_BYTES
    data_cluster_size = DMF_CLUSTER_SIZE if use_dmf else FAT144_CLUSTER_SIZE
    fmt_label = "1.68 MB DMF FAT12" if use_dmf else "1.44 MB FAT12"

    win9x_dir, boot_img_path = _resolve_winme_dirs(source_dir)

    os.makedirs(output_dir, exist_ok=True)
    # Remove any previous .ima files so re-runs never leave stale trailing disks
    for existing in os.listdir(output_dir):
        if existing.lower().endswith(".ima"):
            os.remove(os.path.join(output_dir, existing))

    print(f"[1/6] Reading Windows ME boot image: {boot_img_path}")
    boot_sec, boot_files = read_fat12_files(boot_img_path)

    # -----------------------------------------------------------------------
    # Step 1: Build Boot Floppy (boot.ima — 1.44 MB FAT12, bootable)
    # -----------------------------------------------------------------------
    config_sys = (
        "files=60\r\n"
        "buffers=20\r\n"
        "dos=high,umb\r\n"
        "lastdrive=z\r\n"
    ).encode("ascii")
    if use_dmf:
        autoexec_bat = (
            "@ECHO OFF\r\n"
            "DMF13.COM\r\n"
            "BOOTMENU.COM\r\n"
        ).encode("ascii")
    else:
        autoexec_bat = (
            "@ECHO OFF\r\n"
            "BOOTMENU.COM\r\n"
        ).encode("ascii")
    bootmenu_com = build_bootmenu_com()

    def _win9x_path(fname: str) -> str:
        return _find_case_insensitive(win9x_dir, fname)

    def _win9x_entry(fname: str, attr: int = 0x20) -> Tuple[str, bytes, int, int, int]:
        p = _win9x_path(fname)
        return (fname.upper(), open(p, "rb").read(), attr, ME_DOS_TIME, ME_DOS_DATE)

    boot_disk_entries: List[Tuple[str, bytes, int, int, int]] = [
        ("IO.SYS", boot_files["IO.SYS"][0], 0x27, boot_files["IO.SYS"][2], boot_files["IO.SYS"][3]),
        ("MSDOS.SYS", boot_files["MSDOS.SYS"][0], 0x27, boot_files["MSDOS.SYS"][2], boot_files["MSDOS.SYS"][3]),
        ("COMMAND.COM", boot_files["COMMAND.COM"][0], 0x20, boot_files["COMMAND.COM"][2], boot_files["COMMAND.COM"][3]),
        _win9x_entry("format.com"),
        ("FDISK.EXE", boot_files["FDISK.EXE"][0], 0x20, boot_files["FDISK.EXE"][2], boot_files["FDISK.EXE"][3]),
        ("BOOTMENU.COM", bootmenu_com, 0x20, ME_DOS_TIME, ME_DOS_DATE),
        ("CONFIG.SYS", config_sys, 0x20, ME_DOS_TIME, ME_DOS_DATE),
        ("AUTOEXEC.BAT", autoexec_bat, 0x20, ME_DOS_TIME, ME_DOS_DATE),
    ]
    if use_dmf:
        boot_disk_entries.append(("DMF13.COM", build_dmf13_com(), 0x20, ME_DOS_TIME, ME_DOS_DATE))
    boot_out = os.path.join(output_dir, "boot.ima")
    write_fat_image(
        boot_out,
        boot_disk_entries,
        vol_label="BOOTDISK",
        vol_id=0x20000608,
        dmf=False,
        boot_sector_template=boot_sec,
    )
    print(f"      Wrote {boot_out} (1,474,560 bytes, bootable 1.44 MB FAT12)")

    # -----------------------------------------------------------------------
    # Step 2: Prepare Disk 1 loose files (1.44 MB FAT12)
    # -----------------------------------------------------------------------
    disk1_loose_names = [
        "deltemp.com",
        "dossetup.bin",
        "extract.exe",
        "mini.cab",
        "save32.com",
        "scandisk.exe",
        "scandisk.pif",
        "scanprog.exe",
        "setup.exe",
        "smartdrv.exe",
        "suhelper.bin",
        "w9xsetup.bin",
        "wb16off.exe",
        "xmsmmgr.exe",
    ]
    disk1_loose_entries = [_win9x_entry(fn) for fn in disk1_loose_names]
    disk1_used_bytes = sum(
        ((len(e[1]) + FAT144_CLUSTER_SIZE - 1) // FAT144_CLUSTER_SIZE) * FAT144_CLUSTER_SIZE
        for e in disk1_loose_entries
    )
    disk1_precopy_budget = FAT144_USABLE_BYTES - disk1_used_bytes
    print(
        f"[2/6] Disk 1 loose files: {len(disk1_loose_entries)} files, "
        f"{disk1_used_bytes:,} bytes used, {disk1_precopy_budget:,} bytes left for PRECOPY1.CAB"
    )

    # -----------------------------------------------------------------------
    # Step 3: Read main LZX:21 CAB chain (BASE2..WIN_22) + extra files
    # -----------------------------------------------------------------------
    print("[3/6] Reading Windows ME LZX:21 CAB chain (BASE2..WIN_22)...")
    main_cab_specs: List[Tuple[str, str]] = [
        ("BASE", _win9x_path("BASE2.CAB")),
        ("NET", _win9x_path("NET3.CAB")),
        ("NET", _win9x_path("NET4.CAB")),
        ("DRIVER", _win9x_path("DRIVER5.CAB")),
        ("DRIVER", _win9x_path("DRIVER6.CAB")),
        ("DRIVER", _win9x_path("DRIVER7.CAB")),
    ] + [("WIN_", _win9x_path(f"WIN_{i}.CAB")) for i in range(8, 23)]

    main_folders = read_cab_chain(main_cab_specs)
    print(f"      Loaded {len(main_folders)} intact LZX:21 logical folders ({sum(len(f.files) for f in main_folders):,} files)")

    # Build CAT4 folder (MSZIP-compressed CATALOG.CAB, SUBACK.BIN, SETUP.TXT, SETUP0.WAV,
    # PLUS copies of all Disk 1 loose files that INFs may copy during main file copying —
    # e.g., w9xsetup.bin from setuppp.inf, extract.exe/smartdrv.exe/scandisk.exe from subase.inf —
    # so ZERO files remain at cab#=0 with an unnamed "(Unknown)" disk in LAYOUT*.INF!)
    cat4_loose_names = [
        ("catalog.cab", "CATALOG.CAB"),
        ("suback.bin", "suback.bin"),
        ("setup.txt", "setup.txt"),
        ("setup0.wav", "setup0.wav"),
        ("w9xsetup.bin", "w9xsetup.bin"),
        ("dossetup.bin", "dossetup.bin"),
        ("scandisk.exe", "scandisk.exe"),
        ("scandisk.pif", "scandisk.pif"),
        ("scanprog.exe", "scanprog.exe"),
        ("extract.exe", "extract.exe"),
        ("smartdrv.exe", "smartdrv.exe"),
        ("deltemp.com", "deltemp.com"),
        ("save32.com", "save32.com"),
        ("setup.exe", "setup.exe"),
        ("wb16off.exe", "wb16off.exe"),
        ("xmsmmgr.exe", "xmsmmgr.exe"),
    ]
    cat_items = [
        (cab_name, open(_win9x_path(src_name), "rb").read(), ME_DOS_DATE, ME_DOS_TIME, 0x20)
        for cab_name, src_name in cat4_loose_names
    ]
    cat_folder = build_mszip_folder("CATALOG", cat_items)
    cat_est_size = sum(8 + len(b.ab) for b in cat_folder.blocks) + 512
    print(f"      Compressed CAT4 folder ({len(cat_items)} files incl. CATALOG.CAB & w9xsetup.bin) -> ~{cat_est_size:,} bytes (MSZIP)")

    # Append WIN_OL.CAB and MINI.CAB (both already MSZIP-compressed, stored uncompressed inside a WIN_ folder
    # so ols.inf and applets1.inf extract them seamlessly with proper disk labels)
    win_ol_bytes = open(_win9x_path("WIN_OL.CAB"), "rb").read()
    mini_cab_bytes = open(_win9x_path("mini.cab"), "rb").read()
    win_ol_folder = build_stored_folder(
        "WIN_",
        [
            ("win_ol.cab", win_ol_bytes, ME_DOS_DATE, ME_DOS_TIME, 0x20),
            ("mini.cab", mini_cab_bytes, ME_DOS_DATE, ME_DOS_TIME, 0x20),
        ],
    )

    # Pack CAT4 + BASE5..WIN_xx cleanly starting on Disk 4 (zero circularity with PRECOPY1..3 on Disks 1..3!)
    print(f"[4/6] Re-slicing CAT / BASE / NET / DRIVER / WIN_ CABs for {fmt_label}...")
    full_main_cabs, last_disk_num, last_disk_rem = pack_folder_chain(
        folders=[cat_folder] + main_folders + [win_ol_folder],
        start_cab_num=4,
        start_disk_num=4,
        first_disk_budget=data_disk_budget,
        subsequent_disk_budget=data_disk_budget,
        set_id=22473,
        cluster_size=data_cluster_size,
    )
    print(
        f"      Packed {len(full_main_cabs)} main CABs (cab# 4..{full_main_cabs[-1].cab_num}) "
        f"across Disks 4..{last_disk_num} (last disk free: {last_disk_rem:,} bytes)"
    )

    # -----------------------------------------------------------------------
    # Step 4: Rebuild PRECOPY1.CAB, PRECOPY2.CAB, PRECOPY3.CAB (Disks 1..3)
    # -----------------------------------------------------------------------
    print("[5/6] Rebuilding PRECOPY1..3.CAB with updated LAYOUT*.INF...")
    precopy1_path = _win9x_path("PRECOPY1.CAB")
    orig_precopy_folders = read_cab_chain([("PRECOPY", precopy1_path)])
    assert len(orig_precopy_folders) == 3

    with tempfile.TemporaryDirectory(prefix="winme_precopy_") as tmpdir:
        extract_cab_to_dir(precopy1_path, tmpdir)

        def _read_extracted(name: str) -> bytes:
            return open(_find_case_insensitive(tmpdir, name), "rb").read()

        # Keep Folder 0 and Folder 1 in their original LZX:21 compression so PRECOPY1..3
        # always fits comfortably on Disks 1..3 in both 1.44 MB FAT12 and 1.68 MB DMF modes.
        use_f1 = orig_precopy_folders[1]
        pre01_cabs, pre01_disk, pre01_rem = pack_folder_chain(
            folders=[orig_precopy_folders[0], use_f1],
            start_cab_num=1,
            start_disk_num=1,
            first_disk_budget=disk1_precopy_budget,
            subsequent_disk_budget=data_disk_budget,
            set_id=43681,
            cluster_size=data_cluster_size,
            first_disk_cluster_size=FAT144_CLUSTER_SIZE,
        )
        assert pre01_disk == 3, f"Expected PRECOPY Folder 0+1 to end on Disk 3, got Disk {pre01_disk}"

        source_disks_names: List[Tuple[int, int, str]] = [
            (1, 1, "PRECOPY1.CAB"),
            (2, 2, "PRECOPY2.CAB"),
            (3, 3, "PRECOPY3.CAB"),
        ] + [(bc.cab_num, bc.disk_num, bc.filename) for bc in full_main_cabs]

        file_to_cab: Dict[str, int] = {}
        for bc in pre01_cabs:
            for fn in bc.first_files:
                file_to_cab[fn] = bc.cab_num
        for fe in orig_precopy_folders[2].files:
            file_to_cab[fe.name.lower()] = 3
        for bc in full_main_cabs:
            for fn in bc.first_files:
                file_to_cab[fn] = bc.cab_num

        win_ol_cab_num = file_to_cab["win_ol.cab"]

        base_cabs = [bc for bc in full_main_cabs if bc.group == "BASE"]
        net_cabs = [bc for bc in full_main_cabs if bc.group == "NET"]
        driver_cabs = [bc for bc in full_main_cabs if bc.group == "DRIVER"]
        precopy_driver_cabs = base_cabs + net_cabs + driver_cabs
        all_source_cab_names = (
            ["PRECOPY1.CAB", "PRECOPY2.CAB", "PRECOPY3.CAB"]
            + [bc.filename for bc in full_main_cabs]
            + ["WIN_OL.CAB", "MINI.CAB"]
        )

        # Rewrite LAYOUT.INF, LAYOUT1.INF, LAYOUT2.INF, SETUPC.INF, patch SUWIN.EXE,
        # and append updated PREDRV.INF / COPY.INF / COPY1.INF (overwriting Folder 1's
        # CD-ROM copies when W9XSETUP.BIN extracts PRECOPY1..3.CAB into C:\WININST0.400)
        f2_items: List[Tuple[str, bytes, int, int, int]] = []
        for fe in orig_precopy_folders[2].files:
            content = _read_extracted(fe.name)
            low = fe.name.lower()
            if low == "layout.inf":
                extra_layout_files = [
                    (bc.filename, bc.cab_num, len(bc.raw_bytes)) for bc in precopy_driver_cabs
                ] + [
                    ("catalog.cab", 4, os.path.getsize(_win9x_path("CATALOG.CAB"))),
                    ("win_ol.cab", win_ol_cab_num, len(win_ol_bytes)),
                ]
                content = rewrite_layout_inf(
                    content,
                    source_disks_names,
                    file_to_cab,
                    extra_files=extra_layout_files,
                )
                assert b"=0," not in content, "Unexpected =0, entry left in layout.inf"
                print(
                    f"      Rewrote layout.inf ({len(content):,} bytes, "
                    f"+{len(precopy_driver_cabs)} raw PRECOPY CAB entries, 0 loose entries)"
                )
            elif low == "layout1.inf":
                content = rewrite_layout_inf(content, source_disks_names, file_to_cab)
                assert b"=0," not in content, "Unexpected =0, entry left in layout1.inf"
                print(f"      Rewrote layout1.inf ({len(content):,} bytes, 0 loose/unlabeled entries)")
            elif low == "layout2.inf":
                content = rewrite_layout_inf(content, source_disks_names, file_to_cab)
                assert b"=0," not in content, "Unexpected =0, entry left in layout2.inf"
                print(f"      Rewrote layout2.inf ({len(content):,} bytes, 0 loose/unlabeled entries)")
            elif low == "setupc.inf":
                content = rewrite_setupc_inf(content, all_source_cab_names)
                print(f"      Rewrote setupc.inf ({len(content):,} bytes)")
            elif low == "suwin.exe":
                # Patch 1 (seg2+0x76f2, file offset 0x1A952):
                # Windows ME's SUWIN.EXE added a CD-ROM-only preflight check that verifies every
                # CAB in layout.inf [SourceDisksNames] exists simultaneously in SrcDir, aborting
                # with "PRECOPY1.CAB is missing" on multi-floppy installs. Return TRUE (1).
                patch1_off = 0x1A952
                expected1 = bytes.fromhex("c810020057566a426a00680002")
                if content[patch1_off : patch1_off + len(expected1)] != expected1:
                    raise RuntimeError("Unexpected SUWIN.EXE bytes at CAB preflight check offset 0x1A952")

                # Patch 2 (seg8+0x0e2e, file offset 0x3528E):
                # Windows ME's SUWIN.EXE copies source CABs to C:\WINDOWS\OPTIONS\INSTALL and
                # redirects SrcDir there during file copy, which breaks multi-floppy installs
                # (only the currently inserted floppy gets cached, then Setup looks in
                # C:\WINDOWS\OPTIONS\INSTALL instead of A:\). Return 0 immediately so Setup
                # keeps reading directly from A:\ and prompts for each floppy in sequence.
                patch2_off = 0x3528E
                expected2 = bytes.fromhex("c8740100575633f68976fe33c0")
                if content[patch2_off : patch2_off + len(expected2)] != expected2:
                    raise RuntimeError("Unexpected SUWIN.EXE bytes at OPTIONS\\INSTALL cache offset 0x3528E")

                patched = bytearray(content)
                patched[patch1_off : patch1_off + 4] = b"\xB8\x01\x00\xCB"  # mov ax, 1; retf
                patched[patch2_off : patch2_off + 4] = b"\x33\xC0\xCB\x90"  # xor ax, ax; retf; nop
                content = bytes(patched)
                print("      Patched suwin.exe (bypassed CD-ROM CAB preflight & OPTIONS\\INSTALL caching)")
            f2_items.append((fe.name, content, fe.date, fe.time, fe.attribs))

        # Append rewritten PREDRV.INF, COPY.INF, COPY1.INF into Folder 2 so they extract
        # after Folder 1 and overwrite the original CD-ROM copies in C:\WININST0.400.
        f1_meta = {fe.name.lower(): fe for fe in orig_precopy_folders[1].files}
        f2_override_names = {"predrv.inf", "copy.inf", "copy1.inf"}

        predrv_new = rewrite_predrv_inf(
            _read_extracted("predrv.inf"),
            base_cabs=[bc.filename for bc in base_cabs],
            net_cabs=[bc.filename for bc in net_cabs],
            driver_cabs=[bc.filename for bc in driver_cabs],
            all_main_cabs=[bc.filename for bc in full_main_cabs if bc.group != "CATALOG"],
        )
        copy_new = rewrite_copy_inf(
            _read_extracted("copy.inf"),
            {
                "BASE": [bc.filename for bc in base_cabs],
                "DRIVER": [bc.filename for bc in driver_cabs],
            },
        )
        copy1_new = rewrite_copy_inf(
            _read_extracted("copy1.inf"),
            {
                "NET": [bc.filename for bc in net_cabs],
            },
        )
        for ov_name, ov_bytes in (
            ("predrv.inf", predrv_new),
            ("copy.inf", copy_new),
            ("copy1.inf", copy1_new),
        ):
            fe = f1_meta[ov_name]
            f2_items.append((fe.name, ov_bytes, fe.date, fe.time, fe.attribs))
        print(
            f"      Rewrote predrv.inf ({len(predrv_new):,} B), copy.inf ({len(copy_new):,} B), "
            f"copy1.inf ({len(copy1_new):,} B) -> Folder 2 overrides"
        )

        new_f2 = build_mszip_folder("PRECOPY", f2_items)

        precopy_cabs, pre_last_disk, pre_last_rem = pack_folder_chain(
            folders=[orig_precopy_folders[0], use_f1, new_f2],
            start_cab_num=1,
            start_disk_num=1,
            first_disk_budget=disk1_precopy_budget,
            subsequent_disk_budget=data_disk_budget,
            set_id=43681,
            cluster_size=data_cluster_size,
            first_disk_cluster_size=FAT144_CLUSTER_SIZE,
        )

        assert len(precopy_cabs) == 3 and pre_last_disk == 3, (
            f"Expected PRECOPY1..3 on Disks 1..3, got {len(precopy_cabs)} cabs ending on Disk {pre_last_disk}"
        )
        for bc in precopy_cabs:
            for fn in bc.first_files:
                if fn in f2_override_names:
                    continue
                if file_to_cab.get(fn) != bc.cab_num:
                    raise RuntimeError(f"PRECOPY cab# mismatch for {fn}: expected {file_to_cab.get(fn)}, got {bc.cab_num}")

        print(
            f"      Built PRECOPY1.CAB ({len(precopy_cabs[0].raw_bytes):,} B), "
            f"PRECOPY2.CAB ({len(precopy_cabs[1].raw_bytes):,} B), "
            f"PRECOPY3.CAB ({len(precopy_cabs[2].raw_bytes):,} B, Disk 3 free: {pre_last_rem:,} B)"
        )

    # -----------------------------------------------------------------------
    # Step 5: Assemble and write all floppy disk images (disk 1..N.ima)
    # -----------------------------------------------------------------------
    print(f"[6/6] Writing {last_disk_num} setup disk images to {output_dir}...")
    cabs_by_disk: Dict[int, List[BuiltCab]] = {}
    for bc in precopy_cabs + full_main_cabs:
        cabs_by_disk.setdefault(bc.disk_num, []).append(bc)

    # Disk 1 (1.44 MB FAT12)
    disk1_files = list(disk1_loose_entries) + [
        (bc.filename, bc.raw_bytes, 0x20, ME_DOS_TIME, ME_DOS_DATE) for bc in cabs_by_disk[1]
    ]
    write_fat_image(
        os.path.join(output_dir, "disk 1.ima"),
        disk1_files,
        vol_label="DISK 1",
        vol_id=0x20000001,
        dmf=False,
    )

    # Disks 2..N (1.44 MB FAT12 or 1.68 MB DMF FAT12)
    for dnum in range(2, last_disk_num + 1):
        disk_files = [
            (bc.filename, bc.raw_bytes, 0x20, ME_DOS_TIME, ME_DOS_DATE) for bc in cabs_by_disk[dnum]
        ]
        write_fat_image(
            os.path.join(output_dir, f"disk {dnum}.ima"),
            disk_files,
            vol_label=f"DISK {dnum}",
            vol_id=0x20000000 + dnum,
            dmf=use_dmf,
        )

    print("\n=== Build Complete! ===")
    print(f"Output folder : {output_dir}")
    print(f"Boot disk     : boot.ima (1.44 MB FAT12, bootable)")
    print(f"Disk 1        : disk 1.ima (1.44 MB FAT12)")
    print(f"Disks 2..{last_disk_num:<3d}  : disk 2.ima .. disk {last_disk_num}.ima ({fmt_label})")
    print(f"Total disks   : {last_disk_num + 1} (1 boot disk + {last_disk_num} setup disks)")
    print(f"Total CABs    : {len(precopy_cabs) + len(full_main_cabs)}")


def _auto_detect_source(search_dirs: List[str]) -> Optional[str]:
    """Find a Windows ME ISO file or extracted Windows ME folder in `search_dirs`."""
    seen = set()
    for base in search_dirs:
        if not base or not os.path.isdir(base) or base in seen:
            continue
        seen.add(base)
        entries = sorted(os.listdir(base))
        # Prefer an extracted folder containing win9x/ + [BOOT]/, or a .iso file
        for entry in entries:
            full = os.path.join(base, entry)
            if os.path.isdir(full):
                try:
                    _resolve_winme_dirs(full)
                    return full
                except FileNotFoundError:
                    pass
        for entry in entries:
            full = os.path.join(base, entry)
            if os.path.isfile(full) and entry.lower().endswith(".iso"):
                return full
    return None


def _prompt_format_choice() -> str:
    """Ask the user interactively for floppy format, defaulting to DMF."""
    print("Select floppy image format:")
    print("  [1] DMF (1.68 MB, 88 disks — default)")
    print("  [2] Regular (1.44 MB, 103 disks)")
    print("  [3] Both (creates Regular and DMF subfolders)")
    while True:
        try:
            ans = input("Enter choice [1]: ").strip().lower()
        except EOFError:
            return "dmf"
        if ans in ("", "1", "d", "dmf", "1.68", "1.68mb"):
            return "dmf"
        if ans in ("2", "r", "reg", "regular", "144", "1.44", "1.44mb", "standard"):
            return "144"
        if ans in ("3", "b", "both", "all"):
            return "both"
        print("Invalid choice. Please enter 1 (DMF), 2 (Regular), or 3 (Both).")


def main() -> None:
    script_dir = os.path.dirname(os.path.abspath(__file__))
    parser = argparse.ArgumentParser(
        description="Build a bootable Windows ME floppy disk image set from an ISO or extracted CD folder."
    )
    parser.add_argument(
        "source_pos",
        nargs="?",
        default=None,
        help="Optional positional path to a Windows ME .iso file or extracted CD-ROM folder",
    )
    parser.add_argument(
        "--source",
        default=None,
        help="Path to a Windows ME OEM Full .iso file or extracted CD-ROM folder",
    )
    parser.add_argument(
        "--output",
        default=os.path.join(script_dir, "Windows ME Floppy"),
        help="Output folder for the generated floppy disk images",
    )
    parser.add_argument(
        "--format",
        choices=("dmf", "144", "both"),
        default=None,
        help="Floppy image format: 'dmf' (1.68 MB DMF, default), '144' (1.44 MB FAT12), or 'both'",
    )
    args = parser.parse_args()

    source = args.source or args.source_pos or _auto_detect_source([os.getcwd(), script_dir])
    if not source:
        try:
            entered = input("Enter path to Windows ME .iso or extracted folder: ").strip().strip('"').strip("'")
        except EOFError:
            entered = ""
        if not entered:
            parser.error("No Windows ME .iso or extracted folder found. Pass --source <path>.")
        source = entered

    if not os.path.exists(source):
        parser.error(f"Source path does not exist: {source}")

    fmt = args.format
    if fmt is None:
        if sys.stdin.isatty():
            fmt = _prompt_format_choice()
        else:
            fmt = "dmf"

    def _run_with_dir(extracted_dir: str) -> None:
        if fmt == "both":
            build_winme_floppy_set(extracted_dir, os.path.join(args.output, "Regular (1.44MB)"), disk_format="144")
            print()
            build_winme_floppy_set(extracted_dir, os.path.join(args.output, "DMF (1.68MB)"), disk_format="dmf")
        elif fmt == "dmf":
            build_winme_floppy_set(extracted_dir, args.output, disk_format="dmf")
        else:
            build_winme_floppy_set(extracted_dir, args.output, disk_format="144")

    if os.path.isfile(source) and source.lower().endswith(".iso"):
        with tempfile.TemporaryDirectory(prefix="winme_iso_") as iso_tmp:
            print(f"[0/6] Extracting Windows ME ISO: {source}")
            extract_winme_iso(source, iso_tmp)
            _run_with_dir(iso_tmp)
    else:
        _run_with_dir(source)


if __name__ == "__main__":
    main()
