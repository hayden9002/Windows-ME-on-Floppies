# Windows-ME-on-Floppies
A program that makes windows me installable via floppies

You need the python program program and cabextract, 7z/7zz, or Windows expand.exe on PATH
For the ISO source, I would reccomdned getting the " Microsoft Windows Me (4.90.3000) (OEM Full)" from winworld as that is what i used.

To make the diskette files:   run the python program and it auto detects the iso from the working directory
(extraction optional).
there are 3 options for the diskettes
[1] DMF (1.68 MB, 88 disks — default)
[2] Regular (1.44 MB, 103 disks)
[3] Both (creates Regular and DMF)

--source <iso-or-dir> --output <dir> --format dmf|144|both


If Windows ME freezes on a DMF between phase 2 and the final boot just restart the computer.
or on the splash screen.

https://archive.org/details/windows-me-floppy

(Note this was built with Google's antigravity, however no one in their right mind would ever want to do this much less test it.)
(Antigravity has tested it with my eyes watching, it has ran 4 tests (DMF typical & everything, and 1.44 typical & everything) all 4 succeeded with proof
