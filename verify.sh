#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
MATHLIB="$(cd -- "${1:?Provide pinned mathlib4 directory}" && pwd)"
EXPECTED=0dba775066a69282934e12712e49bbc25925d71d68b6d04a30fba738a74dc7ca
printf '%s  %s\n' "$EXPECTED" "$ROOT/RamseyR310.lean" | sha256sum -c -
test "$(git -C "$MATHLIB" rev-parse HEAD)" = 4933b980c2aa7e78c8102ee2c8afaaf0fb790c37
lean --version | grep -F 513160ea59dfd60defec325636bbc5215a8a6e7e
AUDIT="$(mktemp --suffix=.lean)"
trap 'rm -f -- "$AUDIT"' EXIT
python3 - "$ROOT/RamseyR310.lean" "$AUDIT" <<'PY'
from pathlib import Path
import re, sys
src=Path(sys.argv[1]).read_bytes()
ns, names=[], []
for line in src.decode().splitlines():
    m=re.match(r"namespace (\w+)$",line)
    if m: ns.append(m.group(1))
    m=re.match(r"end (\w+)$",line)
    if m and ns and ns[-1]==m.group(1): ns.pop()
    m=re.match(r"(?:@\[simp\] )?(?:theorem|lemma) (\w+)",line)
    if m: names.append(".".join(ns+[m.group(1)]))
assert len(names)==25
Path(sys.argv[2]).write_bytes(src+b"\n"+("\n".join("#print axioms "+n for n in names)+"\n").encode())
PY
cd -- "$MATHLIB"
lake env lean "$ROOT/RamseyR310.lean"
LOG="$(lake env lean "$AUDIT")"
printf '%s\n' "$LOG"
python3 - "$LOG" <<'PY'
import re,sys
lines=re.findall(r"depends on axioms: \[([^\]]*)\]",sys.argv[1])
assert len(lines)==25
allowed={"propext","Classical.choice","Quot.sound"}
for line in lines: assert set(filter(None,(x.strip() for x in line.split(",")))) <= allowed
print("PASS: 25 theorem/lemma declarations; no nonstandard axioms.")
PY
