# Ramsey R(3,10): rooted graph reductions in Lean

A source-available mathematical research artifact by Christopher Bryan. It formalizes structural reductions used to investigate hypothetical triangle-free 41-vertex graphs with independence number at most nine.

**This is not a determination of R(3,10).** In particular, the degree lower bound and root-candidate size results take an explicit `Ramsey39Bound` proposition as a hypothesis. The file constructs rooted extension data and proves expected adjacency blocks; it does not exhaustively rule out every extension or certify a numerical Ramsey value.

## Independently reproduced December 25, 2026

* Original 468-line Lean file, unchanged byte-for-byte (SHA-256 in `MANIFEST.json`).
* Lean 4.29.0-rc8, commit `513160ea59dfd60defec325636bbc5215a8a6e7e`.
* mathlib4 commit `4933b980c2aa7e78c8102ee2c8afaaf0fb790c37` (its pinned dependency manifest).
* A fresh, isolated Linux session compiled the original file with exit code 0. There was one deprecation warning for `push_neg`.
* Separate `#print axioms` audit of all 25 theorem/lemma declarations passed. The only reported kernel axioms are Lean's standard `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or project-specific axioms appear. The explicit mathematical hypotheses remain hypotheses.

## Reproduce

Install the official Lean 4.29.0-rc8 release with its `lean` and `lake` on PATH. Clone the public mathlib4 repository, checkout the specified commit, and obtain its matching cache using the standard mathlib instructions. Then run from this repository:

```sh
bash verify.sh /absolute/path/to/pinned/mathlib4
```

The verifier checks the source hash, Lean commit and exact mathlib HEAD, recompiles the original, and runs the separate axiom audit. It does not install dependencies or alter the source. No mathlib code or binaries are included.

See NOTICE.md and LICENSE for evaluation-only terms. Mathlib remains independently licensed by its upstream project.
