# The Three-Gap (Steinhaus) Theorem in Lean 4

A self-contained, machine-checked formalization of the **three-gap theorem**
(also called the three-distance theorem, or Steinhaus's conjecture) in
[Lean 4](https://leanprover.github.io/) on top of
[Mathlib](https://github.com/leanprover-community/mathlib4).

> **Theorem.** For every real number `a` and every integer `N ≥ 1`, the points
> `{ i·a mod 1 : 0 ≤ i < N }` partition the half-open interval `[0,1)` into gaps
> taking **at most three distinct lengths**; and when exactly three lengths
> occur, the largest is the sum of the other two.

The two formalized statements live in [`ThreeGap.lean`](ThreeGap.lean):

| Statement | Lean declaration |
|---|---|
| At most three distinct gap lengths | `ThreeGap.three_gap_card_le_three` |
| The three lengths are `η⁺`, `η⁻`, `η⁺+η⁻` (largest = sum of the others) | `ThreeGap.three_gap_lengths_eq` |

Both are proved with **no `sorry`** and depend only on the three foundational
axioms `propext`, `Classical.choice`, `Quot.sound` that underlie Mathlib itself.

## What is distinctive

* **Uniform in the rotation number.** The same proof covers rational *and*
  irrational `a`, with no case split. Every prior formalization we found
  excludes rational `a` by hypothesis: Mayero's Coq development after
  van Ravenstein, and two independent Lean 4 developments of 2026, one of them
  proposed to
  [Mathlib as PR #40037](https://github.com/leanprover-community/mathlib4/pull/40037)
  but closed unmerged. Having searched Mathlib and the mathlib4 pull requests,
  the Archive of Formal Proofs, the Coq/Rocq contribution archive, Metamath,
  HOL Light, HOL4, Mizar and the Lean Zulip archive (all as of 4 August 2026),
  we found no earlier machine-checked formalization valid for an arbitrary
  **real** rotation number, and the theorem remains absent from Mathlib. This
  is a search result, not a claim that none exists — and it is not a priority
  claim for the formalization as such, since PR #40037 precedes this work by
  25 days.
* **First-return route.** The proof works in `[0,1)` via `Int.fract` (not
  `AddCircle`), through the two return lengths `η⁺`, `η⁻` and the
  least indices `m⁺`, `m⁻` of the orbit points `η⁺` and `1 − η⁻`. The hard
  "corner" case—that the longest gap is empty—is closed by a self-contained
  return-index/period argument that needs no irrationality hypothesis.

This is **not** a new mathematical proof of the theorem; the uniform statement
is classical, and the rational case has been treated explicitly in the
literature. The contribution is the machine-checked formalization. See the
companion paper for the full discussion of prior work.

## The paper

A companion article describing the formalization is in
[`paper/three_gap_theorem_lean.tex`](paper/three_gap_theorem_lean.tex):
*A Lean 4 Formalization of the Three-Gap (Steinhaus) Theorem, Uniform in the
Rotation Number.*

**[Download the PDF](https://github.com/dkunert/three-gap-theorem-lean/releases/latest/download/three_gap_theorem_lean.pdf)**
(built by CI from the latest tagged release), or build it yourself with
`latexmk -pdf three_gap_theorem_lean.tex` in `paper/`.

## Building

Requires the [Lean 4 toolchain](https://leanprover-community.github.io/get_started.html)
(`elan`), which picks up the pinned versions automatically:

- Lean: `leanprover/lean4:v4.29.1` (pinned in `lean-toolchain`).
- Mathlib: `v4.29.1`, exact commit
  `5e932f97dd25535344f80f9dd8da3aab83df0fe6` (pinned in `lake-manifest.json`).

```bash
# fetch the prebuilt Mathlib cache (recommended; avoids recompiling Mathlib)
lake exe cache get
# build the module
lake build
```

To inspect the trust base yourself, add to the end of `ThreeGap.lean`:

```lean
#print axioms ThreeGap.three_gap_card_le_three
-- 'ThreeGap.three_gap_card_le_three' depends on axioms:
--   [propext, Classical.choice, Quot.sound]
#print axioms ThreeGap.three_gap_lengths_eq
-- 'ThreeGap.three_gap_lengths_eq' depends on axioms:
--   [propext, Classical.choice, Quot.sound]
```

and there is no `sorry` in the file:

```bash
grep -c 'sorry' ThreeGap.lean   # 2 matches — both inside comments only
```

## Upstreamed to Mathlib

The two fractional-part absorption identities the proof relies on
(`fract_add_fract_eq`, `fract_sub_fract_eq`) have been generalized and merged
into Mathlib via
[PR #42080](https://github.com/leanprover-community/mathlib4/pull/42080)
(merged 31 August 2026): the four one-sided `@[simp]` lemmas
`Int.fract_fract_add`, `Int.fract_add_fract`, `Int.fract_fract_sub`,
`Int.fract_sub_fract` plus the two-sided corollaries
`Int.fract_fract_add_fract` and `Int.fract_fract_sub_fract`, in
`Mathlib.Algebra.Order.Floor.Ring`. This module pins a pre-merge Mathlib
version and therefore keeps its local proofs.

## Companion work

The orbit `{ i·a mod 1 : i < N }` is, for rational `a`, the same kind of
projected point set as those produced by the one-dimensional rational
cut-and-project construction of the companion project.  Its gap
**sequence** and minimal period (under both the multiset and set
conventions) are studied there:
<https://github.com/dkunert/cut-and-project>.

## Provenance

The Lean formalization, the proof strategy, and a first draft of the companion
paper were produced by Anthropic's Claude (Claude Opus 4.8) through the
Claude Code agent, under the author's direction and coaching. The revisions
of the paper since version `v1.3` were drafted by Claude Fable 5.2, again
through the Claude Code agent, and approved by the author; the present version
follows reviews by OpenAI's GPT-6.2 Astra and Google's Gemini 4 Neon, whose
findings Claude Fable 5.2 verified. The author accepts full responsibility for the results and any
errors. The correctness of
the results rests not on this provenance but on the Lean 4 kernel: anyone can
rebuild the module and inspect the axiom list above.

## License

MIT — see [`LICENSE`](LICENSE). © 2026 Dirk Kunert.
