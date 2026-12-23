import Mathlib.Data.Nat.Init

/-!
# Reflexive globular sets

A reflexive globular set has a set of `n`-cells for every natural number `n`, source and target
maps from the `(n + 1)`-cells to the `n`-cells subject to the globular identities, and identity
maps from the `n`-cells to the `(n + 1)`-cells that are sections of both.

## Main definitions

* `CategoryTheory.ReflexiveGlobularSet`: reflexive globular sets.
* `CategoryTheory.ReflexiveGlobularSet.unitCell`: the iterated identities on a `0`-cell.
-/

namespace CategoryTheory

universe u

/-- A reflexive globular set: sets `cell j` of `j`-cells for every natural number `j`, source and
target maps `src`, `tgt` from the `(j + 1)`-cells to the `j`-cells with `src ∘ src = src ∘ tgt`
and `tgt ∘ src = tgt ∘ tgt`, and identity maps `ident` from the `j`-cells to the `(j + 1)`-cells
with `src ∘ ident = id` and `tgt ∘ ident = id`.

See more: standard textbooks -/
structure ReflexiveGlobularSet where
  /-- The set of `j`-cells. -/
  cell : ℕ → Type u
  /-- The source of a `(j + 1)`-cell. -/
  src {j : ℕ} : cell (j + 1) → cell j
  /-- The target of a `(j + 1)`-cell. -/
  tgt {j : ℕ} : cell (j + 1) → cell j
  /-- The identity `(j + 1)`-cell on a `j`-cell. -/
  ident {j : ℕ} : cell j → cell (j + 1)
  src_ident {j : ℕ} (a : cell j) : src (ident a) = a
  tgt_ident {j : ℕ} (a : cell j) : tgt (ident a) = a
  src_src {j : ℕ} (a : cell (j + 2)) : src (src a) = src (tgt a)
  tgt_tgt {j : ℕ} (a : cell (j + 2)) : tgt (src a) = tgt (tgt a)

namespace ReflexiveGlobularSet

/-- The iterated identities on a `0`-cell `e`: the `0`-th one is `e` itself, and the
`(i + 1)`-st one is the identity cell on the `i`-th one.

See more: standard textbooks -/
def unitCell (G : ReflexiveGlobularSet.{u}) (e : G.cell 0) : (i : ℕ) → G.cell i
  | 0 => e
  | i + 1 => G.ident (unitCell G e i)

end ReflexiveGlobularSet

end CategoryTheory
