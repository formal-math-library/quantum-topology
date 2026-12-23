/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Bord.Frontier
import Canon.Lemmas.DefectTQFT.Orbifold.FlagSigns

/-!
# The cofaces of the codimension one simplices of a stratum

A simplex of codimension one in its stratum has one coface in the stratum if it lies at an end,
and otherwise two, which induce opposite signs on it.

## Main definitions

* `DefectTQFT.StratifiedComplex.IsCoface`, `DefectTQFT.StratifiedComplex.cofaceSign`;
* `DefectTQFT.StratifiedComplex.HasFacets K E`: this property, for the simplices `E` at the ends.
-/

open Finset

noncomputable section

namespace DefectTQFT.StratifiedComplex

universe u

variable {n : ℕ} {L : Fin (n + 1) → Type u}

/-- The vertex `a` extends `f` to a simplex of the same stratum. -/
def IsCoface {c : ℕ} (K : StratifiedComplex L c) (f : Finset ℕ) (a : ℕ) : Prop :=
  a ∉ f ∧ K.label (insert a f) = K.label f

/-- The sign of the listing of `f` followed by `a`. -/
def cofaceSign {c : ℕ} (K : StratifiedComplex L c) (f : Finset ℕ) (a : ℕ) : ℤˣ :=
  natSign K.orient (f.sort (· ≤ ·) ++ [a])

/-- The simplices `E` form ends of `K` and every simplex of codimension one in its stratum has
the cofaces of a manifold with these ends, oriented coherently. -/
structure HasFacets (K : StratifiedComplex L 0) (E : Set (Finset ℕ)) : Prop where
  /-- Faces lie in the same stratum or in one of smaller index. -/
  frontier : K.Frontier
  /-- The ends consist of simplices. -/
  subset : E ⊆ K.faces
  /-- The ends are closed under faces. -/
  mono : ∀ s ∈ E, ∀ t ⊆ s, t.Nonempty → t ∈ E
  /-- No simplex of the ends is top in its stratum. -/
  card_le : ∀ s ∈ E, ∀ x, K.label s = some x → s.card ≤ x.1
  /-- A simplex at an end has one coface. -/
  exists_one : ∀ f ∈ E, ∀ x, K.label f = some x → f.card = x.1 →
    ∃ a, ∀ b, K.IsCoface f b ↔ b = a
  /-- A simplex off the ends has two cofaces with opposite signs. -/
  exists_two : ∀ f ∉ E, ∀ x, K.label f = some x → f.card = x.1 →
    ∃ a b, a ≠ b ∧ (∀ d, K.IsCoface f d ↔ d = a ∨ d = b) ∧
      K.cofaceSign f b = -K.cofaceSign f a

end DefectTQFT.StratifiedComplex
