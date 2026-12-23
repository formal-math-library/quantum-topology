/-
The colours of the tuples at the slab of a hole.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.GenusPositive
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Profile

/-!
# The colours of tuples at a slab

A colour by a tuple of loops whose loops run inside the slabs is the base point near the ends of
every slab, at a slab it depends on the loop of its hole alone, and off it on the other loops
alone.  So the colours of a tuple and of its extensions by one element agree off the slab of the
new hole, and on it one is the constant loop and the other the loop of the new element.

## Main results

* `FusionFieldTheory.Handles.spaceColour_congr_of_le`: **off a slab.**
* `FusionFieldTheory.Handles.spaceColour_eq_base`: **at the ends of a slab.**
* `FusionFieldTheory.Handles.spaceColour_congr_slab`, `spaceColour_eq_base_of_nonpos`:
  **on a slab.**
* `FusionFieldTheory.Handles.Tower.levelTuple_snoc`, `levelTuple_of_le`: the padded tuples.
-/

open Surface.StandardModel (centre radius)
open FusionFieldTheory.Handles.Tower (halfWidth levelTuple)

noncomputable section

namespace FusionFieldTheory.Handles

variable {g : ℕ} {a : ℝ} {B : Type} [TopologicalSpace B] {b : B} {ℓ ℓ' : Fin g → Path b b}
  {j : Fin g} {q : EuclideanSpace ℝ (Fin 3)}

/-- Off the slab of a hole a colour does not see the loop of that hole. -/
theorem spaceColour_congr_of_le (h : ∀ i, i ≠ j → ℓ i = ℓ' i) (hq : a ≤ |q 0 - centre g j|) :
    spaceColour a ℓ q = spaceColour a ℓ' q :=
  planarColour_congr fun i hi _ => h i fun hij => (hij ▸ hi).not_ge hq

/-- On the slab of a hole, as wide as half the radius, a colour sees the loop of that hole
alone. -/
theorem spaceColour_congr_slab (ha : a ≤ halfWidth g) (h : ℓ j = ℓ' j)
    (hq : |q 0 - centre g j| ≤ halfWidth g) :
    spaceColour a ℓ q = spaceColour a ℓ' q :=
  planarColour_congr fun i hi _ => by
    rcases eq_or_ne j i with rfl | hij
    · exact h
    · have h5 := Tower.lt_abs_sub_centre hij hq
      have hw := Tower.halfWidth_pos j
      have h' : |q 0 - centre g i| < a := hi
      exact absurd h' (by linarith : a ≤ |q 0 - centre g i|).not_gt

/-- Below the axis and on it a colour is the base point. -/
theorem spaceColour_eq_base_of_nonpos (hq : q 1 ≤ 0) : spaceColour a ℓ q = b :=
  planarColour_of_forall ℓ fun _ => Or.inr hq

/-- Near the ends of a slab, where the loops have run, a colour is the base point. -/
theorem spaceColour_eq_base (ha : a ≤ halfWidth g) (hl : a ≤ |q 0 - centre g j|)
    (hu : |q 0 - centre g j| ≤ halfWidth g) : spaceColour a ℓ q = b :=
  planarColour_of_forall ℓ fun i => Or.inl <| by
    rcases eq_or_ne j i with rfl | hij
    · exact hl
    · have h5 := Tower.lt_abs_sub_centre hij hu
      have hw := Tower.halfWidth_pos j
      show a ≤ |q 0 - centre g i|
      linarith

namespace Tower

variable {G : Type} [Group G] {m : ℕ}

/-- The holes beyond a tuple have the element one. -/
theorem levelTuple_of_le (z : Fin m → G) {i : Fin g} (hi : m ≤ i) : levelTuple g z i = 1 :=
  dif_neg hi.not_gt

/-- The extension of a tuple has the new element at its hole and the old elements elsewhere. -/
theorem levelTuple_snoc (z : Fin m → G) (t : G) (i : Fin g) :
    levelTuple g (Fin.snoc z t : Fin (m + 1) → G) i =
      if (i : ℕ) = m then t else levelTuple g z i := by
  unfold levelTuple
  rcases lt_trichotomy (i : ℕ) m with h | h | h
  · rw [dif_pos (Nat.lt_succ_of_lt h), if_neg h.ne, dif_pos h]
    exact Fin.snoc_castSucc (α := fun _ => G) t z ⟨i, h⟩
  · rw [if_pos h, dif_pos (by omega)]
    subst h
    exact Fin.snoc_last (α := fun _ => G) t z
  · rw [dif_neg (by omega), if_neg h.ne', dif_neg (by omega)]

/-- A tuple and its extensions have one element at every hole but the new one. -/
theorem levelTuple_snoc_of_ne (z : Fin m → G) (t : G) {i : Fin g} (hi : (i : ℕ) ≠ m) :
    levelTuple g (Fin.snoc z t : Fin (m + 1) → G) i = levelTuple g z i := by
  rw [levelTuple_snoc, if_neg hi]

end Tower

end FusionFieldTheory.Handles
