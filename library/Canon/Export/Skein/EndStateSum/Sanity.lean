/-
Tests for the sum of the states of a stated tangle over a set.
-/
import Canon.Export.Skein.EndStateSum
import Canon.Skein.LeadingTerm
import Canon.Lemmas.Skein.EdgeStateSum
import Canon.Lemmas.Skein.PuncturedStateSum

/-!
# Tests for sums of states

* Value. The arc around the origin of the punctured half-plane has over its first end the state
  there, over the whole surface the sum of its two states and over no point the sum `0`.
* Degenerate case. The empty tangle has the sum `0`.
* Property. Over a boundary edge the sum is the degree along the edge; it is the sum of the
  labels of the ends in any parametrisation and additive under stacking.
-/

namespace Export.EndStateSumSanity

open scoped Manifold ContDiff
open Skein Set

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- Over a boundary edge the sum of the states is the degree along the edge. -/
theorem endStateSum_edge (K : StatedSurfaceTangle I S) (b : ConnectedComponents (I.boundary S)) :
    endStateSum K (Subtype.val '' (ConnectedComponents.mk ⁻¹' {b})) = K.edgeDegree b :=
  rfl

variable [T2Space S]

open Classical in
/-- In every parametrisation the sum is that of the labels of the ends over the set. -/
theorem endStateSum_eq_sum (K : StatedSurfaceTangle I S) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleParam I (I.boundary S) c a) {σ : Fin m → Bool → ℤˣ}
    (he : K.1.2 = bandEnds a σ) (C : Set S) :
    endStateSum K C = ∑ e : Fin m × Bool,
      if (a e.1 (endParam e.2, 0)).1 ∈ C then ((σ e.1 e.2 : ℤˣ) : ℤ) else 0 :=
  (StatedTangle.card_sub_card_eq_stateSum K C).trans (K.stateSum_eq h he C)

/-- The empty tangle has the sum `0`. -/
theorem endStateSum_empty (C : Set S) :
    endStateSum (StatedTangle.empty I (I.boundary S) ℤˣ) C = 0 :=
  (StatedTangle.card_sub_card_eq_stateSum _ C).trans (StatedTangle.stateSum_empty C)

/-- The sums of a stack add up. -/
theorem endStateSum_stack (K L : StatedSurfaceTangle I S) (C : Set S) :
    endStateSum (K.stack L) C = endStateSum K C + endStateSum L C := by
  unfold endStateSum
  rw [StatedTangle.card_sub_card_eq_stateSum, StatedTangle.card_sub_card_eq_stateSum,
    StatedTangle.card_sub_card_eq_stateSum, StatedTangle.stateSum_stack]

end General

section Arc

open Skein.PuncturedHalfPlane

/-- The half-plane is a Hausdorff space. -/
local instance : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- Over its first end the arc with the states `μ`, `ν` has the sum `μ`. -/
theorem endStateSum_arc_first (μ ν : ℤˣ) :
    endStateSum (cornerTangle μ ν) {curve 0} = (μ : ℤ) := by
  classical
  have h : curve 1 ≠ curve 0 := fun h => by
    have h' := congrArg (fun p : puncturedHalfPlane => (p : EuclideanHalfSpace 2).val 1) h
    simp only [curve_one_val_one, curve_zero_val_one] at h'
    norm_num at h'
  unfold endStateSum
  rw [StatedTangle.card_sub_card_eq_stateSum, stateSum_cornerTangle]
  simp [h]

/-- Over the whole surface the arc has the sum of its two states. -/
theorem endStateSum_arc_univ (μ ν : ℤˣ) :
    endStateSum (cornerTangle μ ν) univ = (μ : ℤ) + (ν : ℤ) := by
  classical
  unfold endStateSum
  rw [StatedTangle.card_sub_card_eq_stateSum, stateSum_cornerTangle]
  simp

/-- Over no point the arc has the sum `0`. -/
theorem endStateSum_arc_empty (μ ν : ℤˣ) : endStateSum (cornerTangle μ ν) ∅ = 0 := by
  classical
  unfold endStateSum
  rw [StatedTangle.card_sub_card_eq_stateSum, stateSum_cornerTangle]
  simp

end Arc

end Export.EndStateSumSanity
