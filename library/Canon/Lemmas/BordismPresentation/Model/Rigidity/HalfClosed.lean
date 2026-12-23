/-
Closed halves of the pieces of a Frobeniusator.
-/
import Canon.Lemmas.BordismPresentation.Model.Rigidity.HalfInter
import Canon.Lemmas.BordismPresentation.Model.TimeReverse

/-!
# Closed halves

The half circles are closed and each has a point off the other, and the flip of a cylinder keeps
the segments over a set.

## Main results

* `BordismPresentation.Rigidity.isClosed_halfCircle`.
* `exists_mem_halfCircle_notMem`, `cylinderFlip_mem_segmentSet`.
-/

open scoped Manifold ContDiff
open Set BordismB
open BordismPresentation.Model

noncomputable section

namespace BordismPresentation.Rigidity

/-- A half circle is closed. -/
theorem isClosed_halfCircle (b : Bool) : IsClosed (halfCircle b) :=
  (isClosed_halfPlane b).preimage continuous_circleVal

/-- Each half circle has a point off the other. -/
theorem exists_mem_halfCircle_notMem (b : Bool) : ∃ y, y ∈ halfCircle b ∧ y ∉ halfCircle (!b) := by
  have h : ∀ t : ℝ, (circleVal (Circle.exp t : Circle)).im = Real.sin t := fun t => by
    show ((Circle.exp t : Circle) : ℂ).im = _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  cases b
  · refine ⟨(Circle.exp (-(Real.pi / 2)) : Circle), show (circleVal _).im ≤ 0 from ?_,
      fun h' => absurd (show 0 ≤ (circleVal _).im from h') ?_⟩ <;> rw [h] <;> simp
  · refine ⟨(Circle.exp (Real.pi / 2) : Circle), show 0 ≤ (circleVal _).im from ?_,
      fun h' => absurd (show (circleVal _).im ≤ 0 from h') ?_⟩ <;> rw [h] <;> simp

/-- The flip of the cylinder keeps the segments over a set. -/
theorem cylinderFlip_mem_segmentSet {m : ℕ} (M : ClosedOrientedManifold m) (R : Set M.carrier)
    (c : (cylinder M).carrier) : cylinderFlip M c ∈ segmentSet R ↔ c ∈ segmentSet R := by
  show (cylinderDiffeomorph M (cylinderFlip M c)).2 ∈ R ↔ (cylinderDiffeomorph M c).2 ∈ R
  simp [cylinderFlip]

end BordismPresentation.Rigidity
