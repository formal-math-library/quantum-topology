/-
Two markings of the sphere with four holes by straight triangles.
-/
import Canon.BordismPresentation.GenusZero.Witnesses.FusionEdge
import Canon.Lemmas.FurtherNotions.SeamMovesTests.StandardMarking

/-!
# Markings of the sphere with four holes

The disc of radius `4` with holes about `-2`, `0` and `2` has a marking with the cut `|z + 1| = 2`
and one with the cut `|z - 1| = 2`.  Their seams lie below the holes.  A fusion leads from the one
to the other.

## Main definitions

* `FurtherNotions.SeamMoves.leftCut`, `FurtherNotions.SeamMoves.rightCut`: the two markings.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar Surface.FusionWitness FurtherTheory

noncomputable section

namespace FurtherNotions.SeamMoves

/-- The marking of the sphere with four holes with the cut around the first two holes. -/
def leftCut : FurtherTheory.Marking eSurface IsStraightTriangle :=
  ofStandard fusionMarking BordismPresentation.FusionEdge.isStandard_fusionMarking

/-- The marking of the sphere with four holes with the cut around the last two holes. -/
def rightCut : FurtherTheory.Marking eSurface IsStraightTriangle :=
  ofStandard mirrorMarking BordismPresentation.FusionEdge.isStandard_mirrorMarking

/-- The two circles of a fusion cross in two points. -/
theorem sphere_inter_sphere :
    sphere (-1 : ℂ) 2 ∩ sphere 1 2 = {√3 * Complex.I, -(√3 * Complex.I)} := by
  have hs : ∀ z w : ℂ, z ∈ sphere w 2 ↔ (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 = 4 := fun z w => by
    rw [mem_sphere_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_two, Complex.sq_norm,
      Complex.normSq_apply]
    norm_num [sq]
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  ext z
  rw [mem_inter_iff, hs, hs, mem_insert_iff, mem_singleton_iff, Complex.ext_iff, Complex.ext_iff]
  simp only [Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one, neg_zero, sub_zero]
  constructor
  · rintro ⟨h1, h2⟩
    have h0 : z.re = 0 := by linarith
    have hi : (z.im - √3) * (z.im + √3) = 0 := by
      rw [h0] at h1
      linear_combination h1 - h3
    rcases mul_eq_zero.1 hi with h | h
    exacts [.inl ⟨h0, by linarith⟩, .inr ⟨h0, by linarith⟩]
  · rintro (⟨h0, h⟩ | ⟨h0, h⟩) <;> rw [h0, h] <;> constructor <;> linear_combination h3

/-- A fusion of markings by graphs leads from the one to the other. -/
theorem isFusionMove_leftCut : leftCut.IsFusionMove rightCut :=
  Marking.isFusionMove_of_seams (isOfSeams_ofStandard _ _) (isOfSeams_ofStandard _ _) isFusionMove

end FurtherNotions.SeamMoves
