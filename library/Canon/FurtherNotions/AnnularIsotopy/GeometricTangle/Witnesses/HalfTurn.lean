/-
An isotopy that carries a circle above the hole of an annulus to a circle below the hole.
-/
import Canon.FurtherNotions.AnnularIsotopy.GeometricTangle.Witnesses.Circles
import Canon.FurtherNotions.AnnularIsotopy.GeometricTangle.Witnesses.Turning
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Carrying circles round the hole

Turning a round annulus about the hole of `A_{0,0}` by half a turn, and less near its boundary, is
an isotopy that fixes both rectangles.

* `ComparisonTheorems.AnnularIsotopy.Examples.exists_isIsotopic_reflection`: a tangle in the round annulus
  is isotopic to its reflection in the centre of the hole.
-/

namespace ComparisonTheorems.AnnularIsotopy.Examples

open Set AnnularTL PlanarAlgebra PlanarAlgebraB
open scoped ContDiff Real

/-- The angle by which a point with squared distance `ρ` from the centre of the hole is turned. -/
noncomputable def halfTurnAngle (ρ : ℝ) : ℝ :=
  π * (Real.smoothTransition (16 * ρ - 8) * Real.smoothTransition (16 - 16 * ρ))

/-- The angle of the half turn depends smoothly on the squared distance. -/
theorem contDiff_halfTurnAngle : ContDiff ℝ ∞ halfTurnAngle :=
  contDiff_const.mul ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))))

/-- A tangle in a round annulus about the hole is isotopic to its reflection in the centre of the
hole. -/
theorem exists_isIsotopic_reflection {s t : Bool} (T : GeometricTangle (.empty s) (.empty t))
    (hT : ∀ z ∈ T.curve, Complex.normSq (z - ⟨1 / 2, 1 / 2⟩) ∈ Icc (9 / 16 : ℝ) (15 / 16)) :
    ∃ T' : GeometricTangle (.empty s) (.empty t),
      T'.curve = (fun z => 1 + Complex.I - z) '' T.curve ∧ T.IsIsotopic T' := by
  have hc : ∀ z, ellipticCoord 1 ⟨1 / 2, 1 / 2⟩ z = z - ⟨1 / 2, 1 / 2⟩ := fun z => by
    apply Complex.ext <;> simp [ellipticCoord]
  have h := isAmbientIsotopyRel_turn (σ := 1) (c := ⟨1 / 2, 1 / 2⟩) (A := annulus 0 0) one_ne_zero
    contDiff_halfTurnAngle fun z => by
      by_cases hz : Complex.normSq (z - ⟨1 / 2, 1 / 2⟩) ∈ Ioo (1 / 2 : ℝ) 1
      · exact Or.inr (mem_annulus_of_normSq_sub hz)
      · refine Or.inl ?_
        rw [hc, halfTurnAngle]
        rcases le_or_gt (Complex.normSq (z - ⟨1 / 2, 1 / 2⟩)) (1 / 2) with h1 | h1
        · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, mul_zero]
        · have h2 := not_lt.1 fun h2 => hz ⟨h1, h2⟩
          rw [Real.smoothTransition.zero_of_nonpos (x := 16 - _) (by linarith), mul_zero, mul_zero]
  obtain ⟨T', hT', hi⟩ := exists_isIsotopic_of_isAmbientIsotopyRel T h
  refine ⟨T', hT'.trans (image_congr fun z hz => ?_), hi⟩
  have h1 := hT z hz
  apply ellipticCoord_injective (σ := 1) (c := ⟨1 / 2, 1 / 2⟩) one_ne_zero
  rw [ellipticCoord_turn one_ne_zero, hc, hc, halfTurnAngle,
    Real.smoothTransition.one_of_one_le (by linarith [h1.1]),
    Real.smoothTransition.one_of_one_le (by linarith [h1.2]), one_mul, mul_one, mul_one,
    Complex.exp_pi_mul_I]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.I_re, mul_neg, mul_one,
      Complex.neg_re]
    ring
  · simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.I_im, mul_neg, mul_one,
      Complex.neg_im]
    ring

end ComparisonTheorems.AnnularIsotopy.Examples
