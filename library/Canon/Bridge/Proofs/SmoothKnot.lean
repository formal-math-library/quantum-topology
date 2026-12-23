/-
Smooth knots of the 3-sphere, as parametrized links and as subsets.
-/
import Canon.Knot.Basic
import Canon.Other.Proofs.Knot.Sphere.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Parametrized knots of the 3-sphere and smooth knots as subsets

The image of a parametrized knot of the 3-sphere, a link with one component of period `2π`, is a
smooth knot in the sense of a closed curve of period one in `ℝ⁴`.
-/

open scoped Manifold ContDiff
open Metric

namespace Knot.Link

/-- The image of a parametrized knot of the 3-sphere is a smooth knot: the curve
`t ↦ K (2π t)`, read in `ℝ⁴`, is smooth, has period one, is injective modulo its period and has
nowhere vanishing velocity. -/
theorem isSmoothKnot_carrier (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Canon.IsSmoothKnot K.carrier := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  set g : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => (K 0 t : EuclideanSpace ℝ (Fin 4))
  have hg : ContDiff ℝ ∞ g :=
    contMDiff_iff_contDiff.1 ((contMDiff_coe_sphere (n := 3)).comp (K.contMDiff 0))
  refine ⟨fun t => g (2 * Real.pi * t), hg.comp (contDiff_const.mul contDiff_id), fun t => ?_,
    fun t h => ?_, fun s t h => ?_, ?_⟩
  · simp only [mul_add, mul_one]
    exact congrArg Subtype.val (K.periodic 0 _)
  · rw [deriv_comp_mul_left, smul_eq_zero_iff_right hπ] at h
    apply K.mfderiv_ne_zero 0 (2 * Real.pi * t)
    have hc := mfderiv_comp (2 * Real.pi * t)
      ((contMDiff_coe_sphere (m := ∞) (n := 3) (K 0 (2 * Real.pi * t))).mdifferentiableAt
        (by simp))
      (((K.contMDiff 0) (2 * Real.pi * t)).mdifferentiableAt (by simp))
    have h0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) g (2 * Real.pi * t) = 0 := by
      rw [mfderiv_eq_fderiv, ← toSpanSingleton_deriv, h,
        ContinuousLinearMap.toSpanSingleton_zero]
      rfl
    refine ContinuousLinearMap.ext fun v => injective_mvfderiv_subtypeVal_sphere _ ?_
    exact ((DFunLike.congr_fun (hc.symm.trans h0) v).trans (map_zero _).symm)
  · obtain ⟨-, k, hk⟩ := K.injective (Subtype.ext h : K 0 (2 * Real.pi * s) = _)
    refine ⟨-k, mul_left_cancel₀ hπ ?_⟩
    push_cast
    linarith
  · ext x
    simp only [carrier, Set.mem_image, Set.mem_iUnion, Set.mem_range, Fin.exists_fin_one]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t / (2 * Real.pi), by simp [g, mul_div_cancel₀ _ hπ]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, rfl⟩

end Knot.Link
