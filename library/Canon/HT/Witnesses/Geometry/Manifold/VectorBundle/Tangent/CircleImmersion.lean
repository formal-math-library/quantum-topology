import Canon.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

namespace TangentCircleImmersionModels

open Manifold Metric
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

theorem isSmoothImmersion_coe_circle :
    IsSmoothImmersion (𝓡 1) 𝓘(ℝ, ℂ) ((↑) : sphere (0 : ℂ) 1 → ℂ) := by
  refine ⟨contMDiff_coe_sphere, fun v => ?_⟩
  convert! injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) v

theorem injective_fderiv_sq_complex (z : ℂ) (hz : z ≠ 0) :
    Function.Injective (fderiv ℝ (fun w : ℂ => w ^ 2) z) := by
  have h := ((hasDerivAt_pow 2 z).hasFDerivAt.restrictScalars ℝ).fderiv
  rw [h]
  intro a b hab
  have hc : ((2 : ℕ) : ℂ) * z ^ (2 - 1) ≠ 0 := by simpa using hz
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply, smul_eq_mul] at hab
  exact mul_right_cancel₀ hc hab

theorem isSmoothImmersion_sq_circle_not_injective :
    IsSmoothImmersion (𝓡 1) 𝓘(ℝ, ℂ) ((fun w : ℂ => w ^ 2) ∘ ((↑) : sphere (0 : ℂ) 1 → ℂ)) ∧
      ¬ Function.Injective ((fun w : ℂ => w ^ 2) ∘ ((↑) : sphere (0 : ℂ) 1 → ℂ)) := by
  have hι := isSmoothImmersion_coe_circle
  have hg : ContDiff ℝ ∞ (fun w : ℂ => w ^ 2) := contDiff_id.pow 2
  refine ⟨⟨hg.contMDiff.comp hι.1, fun v => ?_⟩, ?_⟩
  · have hv : (v : ℂ) ≠ 0 := ne_zero_of_mem_unit_sphere v
    rw [mfderiv_comp (x := v) ((hg.differentiable (by simp)).differentiableAt.mdifferentiableAt)
      (hι.1.mdifferentiableAt (by simp)), ContinuousLinearMap.coe_comp', mfderiv_eq_fderiv]
    exact (injective_fderiv_sq_complex (v : ℂ) hv).comp (hι.2 v)
  · intro h
    have h1 := congrArg (fun z : sphere (0 : ℂ) 1 => (z : ℂ).re)
      (h (a₁ := ⟨1, by simp⟩) (a₂ := ⟨-1, by simp⟩) (by simp))
    norm_num at h1

end TangentCircleImmersionModels
