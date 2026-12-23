/-
Small motions of a surface in a holomorphic chart are diffeomorphisms.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.GenericCurves.Basic
import Canon.Lemmas.FloerAnalysis.Stab.AppendPointSmooth
import Canon.Lemmas.FloerAnalysis.Stab.SupportedDiffeo
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Small motions of a surface

In a holomorphic chart of a Riemann surface add to the coordinate a smooth function with compact
support in the image of the chart.  If its derivative has norm at most one half, this is an
orientation preserving diffeomorphism of the surface.

## Main results

* `FloerAnalysis.GenericCurves.exists_diffeomorph_shift`: the diffeomorphism.
-/

open Set
open scoped Manifold ContDiff NNReal

namespace FloerAnalysis.GenericCurves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {φ : OpenPartialHomeomorph S ℂ}

/-- The inverse of a holomorphic chart has positive Jacobian determinant. -/
theorem det_mfderiv_symm_pos_of_mem_maximalAtlas (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    {z : ℂ} (hz : z ∈ φ.target) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm z : ℂ →L[ℝ] ℂ).det := by
  have hd : φ.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩
  exact BP.det_mfderiv_pos_of_complex (hd.mdifferentiableAt_symm hz)
    (hd.symm.mfderiv_injective hz)

/-- **Small motions are diffeomorphisms.**  A smooth function with compact support in the image of
a holomorphic chart, with derivative of norm at most one half, moves the surface by an orientation
preserving diffeomorphism. -/
theorem exists_diffeomorph_shift [RiemannSurface S]
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {h : ℂ → ℂ} (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) (hs : tsupport h ⊆ φ.target) (hd : ∀ z, ‖fderiv ℝ h z‖ ≤ 1 / 2) :
    ∃ Θ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, ⇑Θ = shift φ h ∧ IsOrientationPreservingOn Θ univ := by
  have hL : LipschitzWith (1 / 2 : ℝ≥0) h :=
    lipschitzWith_of_nnnorm_fderiv_le (hh.differentiable (by simp)) fun z => hd z
  have hreal := mem_maximalAtlas_real hφ
  obtain ⟨Θ, hΘ, hin, hout⟩ := exists_supportedDiffeo_of_det_mul_pos
    (contMDiffOn_of_mem_maximalAtlas hreal) (contMDiffOn_symm_of_mem_maximalAtlas hreal)
    (fun z hz w hw => mul_pos (det_mfderiv_symm_pos_of_mem_maximalAtlas hφ hz)
      (det_mfderiv_symm_pos_of_mem_maximalAtlas hφ hw))
    (PlaneDiffeo.isOrientedDiffeo_perturbation hL (by norm_num) hh) hc hs fun z hz => by
      rw [LipschitzPerturbation.homeomorph_apply, image_eq_zero_of_notMem_tsupport hz, add_zero]
  refine ⟨Θ, funext fun p => ?_, hΘ⟩
  by_cases hp : p ∈ φ.source
  · have hp' := hin _ (φ.map_source hp)
    rw [φ.left_inv hp, LipschitzPerturbation.homeomorph_apply] at hp'
    rw [shift, if_pos hp, hp']
  · rw [shift, if_neg hp]
    exact hout p fun ⟨z, hz, hzp⟩ => hp (hzp ▸ φ.map_target (hs hz))

end FloerAnalysis.GenericCurves
