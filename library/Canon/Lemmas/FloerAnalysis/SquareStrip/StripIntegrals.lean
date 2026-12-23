/-
Integrals over a strip.
-/
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Integrals over a strip

Integrals of continuous functions with compact support over the strip `[α, β] × ℝ` are double
integrals. Derivatives are integrated by their values on the edges.

## Main results

* `FloerAnalysis.setIntegral_strip`: double integrals.
* `FloerAnalysis.setIntegral_strip_le`: functions that are compared at each time.
* `FloerAnalysis.setIntegral_fderiv_one`: derivatives across the strip.
* `FloerAnalysis.setIntegral_fderiv_I`: derivatives along the strip.
-/

open Complex MeasureTheory Set

namespace FloerAnalysis

variable {α β : ℝ}

private theorem integrable_strip {F : ℂ → ℝ} (hF : Continuous F) (hFc : HasCompactSupport F) :
    Integrable (fun p : ℝ × ℝ => F ⟨p.1, p.2⟩) ((volume.restrict (Icc α β)).prod volume) := by
  rw [Measure.restrict_prod_eq_prod_univ]
  exact ((volume_preserving_equiv_real_prod.symm.integrable_comp_emb
    measurableEquivRealProd.symm.measurableEmbedding).2
      (hF.integrable_of_hasCompactSupport hFc)).restrict

/-- **Integrals over a strip** as double integrals. -/
theorem setIntegral_strip {F : ℂ → ℝ} (hF : Continuous F) (hFc : HasCompactSupport F) :
    ∫ z in {z : ℂ | z.re ∈ Icc α β}, F z = ∫ s in Icc α β, ∫ t : ℝ, F ⟨s, t⟩ ∧
      ∫ z in {z : ℂ | z.re ∈ Icc α β}, F z = ∫ t : ℝ, ∫ s in Icc α β, F ⟨s, t⟩ := by
  have h1 : ∫ z in {z : ℂ | z.re ∈ Icc α β}, F z =
      ∫ p, F ⟨p.1, p.2⟩ ∂(volume.restrict (Icc α β)).prod volume := by
    rw [← volume_preserving_equiv_real_prod.symm.setIntegral_preimage_emb
      measurableEquivRealProd.symm.measurableEmbedding, Measure.restrict_prod_eq_prod_univ,
      ← Measure.volume_eq_prod]
    congr 2
    ext p
    simp [measurableEquivRealProd]
  rw [h1]
  exact ⟨integral_prod _ (integrable_strip hF hFc), integral_prod_symm _ (integrable_strip hF hFc)⟩

/-- Integrals over strips of functions that are compared at each time. -/
theorem setIntegral_strip_le {α' β' : ℝ} {F G : ℂ → ℝ} (hF : Continuous F)
    (hFc : HasCompactSupport F) (hG : Continuous G) (hGc : HasCompactSupport G)
    (h : ∀ t, ∫ s in Icc α β, F ⟨s, t⟩ ≤ ∫ s in Icc α' β', G ⟨s, t⟩) :
    ∫ z in {z : ℂ | z.re ∈ Icc α β}, F z ≤ ∫ z in {z : ℂ | z.re ∈ Icc α' β'}, G z := by
  rw [(setIntegral_strip hF hFc).2, (setIntegral_strip hG hGc).2]
  exact integral_mono (integrable_strip hF hFc).integral_prod_right
    (integrable_strip hG hGc).integral_prod_right h

/-- **The integral of a derivative across the strip** is given by the values on the edges. -/
theorem setIntegral_fderiv_one (hαβ : α ≤ β) {G : ℂ → ℝ} (hG : ContDiff ℝ 1 G)
    (hGc : HasCompactSupport G) :
    ∫ z in {z : ℂ | z.re ∈ Icc α β}, fderiv ℝ G z 1 = ∫ t : ℝ, (G ⟨β, t⟩ - G ⟨α, t⟩) := by
  have h1 : Continuous fun z => fderiv ℝ G z 1 :=
    (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [(setIntegral_strip h1 (hGc.fderiv_apply ℝ 1)).2]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have h2 (s : ℝ) : HasDerivAt (fun s : ℝ => (⟨s, t⟩ : ℂ)) 1 s := by
    simpa [← mk_eq_add_mul_I] using (hasDerivAt_id s).ofReal_comp.add_const (t * I)
  have h3 (s : ℝ) : HasDerivAt (fun s : ℝ => G ⟨s, t⟩) (fderiv ℝ G ⟨s, t⟩ 1) s :=
    (hG.differentiable one_ne_zero ⟨s, t⟩).hasFDerivAt.comp_hasDerivAt s (h2 s)
  have h4 : Continuous fun s : ℝ => fderiv ℝ G ⟨s, t⟩ 1 :=
    h1.comp (continuous_iff_continuousAt.2 fun s => (h2 s).continuousAt)
  simp only
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hαβ,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h3 s) (h4.intervalIntegrable _ _)]

/-- The integral of a derivative in the time is zero. -/
theorem setIntegral_eq_zero_of_hasDerivAt {F F' : ℂ → ℝ} (hF : Continuous F)
    (hFc : HasCompactSupport F) (hF' : Continuous F') (hFc' : HasCompactSupport F')
    (h : ∀ s ∈ Icc α β, ∀ t, HasDerivAt (fun t => F ⟨s, t⟩) (F' ⟨s, t⟩) t) :
    ∫ z in {z : ℂ | z.re ∈ Icc α β}, F' z = 0 := by
  rw [(setIntegral_strip hF' hFc').1]
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
  have h2 : Topology.IsClosedEmbedding fun t : ℝ => (⟨s, t⟩ : ℂ) :=
    (Isometry.of_dist_eq fun t t' =>
      dist_of_re_eq (z := ⟨s, t⟩) (w := ⟨s, t'⟩) rfl).isClosedEmbedding
  exact integral_eq_zero_of_hasDerivAt_of_integrable (h s hs)
    ((hF'.comp h2.continuous).integrable_of_hasCompactSupport (hFc'.comp_isClosedEmbedding h2))
    ((hF.comp h2.continuous).integrable_of_hasCompactSupport (hFc.comp_isClosedEmbedding h2))

/-- **The integral of a derivative along the strip** is zero. -/
theorem setIntegral_fderiv_I {G : ℂ → ℝ} (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G) :
    ∫ z in {z : ℂ | z.re ∈ Icc α β}, fderiv ℝ G z I = 0 :=
  setIntegral_eq_zero_of_hasDerivAt hG.continuous hGc
    ((hG.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hGc.fderiv_apply ℝ I)
      fun s _ t => (hG.differentiable one_ne_zero ⟨s, t⟩).hasFDerivAt.comp_hasDerivAt t <| by
        simpa [← mk_eq_add_mul_I] using
          ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (s : ℂ)

end FloerAnalysis
