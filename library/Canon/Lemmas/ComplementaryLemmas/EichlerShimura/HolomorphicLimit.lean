import Canon.Lemmas.ComplementaryLemmas.EichlerShimura.Harmonic

/-!
# The gradient with the smallest energy is holomorphic

Let `w` be a smooth real function on the upper half plane with constant periods `u` and finite
energy over `Γ \ ℍ`. Then there is a holomorphic function `k` on the upper half plane that is the
limit of gradients of functions with periods `u`, by Weyl's lemma.

## Main results

* `ComplementaryLemmas.EichlerShimura.exists_holomorphic_limit`
-/

open UpperHalfPlane hiding I
open Complex MeasureTheory Set Filter Topology
open StableMappingClass.Moduli (wirtingerBar)
open scoped ContDiff ComplexConjugate MatrixGroups ENNReal NNReal

noncomputable section

namespace ComplementaryLemmas.EichlerShimura

variable {Γ : Subgroup SL(2, ℤ)} {u : SL(2, ℤ) → ℝ} {w φ : ℂ → ℝ} {ν : Measure ℍ}

/-- Integrability for the hyperbolic measure and for the Lebesgue measure. -/
theorem integrable_iff_integrableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℂ → E) : Integrable (fun z : ℍ ↦ F z) ↔
      IntegrableOn (fun z ↦ (z.im ^ 2)⁻¹ • F z) upperHalfPlaneSet := by
  have h1 : Measurable fun z : ℍ ↦ NNReal.mk z.im z.im_pos.le :=
    UpperHalfPlane.continuous_im.measurable.subtype_mk
  have hm : Measurable fun z : ℍ ↦ (1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2 :=
    (measurable_const.div h1).pow_const 2
  rw [volume_def, integrable_withDensity_iff_integrable_smul hm, IntegrableOn, ← range_coe_eq,
    ← measurableEmbedding_coe.map_comap, measurableEmbedding_coe.integrable_map_iff]
  refine integrable_congr (ae_of_all _ fun z ↦ ?_)
  simp [NNReal.smul_def]

/-- The derivative `∂̄` of a complex function in terms of the gradients of its real and imaginary
parts. -/
theorem wirtingerBar_eq {φ : ℂ → ℂ} {z : ℂ} (hφ : DifferentiableAt ℝ φ z) :
    wirtingerBar φ z = (conj (grad (fun z ↦ (φ z).re) z) +
      I * conj (grad (fun z ↦ (φ z).im) z)) / 2 := by
  have h1 (v : ℂ) : fderiv ℝ (fun z ↦ (φ z).re) z v = (fderiv ℝ φ z v).re := by
    have h : HasFDerivAt (fun z ↦ (φ z).re) _ z := reCLM.hasFDerivAt.comp z hφ.hasFDerivAt
    rw [h.fderiv]
    rfl
  have h2 (v : ℂ) : fderiv ℝ (fun z ↦ (φ z).im) z v = (fderiv ℝ φ z v).im := by
    have h : HasFDerivAt (fun z ↦ (φ z).im) _ z := imCLM.hasFDerivAt.comp z hφ.hasFDerivAt
    rw [h.fderiv]
    rfl
  rw [wirtingerBar]
  congr 1
  apply Complex.ext <;> simp [grad, h1, h2, add_comm]

/-- A function that is square integrable over the quotient is locally integrable in the upper half
plane. -/
theorem locallyIntegrableOn_of_memLp (hν : IsQuotientMeasure Γ volume ν) {b : ℍ → ℂ}
    (hb : MemLp b 2 ν) :
    LocallyIntegrableOn (fun z ↦ b (ofComplex z) / z.im) upperHalfPlaneSet := by
  refine (locallyIntegrableOn_iff isOpen_upperHalfPlaneSet.isLocallyClosed).2 fun K hKs hK ↦ ?_
  have hL : IsCompact (UpperHalfPlane.coe ⁻¹' K) :=
    (isOpenEmbedding_coe.isInducing.isCompact_preimage_iff (range_coe_eq.symm ▸ hKs)).2 hK
  have hLfin : IsFiniteMeasure ((volume : Measure ℍ).restrict (UpperHalfPlane.coe ⁻¹' K)) :=
    ⟨by simpa using hL.measure_lt_top⟩
  let F : ℂ → ℂ := K.indicator fun z ↦ b (ofComplex z) * z.im
  have h1 : Integrable fun z : ℍ ↦ F z := by
    have h2 : (fun z : ℍ ↦ F z) = (UpperHalfPlane.coe ⁻¹' K).indicator fun z ↦ b z * z.im := by
      ext z
      by_cases hz : (z : ℂ) ∈ K
      · rw [indicator_of_mem (mem_preimage.2 hz), show F z = _ from indicator_of_mem hz _,
          ofComplex_apply, coe_im]
      · rw [indicator_of_notMem (by simpa using hz), show F z = _ from indicator_of_notMem hz _]
    rw [h2, integrable_indicator_iff hL.measurableSet]
    exact IntegrableOn.mul_continuousOn ((hν.memLp_restrict hL hb).integrable one_le_two)
      (continuous_ofReal.comp UpperHalfPlane.continuous_im).continuousOn hL
  refine (((integrable_iff_integrableOn F).1 h1).mono_set hKs).congr_fun (fun z hz ↦ ?_)
    hK.measurableSet
  have h2 : (z.im : ℂ) ≠ 0 := ofReal_ne_zero.2 (ne_of_gt (hKs hz))
  simp only [F, indicator_of_mem hz, real_smul]
  push_cast
  field_simp

/-- **The function with the smallest energy is harmonic.** If a function with periods `u` has finite
energy over the quotient, then gradients of functions with periods `u` converge in the quadratic
mean to a holomorphic function. -/
theorem exists_holomorphic_limit (hν : IsQuotientMeasure Γ volume ν) (hw : HasPeriods Γ u w)
    (h2 : MemLp (hgrad w) 2 ν) :
    ∃ k : ℂ → ℂ, DifferentiableOn ℂ k upperHalfPlaneSet ∧ MemLp (fun z : ℍ ↦ z.im * k z) 2 ν ∧
      ∃ w' : ℕ → ℂ → ℝ, (∀ n, HasPeriods Γ u (w' n)) ∧
        Tendsto (fun n ↦ eLpNorm (hgrad (w' n) - fun z : ℍ ↦ z.im * k z) 2 ν) atTop (𝓝 0) := by
  obtain ⟨b, hb, h0, w', hw', hlim⟩ := exists_orthogonal_limit hw h2
  let f : ℂ → ℂ := fun z ↦ b (ofComplex z) / z.im
  have hf : LocallyIntegrableOn f upperHalfPlaneSet := locallyIntegrableOn_of_memLp hν hb
  have hbf (z : ℍ) : z.im * f z = b z := by
    have h : (z.im : ℂ) ≠ 0 := ofReal_ne_zero.2 z.im_pos.ne'
    simp only [f, ofComplex_apply, coe_im]
    field_simp
  have hreal {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (hs : tsupport φ ⊆ upperHalfPlaneSet) : ∫ z, f z * conj (grad φ z) = 0 := by
    rw [← integral_im_mul_mul_conj_hgrad f hs]
    simp only [hbf]
    exact integral_mul_conj_hgrad_eq_zero hν hb h0 hw' hlim hφ hc hs
  have hint {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (hs : tsupport φ ⊆ upperHalfPlaneSet) : Integrable fun z ↦ f z * conj (grad φ z) := by
    rw [← integrableOn_iff_integrable_of_support_subset (s := tsupport φ) fun z hz ↦
      tsupport_conj_grad_subset φ (subset_tsupport _ (right_ne_zero_of_mul hz))]
    exact (hf.integrableOn_compact_subset hs hc).mul_continuousOn (continuous_conj.comp
      (continuousOn_univ.1 (continuousOn_grad isOpen_univ hφ.contDiffOn))).continuousOn hc
  obtain ⟨k, hk, hfk⟩ := StableMappingClass.Moduli.exists_differentiableOn_ae_eq
    isOpen_upperHalfPlaneSet hf fun φ hφ hc hs ↦ by
      have hre : tsupport (fun z ↦ (φ z).re) ⊆ tsupport φ :=
        closure_mono fun z hz h ↦ hz (by simp [h])
      have him : tsupport (fun z ↦ (φ z).im) ⊆ tsupport φ :=
        closure_mono fun z hz h ↦ hz (by simp [h])
      have hφ1 : ContDiff ℝ ∞ fun z ↦ (φ z).re := reCLM.contDiff.comp hφ
      have hφ2 : ContDiff ℝ ∞ fun z ↦ (φ z).im := imCLM.contDiff.comp hφ
      have hc1 := hc.mono' ((subset_tsupport _).trans hre)
      have hc2 := hc.mono' ((subset_tsupport _).trans him)
      have h3 (z : ℂ) : f z * wirtingerBar φ z = (f z * conj (grad (fun z ↦ (φ z).re) z) +
          I * (f z * conj (grad (fun z ↦ (φ z).im) z))) / 2 := by
        rw [wirtingerBar_eq (hφ.differentiable (by norm_num) z)]
        ring
      simp only [h3]
      rw [integral_div, integral_add (hint hφ1 hc1 (hre.trans hs))
        ((hint hφ2 hc2 (him.trans hs)).const_mul I), integral_const_mul,
        hreal hφ1 hc1 (hre.trans hs), hreal hφ2 hc2 (him.trans hs)]
      simp
  have hbk : b =ᵐ[volume] fun z : ℍ ↦ z.im * k z := by
    filter_upwards [ae_of_ae_restrict hfk] with z hz
    rw [← hbf, hz]
  have hbk' : b =ᵐ[ν] fun z : ℍ ↦ z.im * k z := hν.le.absolutelyContinuous.ae_le hbk
  exact ⟨k, hk, hb.ae_eq hbk', w', fun n ↦ (hw' n).1, hlim.congr fun n ↦
    eLpNorm_congr_ae ((ae_eq_refl _).sub hbk')⟩

end ComplementaryLemmas.EichlerShimura
