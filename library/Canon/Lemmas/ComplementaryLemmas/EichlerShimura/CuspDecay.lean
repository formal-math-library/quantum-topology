import Canon.Lemmas.ComplementaryLemmas.EichlerShimura.LimitPeriods
import Canon.Lemmas.ComplementaryLemmas.EichlerShimura.StartFunction
import Canon.Lemmas.Supplements.SeveralVariables.LogAverage
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Finite energy implies decay at the cusps

Let `F` be a holomorphic function on the upper half plane whose real part has constant periods under
`Γ` and finite energy over `Γ \ ℍ`. Then the derivative of `F (g z)` tends to zero as `im z` tends
to infinity, for each `g` in `SL(2, ℤ)`.

## Main results

* `ComplementaryLemmas.EichlerShimura.exists_norm_grad_translate_le`
-/

open UpperHalfPlane hiding I
open Complex MeasureTheory Set Filter Topology ModularGroup Matrix.SpecialLinearGroup
open scoped ContDiff ComplexConjugate MatrixGroups ENNReal Modular

noncomputable section

namespace ComplementaryLemmas.EichlerShimura

attribute [local instance] countable_SL measurableConstSMul_SL smulInvariantMeasure_SL
  properlyDiscontinuousSMul_SL

/-- A set of width at most one above height one contains at most six translates of a point. -/
theorem tsum_indicator_le {B : Set ℍ} (h1 : ∀ v ∈ B, 1 < v.im)
    (h2 : ∀ v ∈ B, ∀ v' ∈ B, |v.re - v'.re| ≤ 1) (v : ℍ) :
    ∑' γ : SL(2, ℤ), B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (γ • v) ≤ 6 := by
  classical
  by_cases hv : ∃ γ₀ : SL(2, ℤ), γ₀ • v ∈ B
  · obtain ⟨γ₀, h₀⟩ := hv
    let E : Finset SL(2, ℤ) := ({-1, 0, 1} : Finset ℤ).image (fun n ↦ T ^ n) ∪
      ({-1, 0, 1} : Finset ℤ).image fun n ↦ -T ^ n
    have hE : E.card ≤ 6 := (Finset.card_union_le _ _).trans
      (add_le_add Finset.card_image_le Finset.card_image_le)
    rw [← (Equiv.mulRight γ₀).tsum_eq, tsum_eq_sum (s := E)]
    · refine (Finset.sum_le_card_nsmul _ _ 1 fun γ _ ↦ ?_).trans ?_
      · exact indicator_le_self' (fun _ _ ↦ zero_le_one) _
      · rw [nsmul_eq_mul, mul_one]
        exact_mod_cast hE
    · intro γ hγ
      refine indicator_of_notMem (fun h ↦ hγ ?_) _
      rw [Equiv.coe_mulRight, mul_smul] at h
      have hc : γ 1 0 = 0 := by
        by_contra h0
        have h3 := (h1 _ h).trans_le (im_smul_le_inv h0 _)
        rw [lt_div_iff₀ (γ₀ • v).im_pos, one_mul] at h3
        exact h3.not_gt (h1 _ h₀)
      have key (n : ℤ) (hn : γ • γ₀ • v = T ^ n • γ₀ • v) : n ∈ ({-1, 0, 1} : Finset ℤ) := by
        have h4 := h2 _ h _ h₀
        rw [hn, re_T_zpow_smul, add_sub_cancel_left] at h4
        have h5 : |n| ≤ 1 := by exact_mod_cast h4
        obtain ⟨h6, h7⟩ := abs_le.1 h5
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      obtain ⟨n, hn | hn⟩ := exists_eq_T_zpow_or_neg hc
      · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨n, key n (by rw [hn]), hn.symm⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_image.2 ⟨n, key n (by rw [hn, SL_neg_smul]), hn.symm⟩)
  · push Not at hv
    rw [ENNReal.tsum_eq_zero.2 fun γ ↦ indicator_of_notMem (hv γ) _]
    exact zero_le

variable {Γ : Subgroup SL(2, ℤ)} {u : SL(2, ℤ) → ℝ} {w : ℂ → ℝ} {ν : Measure ℍ}

/-- The energy of a translate over a small set is bounded by the energy near the cusps. -/
theorem setLIntegral_grad_translate_le (hν : IsQuotientMeasure Γ volume ν) (hw : HasPeriods Γ u w)
    (g : SL(2, ℤ)) {K : Set ℂ} (hK : MeasurableSet K) {A : ℝ} (hA : 1 < A)
    (h1 : ∀ v ∈ K, A ≤ v.im) (h2 : ∀ v ∈ K, ∀ v' ∈ K, |v.re - v'.re| ≤ 1) :
    ∫⁻ z in K, ‖grad (translate g w) z‖ₑ ^ 2 ≤
      6 * ∫⁻ v in {v : ℍ | A ≤ v.im + 1 / v.im}, ‖hgrad w v‖ₑ ^ 2 ∂ν := by
  have hKU : K ⊆ upperHalfPlaneSet := fun v hv ↦ (zero_lt_one.trans hA).trans_le (h1 v hv)
  set B : Set ℍ := UpperHalfPlane.coe ⁻¹' K with hB
  have hBm : MeasurableSet B := measurable_coe hK
  have hm : Measurable fun z ↦ ‖hgrad w z‖ₑ ^ 2 :=
    hw.continuous_hgrad.measurable.enorm.pow_const 2
  have hE : MeasurableSet {v : ℍ | A ≤ v.im + 1 / v.im} :=
    (isClosed_le continuous_const (UpperHalfPlane.continuous_im.add
      (continuous_const.div UpperHalfPlane.continuous_im fun v ↦ v.im_pos.ne'))).measurableSet
  let P (v : ℍ) : ℝ≥0∞ := B.indicator (fun _ ↦ 1) (g⁻¹ • v) * ‖hgrad w v‖ₑ ^ 2
  have hP : Measurable P :=
    ((measurable_const.indicator hBm).comp (measurable_const_smul g⁻¹)).mul hm
  calc ∫⁻ z in K, ‖grad (translate g w) z‖ₑ ^ 2
      = ∫⁻ v : ℍ, P (g • v) := by
        rw [← setLIntegral_hgrad hK hKU, ← lintegral_indicator hBm]
        refine lintegral_congr fun v ↦ ?_
        have h0 : ‖denom g v‖ ≠ 0 := norm_ne_zero_iff.2 (denom_ne_zero _ v)
        have h3 : ‖hgrad w (g • v)‖ₑ = ‖hgrad (translate g w) v‖ₑ := by
          rw [hgrad_smul (hw.differentiableAt _), ← ofReal_norm, ← ofReal_norm, norm_mul, norm_div,
            norm_conj, div_self h0, mul_one]
        simp only [P, inv_smul_smul, h3]
        by_cases hv : v ∈ B
        · rw [indicator_of_mem hv, indicator_of_mem hv, one_mul]
        · rw [indicator_of_notMem hv, indicator_of_notMem hv, zero_mul]
    _ = ∫⁻ v, ∑' γ : Γ, P (γ • v) ∂ν := by
        rw [(measurePreserving_smul g volume).lintegral_comp hP, hν.lintegral_tsum P hP]
    _ ≤ ∫⁻ v, {v : ℍ | A ≤ v.im + 1 / v.im}.indicator (fun v ↦ 6 * ‖hgrad w v‖ₑ ^ 2) v ∂ν := by
        refine lintegral_mono fun v ↦ ?_
        have h3 (γ : Γ) : P (γ • v) =
            B.indicator (fun _ ↦ 1) ((g⁻¹ * γ : SL(2, ℤ)) • v) * ‖hgrad w v‖ₑ ^ 2 := by
          simp only [P]
          rw [show γ • v = (γ : SL(2, ℤ)) • v from rfl, hw.enorm_hgrad_smul γ.2, mul_smul]
        simp only [h3, ENNReal.tsum_mul_right]
        have h4 := (ENNReal.tsum_comp_le_tsum_of_injective (f := fun γ : Γ ↦ g⁻¹ * (γ : SL(2, ℤ)))
          (fun a b h ↦ Subtype.ext (mul_left_cancel h))
          fun γ ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (γ • v))
        by_cases hv : A ≤ v.im + 1 / v.im
        · rw [indicator_of_mem (show v ∈ {v : ℍ | A ≤ v.im + 1 / v.im} from hv)]
          gcongr
          exact h4.trans (tsum_indicator_le (fun v hv ↦ hA.trans_le (h1 v hv))
            (fun v hv v' hv' ↦ h2 v hv v' hv') v)
        · rw [ENNReal.tsum_eq_zero.2 fun γ ↦ indicator_of_notMem (fun h ↦ hv ?_) _, zero_mul]
          · exact zero_le
          · exact (h1 _ h).trans (im_smul_le _ v)
    _ = _ := by
        rw [lintegral_indicator hE, lintegral_const_mul _ hm]

/-- The energy near the cusps is small. -/
theorem exists_setLIntegral_hgrad_le (hw : HasPeriods Γ u w) (h2 : MemLp (hgrad w) 2 ν) {c : ℝ≥0∞}
    (hc : 0 < c) : ∃ A : ℝ, 1 < A ∧
      ∫⁻ v in {v : ℍ | A ≤ v.im + 1 / v.im}, ‖hgrad w v‖ₑ ^ 2 ∂ν ≤ c := by
  have hm : Measurable fun z ↦ ‖hgrad w z‖ₑ ^ 2 :=
    hw.continuous_hgrad.measurable.enorm.pow_const 2
  have hE (A : ℝ) : MeasurableSet {v : ℍ | A ≤ v.im + 1 / v.im} :=
    (isClosed_le continuous_const (UpperHalfPlane.continuous_im.add
      (continuous_const.div UpperHalfPlane.continuous_im fun v ↦ v.im_pos.ne'))).measurableSet
  have h3 : ν.withDensity (fun z ↦ ‖hgrad w z‖ₑ ^ 2) univ ≠ ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← eLpNorm_two_sq]
    exact ENNReal.pow_ne_top h2.2.ne
  have h4 := tendsto_measure_iInter_atTop (μ := ν.withDensity fun z ↦ ‖hgrad w z‖ₑ ^ 2)
    (s := fun A : ℝ ↦ {v : ℍ | A ≤ v.im + 1 / v.im}) (fun A ↦ (hE A).nullMeasurableSet)
    (fun A B h v hv ↦ h.trans hv) ⟨0, ne_top_of_le_ne_top h3 (measure_mono (subset_univ _))⟩
  have h5 : ⋂ A : ℝ, {v : ℍ | A ≤ v.im + 1 / v.im} = ∅ := by
    refine eq_empty_of_forall_notMem fun v hv ↦ ?_
    have h6 := mem_iInter.1 hv (v.im + 1 / v.im + 1)
    simp only [mem_ofPred_eq] at h6
    linarith
  rw [h5, measure_empty] at h4
  obtain ⟨A, hA, hA1⟩ := ((h4.eventually (ge_mem_nhds hc)).and (eventually_gt_atTop 1)).exists
  refine ⟨A, hA1, ?_⟩
  rwa [Function.comp_apply, withDensity_apply _ (hE A)] at hA

/-- A holomorphic function is small if its square integral over a disc of radius `1 / 2` is
small. -/
theorem norm_le_of_lintegral_le {a : ℂ → ℂ} {z : ℂ}
    (ha : AnalyticOnNhd ℂ a (Metric.closedBall z (1 / 2))) {δ : ℝ} (hδ : 0 < δ)
    (h : ∫⁻ v in Metric.closedBall z (1 / 2), ‖a v‖ₑ ^ 2 ≤ ENNReal.ofReal (δ ^ 2 / 2)) :
    ‖a z‖ ≤ 3 * δ := by
  classical
  by_cases h0 : a z = 0
  · rw [h0, norm_zero]
    positivity
  set K := Metric.closedBall z (1 / 2) with hK
  have hKc : IsCompact K := isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn ha.continuousOn
  let G (v : ℂ) : ℝ := K.indicator (fun v ↦ (‖a v‖ / δ) ^ 2) v
  have hG0 (v : ℂ) : 0 ≤ G v := indicator_nonneg (fun v _ ↦ sq_nonneg _) v
  have hG : Measurable G := by
    have h1 := ((ha.continuousOn.norm.div_const δ).pow 2).measurable_piecewise
      (g := 0) continuousOn_const hKc.measurableSet
    rwa [piecewise_eq_indicator] at h1
  have hn (v : ℂ) : ‖a v / δ‖ = ‖a v‖ / δ := by rw [norm_div, norm_real, Real.norm_of_nonneg hδ.le]
  have h1 := Supplements.SeveralVariables.log_norm_mul_le_setIntegral (a := fun v ↦ a v / δ)
    (z := z) (s := 1 / 2) (g := G) (C := (C / δ) ^ 2) (by norm_num)
    (ha.div analyticOnNhd_const fun _ _ ↦ ofReal_ne_zero.2 hδ.ne')
    (div_ne_zero h0 (ofReal_ne_zero.2 hδ.ne')) hG (fun v ↦ ?_) fun v hv h2 ↦ ?_
  · have h2 : ∫ v in Metric.ball z (1 / 2), G v ≤ 1 / 2 := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hG0) hG.aestronglyMeasurable]
      refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ?_
      calc ∫⁻ v in Metric.ball z (1 / 2), ENNReal.ofReal (G v)
          ≤ ∫⁻ v in K, ENNReal.ofReal (G v) := lintegral_mono_set Metric.ball_subset_closedBall
        _ = ∫⁻ v in K, ENNReal.ofReal ((δ ^ 2)⁻¹) * ‖a v‖ₑ ^ 2 := by
            refine setLIntegral_congr_fun hKc.measurableSet fun v hv ↦ ?_
            simp only [G]
            rw [indicator_of_mem hv, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
              ← ENNReal.ofReal_mul (by positivity), div_pow, div_eq_inv_mul]
        _ ≤ ENNReal.ofReal ((δ ^ 2)⁻¹) * ENNReal.ofReal (δ ^ 2 / 2) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            gcongr
        _ = ENNReal.ofReal (1 / 2) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            field_simp
    have h3 : Real.log (‖a z‖ / δ) ≤ 1 := by
      rw [hn] at h1
      by_contra h4
      nlinarith [Real.two_le_pi, not_le.1 h4]
    rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hδ] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hδ.le)
  · rw [abs_of_nonneg (hG0 v)]
    refine indicator_le' (fun v hv ↦ ?_) (fun _ _ ↦ sq_nonneg _) v
    have h2 := hC v hv
    gcongr
  · rw [hn, show G v = _ from indicator_of_mem hv _]
    have h3 : 0 < ‖a v‖ / δ := by
      rw [← hn]
      exact norm_pos_iff.2 h2
    nlinarith [Real.log_le_sub_one_of_pos h3, sq_nonneg (‖a v‖ / δ - 1)]

/-- The gradient of the real part of `F (g z)` is a holomorphic function. -/
theorem analyticOnNhd_grad_translate {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (g : SL(2, ℤ)) :
    AnalyticOnNhd ℂ (grad (translate g fun z ↦ (F z).re)) upperHalfPlaneSet := by
  have h1 : DifferentiableOn ℂ (fun v ↦ F (g • ofComplex v : ℍ)) upperHalfPlaneSet := fun v hv ↦ by
    lift v to ℍ using hv
    exact (((hF.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds
      (g • ofComplex (v : ℂ)).im_pos)).comp (v : ℂ)
        (hasDerivAt_smul g v).differentiableAt)).differentiableWithinAt
  refine ((h1.analyticOnNhd isOpen_upperHalfPlaneSet).deriv).congr isOpen_upperHalfPlaneSet
    fun v hv ↦ ?_
  exact (grad_re (h1.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hv)).hasDerivAt).symm

/-- **Finite energy implies decay at the cusps.** -/
theorem exists_norm_grad_translate_le (hν : IsQuotientMeasure Γ volume ν) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet) (hw : HasPeriods Γ u fun z ↦ (F z).re)
    (h2 : MemLp (hgrad fun z ↦ (F z).re) 2 ν) (g : SL(2, ℤ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, ∀ z : ℍ, A ≤ z.im → ‖grad (translate g fun z ↦ (F z).re) z‖ ≤ ε := by
  have hc : 0 < ENNReal.ofReal ((ε / 3) ^ 2 / 2) / 6 :=
    ENNReal.div_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' (by norm_num)
  obtain ⟨A, hA1, hA⟩ := exists_setLIntegral_hgrad_le hw h2 hc
  refine ⟨A + 1 / 2, fun z hz ↦ ?_⟩
  have h1 : ∀ v ∈ Metric.closedBall (z : ℂ) (1 / 2), A ≤ v.im := fun v hv ↦ by
    have h3 := (abs_im_le_norm (v - z)).trans (mem_closedBall_iff_norm.1 hv)
    rw [sub_im, coe_im, abs_le] at h3
    linarith [h3.1]
  have h3 : ∀ v ∈ Metric.closedBall (z : ℂ) (1 / 2), ∀ v' ∈ Metric.closedBall (z : ℂ) (1 / 2),
      |v.re - v'.re| ≤ 1 := fun v hv v' hv' ↦ by
    have h4 := (abs_re_le_norm (v - z)).trans (mem_closedBall_iff_norm.1 hv)
    have h5 := (abs_re_le_norm (v' - z)).trans (mem_closedBall_iff_norm.1 hv')
    rw [sub_re, abs_le] at h4 h5
    exact abs_le.2 ⟨by linarith [h4.1, h5.2], by linarith [h4.2, h5.1]⟩
  have h4 := norm_le_of_lintegral_le (z := z) ((analyticOnNhd_grad_translate hF g).mono
    fun v hv ↦ (zero_lt_one.trans hA1).trans_le (h1 v hv)) (δ := ε / 3) (by positivity)
    ((setLIntegral_grad_translate_le hν hw g Metric.isClosed_closedBall.measurableSet hA1 h1
      h3).trans ?_)
  · linarith
  · refine (mul_le_mul' le_rfl hA).trans (le_of_eq ?_)
    exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)

end ComplementaryLemmas.EichlerShimura
