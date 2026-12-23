/-
The differential of a map on a half plane with differential in `L⁴`.
-/
import Canon.Lemmas.Analysis.HolomorphicDisc.Slide

/-!
# The differential of a map on a half plane

The differential in `L⁴` of a map on the half plane gives its derivatives along lines, and a
continuous function that is equal to it almost everywhere is a derivative, up to the edge.

## Main results

* `HolomorphicDisc.IsEdgeMap.ae_eq_of_hasLineDerivAt`: derivatives along lines.
* `HolomorphicDisc.IsEdgeMap.hasDerivWithinAt`: the derivative up to the edge.
-/

open Complex ContinuousLinearMap Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal

noncomputable section

namespace HolomorphicDisc

private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Products with a function of a sequence that tends to zero. -/
theorem tendsto_eLpNorm_smul {w : ℂ → ℝ} (hw : MemLp w (ENNReal.conjExponent 4) volume)
    {e : ℕ → ℂ → W} (he : ∀ n, AEStronglyMeasurable (e n))
    (h : Tendsto (fun n => eLpNorm (e n) 4 volume) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (w • e n) 1 volume) atTop (𝓝 0) := by
  have h1 := ENNReal.Tendsto.const_mul h (Or.inr hw.eLpNorm_ne_top)
  rw [mul_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => zero_le)
    fun n => eLpNorm_smul_le_mul_eLpNorm (he n) hw.1

variable {σ : W →L[ℝ] W} {K : Set ℂ} (hK : IsOpen K) {ζ : ℂ → W} (hζ : Continuous ζ)
  {ξ : Lp (ℂ →L[ℝ] W) 4 (volume : Measure ℂ)} (h : IsEdgeMap σ K ζ ξ)
include hK hζ h

/-- **Derivatives along lines** are given by the differential. -/
theorem IsEdgeMap.ae_eq_of_hasLineDerivAt [FiniteDimensional ℝ W] {U : Set ℂ} (hU : IsOpen U)
    (hUK : U ⊆ {t ∈ K | 0 ≤ t.re}) {g : ℂ → W} (hg : ContinuousOn g U) {v : ℂ}
    (hd : ∀ t ∈ U, HasLineDerivAt ℝ ζ (g t) t v) : ∀ᵐ t, t ∈ U → ξ t v = g t := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  obtain ⟨u, hu, hv, hξ⟩ := h
  set A : Set ℂ := {t ∈ K | 0 ≤ t.re}
  have hξv : MemLp (fun t => ξ t v) 4 volume := (apply ℝ W v).comp_memLp' (Lp.memLp ξ)
  have hl : LocallyIntegrableOn (fun t => ξ t v - g t) U :=
    ((hξv.locallyIntegrable (by norm_num)).locallyIntegrableOn U).sub
      (hg.locallyIntegrableOn hU.measurableSet)
  refine (hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl fun w hw hc hs => ?_).mono
    fun t ht h => sub_eq_zero.1 (ht h)
  have hwd : Continuous fun t => fderiv ℝ w t v :=
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcu (n : ℕ) : Continuous (u n) := (hu n).1.continuous
  have hud (n : ℕ) : Continuous fun t => fderiv ℝ (u n) t v :=
    ((hu n).1.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 (n : ℕ) : Integrable fun t => w t • (fderiv ℝ (u n) t v - g t) :=
    ((hw.continuous.continuousOn.smul ((hud n).continuousOn.sub hg)).continuous_of_tsupport_subset
      hU ((tsupport_smul_subset_left w _).trans hs)).integrable_of_hasCompactSupport hc.smul_right
  have h2 (n : ℕ) :
      ∫ t, w t • (fderiv ℝ (u n) t v - g t) = -∫ t, fderiv ℝ w t v • (u n t - ζ t) := by
    refine integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := (lsmul ℝ ℝ : ℝ →L[ℝ] W →L[ℝ] W)) (v := v) ?_ (h1 n) ?_ (fun t _ =>
        (hw.differentiable (by simp) t).hasFDerivAt.hasLineDerivAt v) fun t ht =>
        (((hu n).1.differentiable (by simp) t).hasFDerivAt.hasLineDerivAt v).sub (hd t (hs ht))
    · exact (hwd.smul ((hcu n).sub hζ)).integrable_of_hasCompactSupport
        (hc.fderiv_apply (𝕜 := ℝ) v).smul_right
    · exact (hw.continuous.smul ((hcu n).sub hζ)).integrable_of_hasCompactSupport hc.smul_right
  have hA {t : ℂ} (ht : fderiv ℝ w t v ≠ 0) : t ∈ A :=
    hUK (hs (tsupport_fderiv_apply_subset ℝ v (subset_tsupport _ ht)))
  have h3 : Tendsto (fun n => -∫ t, fderiv ℝ w t v • (u n t - ζ t)) atTop (𝓝 0) := by
    have h4 : Tendsto (fun n => ∫ t, fderiv ℝ w t v • (u n t - ζ t)) atTop
        (𝓝 (∫ _ : ℂ, (0 : W))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖fderiv ℝ w t v‖)
        (Eventually.of_forall fun n => (hwd.smul ((hcu n).sub hζ)).aestronglyMeasurable) ?_
        (hwd.norm.integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v).norm)
        (ae_of_all _ fun t => ?_)
      · filter_upwards [Metric.tendstoUniformlyOn_iff.1 hv 1 one_pos] with n hn
        refine ae_of_all _ fun t => ?_
        rw [norm_smul]
        by_cases ht : fderiv ℝ w t v = 0
        · rw [ht, norm_zero, zero_mul]
        · have h5 := hn t (hA ht)
          rw [dist_comm, dist_eq_norm] at h5
          exact mul_le_of_le_one_right (norm_nonneg _) h5.le
      · by_cases ht : fderiv ℝ w t v = 0
        · simp [ht]
        · simpa using ((hv.tendsto_at (hA ht)).sub_const (ζ t)).const_smul (fderiv ℝ w t v)
    simpa using h4.neg
  refine tendsto_nhds_unique ?_ (h3.congr fun n => (h2 n).symm)
  have hAm : MeasurableSet A :=
    hK.measurableSet.inter (measurableSet_le measurable_const measurable_re)
  let e (n : ℕ) : ℂ → ℂ →L[ℝ] W := A.indicator (fderiv ℝ (u n) - ξ)
  have he (n : ℕ) : AEStronglyMeasurable (e n) := (((hu n).1.continuous_fderiv
    (by simp)).aestronglyMeasurable.sub (Lp.aestronglyMeasurable ξ)).indicator hAm
  have hev : Tendsto (fun n => eLpNorm (fun t => e n t v) 4 volume) atTop (𝓝 0) := by
    have h4 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖v‖) hξ (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun n => zero_le)
      fun n => eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun t => ?_) 4
    rw [mul_comm]
    exact (e n t).le_opNorm v
  refine tendsto_integral_of_L1' _ ?_ (Eventually.of_forall h1) ?_
  · simp only [smul_sub]
    exact (hw.continuous.aestronglyMeasurable.smul hξv.1).sub ((hw.continuous.continuousOn.smul
      hg).continuous_of_tsupport_subset hU
        ((tsupport_smul_subset_left w _).trans hs)).aestronglyMeasurable
  · refine (tendsto_eLpNorm_smul (hw.continuous.memLp_of_hasCompactSupport hc)
      (fun n => (apply ℝ W v).continuous.comp_aestronglyMeasurable (he n)) hev).congr fun n => ?_
    congr 1
    funext t
    by_cases ht : w t = 0
    · simp [ht]
    · have h5 : t ∈ A := hUK (hs (subset_tsupport w ht))
      simp [e, h5, smul_sub]

omit hK hζ h [NormedSpace ℝ W] in
/-- Integrals over a rectangle. -/
theorem lintegral_rectangle {a b c d : ℝ} {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y in Ioo c d, ∫⁻ s in Ioo a b, F (s + y * I) = ∫⁻ t in Ioo a b ×ℂ Ioo c d, F t := by
  have h1 : Measurable fun p : ℝ × ℝ => F (p.1 + p.2 * I) := hF.comp (by fun_prop)
  rw [← setLIntegral_prod_symm (fun p : ℝ × ℝ => F (p.1 + p.2 * I)) h1.aemeasurable,
    ← Measure.volume_eq_prod, ← volume_preserving_equiv_real_prod.setLIntegral_comp_preimage
      (measurableSet_Ioo.prod measurableSet_Ioo) h1]
  simp only [measurableEquivRealProd_apply, re_add_im]
  rfl

/-- **The derivative up to the edge.** -/
theorem IsEdgeMap.hasDerivWithinAt [CompleteSpace W] {a b c d : ℝ} (hab : a ≤ b)
    (hQ : Icc a b ×ℂ Ioo c d ⊆ {t ∈ K | 0 ≤ t.re}) {g : ℂ → W} (hg : Continuous g)
    (hξ : ∀ᵐ t, t ∈ Ioo a b ×ℂ Ioo c d → ξ t 1 = g t) {s y : ℝ} (hs : s ∈ Icc a b)
    (hy : y ∈ Ioo c d) :
    HasDerivWithinAt (fun s : ℝ => ζ (s + y * I)) (g (s + y * I)) (Icc a b) s := by
  obtain ⟨u, hu, hv, hd⟩ := h
  set A : Set ℂ := {t ∈ K | 0 ≤ t.re}
  have hAm : MeasurableSet A :=
    hK.measurableSet.inter (measurableSet_le measurable_const measurable_re)
  have hsA {s y : ℝ} (hs : s ∈ Icc a b) (hy : y ∈ Ioo c d) : (s + y * I : ℂ) ∈ A :=
    hQ (by simpa [mem_reProdIm] using ⟨hs, hy⟩)
  have hl (y : ℝ) : Continuous fun s : ℝ => (s + y * I : ℂ) := by fun_prop
  have hgy (y : ℝ) : Continuous fun s : ℝ => g (s + y * I) := hg.comp (hl y)
  suffices H : ∀ s ∈ Icc a b, ζ (s + y * I) = ζ (a + y * I) + ∫ r in a..s, g (r + y * I) by
    refine HasDerivWithinAt.congr ?_ H (H s hs)
    exact ((intervalIntegral.integral_hasDerivAt_right ((hgy y).intervalIntegrable _ _)
      (hgy y).stronglyMeasurable.stronglyMeasurableAtFilter
        (hgy y).continuousAt).const_add _).hasDerivWithinAt
  clear hs s
  intro s hs
  let P (y : ℝ) : W := ζ (s + y * I) - ζ (a + y * I) - ∫ r in a..s, g (r + y * I)
  let p (n : ℕ) (y : ℝ) : W := u n (s + y * I) - u n (a + y * I) - ∫ r in a..s, g (r + y * I)
  have hp (n : ℕ) (y : ℝ) :
      p n y = ∫ r in a..s, (fderiv ℝ (u n) (r + y * I) 1 - g (r + y * I)) := by
    have h1 : Continuous fun r : ℝ => fderiv ℝ (u n) (r + y * I) 1 :=
      (((hu n).1.continuous_fderiv (by simp)).comp (hl y)).clm_apply continuous_const
    rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) ((hgy y).intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r : ℝ => u n (r + y * I))
        (fun r _ => ?_) (h1.intervalIntegrable _ _)]
    exact ((hu n).1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).ofReal_comp.add_const _)
  have hc {f : ℂ → W} (hf : Continuous f) : Continuous fun y : ℝ => f (s + y * I) - f (a + y * I) -
      ∫ r in a..s, g (r + y * I) := by
    refine ((hf.comp (by fun_prop)).sub (hf.comp (by fun_prop))).sub
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _)
    exact hg.comp (by fun_prop)
  have h1 : ∫⁻ y in Ioo c d, ‖P y‖ₑ = 0 := by
    have h2 : Tendsto (fun n => ∫⁻ y in Ioo c d, ‖p n y‖ₑ) atTop (𝓝 0) := by
      set Q : Set ℂ := Ioo a s ×ℂ Ioo c d
      have hQm : MeasurableSet Q :=
        (measurableSet_Ioo.preimage measurable_re).inter (measurableSet_Ioo.preimage measurable_im)
      let e (n : ℕ) : ℂ → ℂ →L[ℝ] W := A.indicator (fderiv ℝ (u n) - ξ)
      have he (n : ℕ) : AEStronglyMeasurable (e n) := (((hu n).1.continuous_fderiv
        (by simp)).aestronglyMeasurable.sub (Lp.aestronglyMeasurable ξ)).indicator hAm
      have hw : MemLp (Q.indicator fun _ => (1 : ℝ)) (ENNReal.conjExponent 4) volume :=
        memLp_indicator_const _ hQm _ (Or.inr ((isBounded_Ioo a s).reProdIm
          (isBounded_Ioo c d)).measure_lt_top.ne)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_eLpNorm_smul hw he hd) (fun n => zero_le) fun n => ?_
      rw [eLpNorm_one_eq_lintegral_enorm]
      have h3 : Measurable fun t => ‖fderiv ℝ (u n) t 1 - g t‖ₑ :=
        ((((hu n).1.continuous_fderiv (by simp)).clm_apply
          continuous_const).sub hg).enorm.measurable
      calc ∫⁻ y in Ioo c d, ‖p n y‖ₑ
          ≤ ∫⁻ y in Ioo c d, ∫⁻ r in Ioo a s, ‖fderiv ℝ (u n) (r + y * I) 1 - g (r + y * I)‖ₑ := by
            refine lintegral_mono fun y => ?_
            rw [hp, intervalIntegral.integral_of_le hs.1, restrict_Ioo_eq_restrict_Ioc]
            exact enorm_integral_le_lintegral_enorm _
        _ = ∫⁻ t in Q, ‖fderiv ℝ (u n) t 1 - g t‖ₑ := lintegral_rectangle h3
        _ ≤ _ := by
            rw [← lintegral_indicator hQm]
            refine lintegral_mono_ae ?_
            filter_upwards [hξ] with t ht
            by_cases htQ : t ∈ Q
            · have h4 : t ∈ Ioo a b ×ℂ Ioo c d := ⟨⟨htQ.1.1, htQ.1.2.trans_le hs.2⟩, htQ.2⟩
              have h5 : t ∈ A := hQ ⟨Ioo_subset_Icc_self h4.1, h4.2⟩
              rw [indicator_of_mem htQ, ← ht h4, Pi.smul_apply', indicator_of_mem htQ, one_smul,
                show e n t = fderiv ℝ (u n) t - ξ t from indicator_of_mem h5 _, ← sub_apply,
                enorm_le_iff_norm_le]
              simpa using (fderiv ℝ (u n) t - ξ t).le_opNorm 1
            · rw [indicator_of_notMem htQ]
              exact zero_le
    have h3 : ∀ y ∈ Ioo c d, ‖P y‖ₑ = liminf (fun n => ‖p n y‖ₑ) atTop := fun y hy =>
      (((hv.tendsto_at (hsA hs hy)).sub (hv.tendsto_at (hsA (left_mem_Icc.2 hab)
        hy))).sub_const _).enorm.liminf_eq.symm
    rw [setLIntegral_congr_fun measurableSet_Ioo h3]
    exact le_antisymm ((lintegral_liminf_le fun n =>
      (hc (hu n).1.continuous).enorm.measurable).trans h2.liminf_eq.le) zero_le
  have h2 := (Measure.eqOn_open_of_ae_eq (g := 0) ((lintegral_eq_zero_iff
    (hc hζ).enorm.measurable).1 h1 |>.mono fun y hy => enorm_eq_zero.1 hy) isOpen_Ioo
      (hc hζ).continuousOn continuousOn_const) hy
  rw [← sub_eq_iff_eq_add', ← sub_eq_zero]
  exact h2

end HolomorphicDisc
