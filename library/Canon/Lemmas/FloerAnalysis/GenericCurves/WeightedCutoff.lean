import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Cut-off functions of the plane against functions with one derivative in the mean

Points of the plane have smooth cut-off functions `θ` such that the mean of `‖dθ‖² ‖a‖²` is small
against the mean of `‖a‖² + ‖da‖²`, for all functions `a`, bounded or not.  The functions `θ` depend
on the logarithm of the logarithm of the distance, and the estimate is Hardy's inequality.

## Main result

* `FloerAnalysis.GenericCurves.exists_cutoff_forall_integral_le`
-/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The factor of the field `(x, y) ↦ -(x, y) / (q log q)`, `q = x ^ 2 + y ^ 2 + s`, at
`t = x ^ 2 + y ^ 2`. -/
private def slope (s t : ℝ) : ℝ := -((t + s) * Real.log (t + s))⁻¹

/-- The derivative of `slope`. -/
private def slope' (s t : ℝ) : ℝ := (Real.log (t + s) + 1) / ((t + s) * Real.log (t + s)) ^ 2

private theorem hasDerivAt_slope {s t : ℝ} (h0 : 0 < t + s) (h1 : t + s < 1) :
    HasDerivAt (slope s) (slope' s t) t := by
  have h2 := Real.log_neg h0 h1
  have h3 := ((((hasDerivAt_id t).add_const s).mul
    (((hasDerivAt_id t).add_const s).log h0.ne')).inv (mul_ne_zero h0.ne' h2.ne)).neg
  refine h3.congr_deriv ?_
  simp only [Pi.mul_apply, id_eq, slope']
  field_simp

private theorem continuousAt_slope' {s t : ℝ} (h0 : 0 < t + s) (h1 : t + s < 1) :
    ContinuousAt (slope' s) t := by
  have h2 := Real.log_neg h0 h1
  have h3 : ContinuousAt (fun t => Real.log (t + s)) t :=
    (continuous_add_const s).continuousAt.log h0.ne'
  exact (h3.add continuousAt_const).div (((continuous_add_const s).continuousAt.mul h3).pow 2)
    (pow_ne_zero 2 (mul_ne_zero h0.ne' h2.ne))

/-- The divergence of the field is large against its square. -/
private theorem weight_le {s x y : ℝ} (hs : 0 < s) (h : x ^ 2 + y ^ 2 + s < 1) (u u₁ u₂ : F) :
    ‖u‖ ^ 2 * ((x ^ 2 + y ^ 2) * slope s (x ^ 2 + y ^ 2) ^ 2) ≤
      ‖u‖ ^ 2 * (slope s (x ^ 2 + y ^ 2) +
        x * (slope' s (x ^ 2 + y ^ 2) * (2 * x * 1 + 2 * y * 0))) +
          2 * ⟪u, u₁⟫ * (slope s (x ^ 2 + y ^ 2) * x) +
      (‖u‖ ^ 2 * (slope s (x ^ 2 + y ^ 2) +
        y * (slope' s (x ^ 2 + y ^ 2) * (2 * x * 0 + 2 * y * 1))) +
          2 * ⟪u, u₂⟫ * (slope s (x ^ 2 + y ^ 2) * y)) + (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) := by
  have h0 : 0 < x ^ 2 + y ^ 2 + s := by positivity
  have h1 := Real.log_neg h0 h
  have h2 : (x ^ 2 + y ^ 2) * slope s (x ^ 2 + y ^ 2) ^ 2 ≤
      slope s (x ^ 2 + y ^ 2) + (x ^ 2 + y ^ 2) * slope' s (x ^ 2 + y ^ 2) := by
    have h2 : slope s (x ^ 2 + y ^ 2) + (x ^ 2 + y ^ 2) * slope' s (x ^ 2 + y ^ 2) -
        (x ^ 2 + y ^ 2) * slope s (x ^ 2 + y ^ 2) ^ 2 = s * -Real.log (x ^ 2 + y ^ 2 + s) /
          ((x ^ 2 + y ^ 2 + s) * Real.log (x ^ 2 + y ^ 2 + s)) ^ 2 := by
      have := h0.ne'
      have := h1.ne
      rw [slope, slope']
      field_simp
      ring
    rw [← sub_nonneg, h2]
    exact div_nonneg (mul_nonneg hs.le (neg_nonneg.2 h1.le)) (sq_nonneg _)
  have h3 (v : F) (t : ℝ) : 0 ≤ ‖u‖ ^ 2 * t ^ 2 + 2 * ⟪u, v⟫ * t + ‖v‖ ^ 2 := by
    have h3 := sq_nonneg ‖t • u + v‖
    rw [norm_add_sq_real, norm_smul, inner_smul_left, mul_pow, Real.norm_eq_abs, sq_abs] at h3
    simp only [conj_trivial] at h3
    linarith
  nlinarith [h3 u₁ (slope s (x ^ 2 + y ^ 2) * x), h3 u₂ (slope s (x ^ 2 + y ^ 2) * y),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖u‖)]

/-- The directional derivatives of a function with compact support are square integrable. -/
private theorem integrable_norm_fderiv_sq {f : ℝ × ℝ → F} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (v : ℝ × ℝ) : Integrable fun p => ‖fderiv ℝ f p v‖ ^ 2 := by
  have h1 : Continuous fun p => ‖fderiv ℝ f p v‖ ^ 2 :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2
  have h2 : HasCompactSupport fun p => ‖fderiv ℝ f p v‖ := (hfc.fderiv_apply ℝ v).norm
  refine h1.integrable_of_hasCompactSupport (h2.mono fun p hp h => hp ?_)
  simp [h]

/-- Terms with mean zero can be added to an integral. -/
private theorem integral_le {a b c d : ℝ × ℝ → ℝ} (ha : ∀ p, 0 ≤ a p) (hb : Integrable b)
    (hb0 : ∫ p, b p = 0) (hc : Integrable c) (hc0 : ∫ p, c p = 0) (hd : Integrable d)
    (h : ∀ p, a p ≤ b p + c p + d p) : ∫ p, a p ≤ ∫ p, d p := by
  refine (integral_mono_of_nonneg (.of_forall ha) ((hb.add hc).add hd) (.of_forall h)).trans_eq ?_
  rw [integral_add' (hb.add hc) hd, integral_add' hb hc, hb0, hc0, zero_add, zero_add]

/-- **Hardy's inequality in the plane**, with a logarithm, and smooth at the origin. -/
private theorem integral_weight_le {s R : ℝ} (hs : 0 < s) (hR : R + s < 1) {f : ℝ × ℝ → F}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hfR : ∀ p ∈ tsupport f, p.1 ^ 2 + p.2 ^ 2 ≤ R) :
    Integrable (fun p => ‖f p‖ ^ 2 * ((p.1 ^ 2 + p.2 ^ 2) * slope s (p.1 ^ 2 + p.2 ^ 2) ^ 2)) ∧
      ∫ p : ℝ × ℝ, ‖f p‖ ^ 2 * ((p.1 ^ 2 + p.2 ^ 2) * slope s (p.1 ^ 2 + p.2 ^ 2) ^ 2) ≤
        ∫ p, (‖fderiv ℝ f p (1, 0)‖ ^ 2 + ‖fderiv ℝ f p (0, 1)‖ ^ 2) := by
  have hi {u v : ℝ × ℝ → ℝ} (hu : Continuous u) (hus : ∀ p ∉ tsupport f, u p = 0)
      (hv : ContinuousOn v (tsupport f)) : Integrable fun p => u p * v p :=
    (integrableOn_iff_integrable_of_support_subset (fun p hp => by_contra fun h => hp (by
      simp [hus p h]))).1 ((hu.continuousOn.mul hv).integrableOn_compact hfc)
  have h0 (p : ℝ × ℝ) : 0 < p.1 ^ 2 + p.2 ^ 2 + s := by positivity
  have h1 (p) (hp : p ∈ tsupport f) : p.1 ^ 2 + p.2 ^ 2 + s < 1 := by linarith [hfR p hp]
  have hN : Continuous fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 := by fun_prop
  have hm : ContinuousOn (fun p : ℝ × ℝ => slope s (p.1 ^ 2 + p.2 ^ 2)) (tsupport f) := fun p hp =>
    ((hasDerivAt_slope (h0 p) (h1 p hp)).continuousAt.comp
      (f := fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) hN.continuousAt).continuousWithinAt
  have hm' : ContinuousOn (fun p : ℝ × ℝ => slope' s (p.1 ^ 2 + p.2 ^ 2)) (tsupport f) :=
    fun p hp => ((continuousAt_slope' (h0 p) (h1 p hp)).comp
      (f := fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) hN.continuousAt).continuousWithinAt
  have hφ : ContDiff ℝ 1 fun p => ‖f p‖ ^ 2 := hf.norm_sq ℝ
  have hφ0 (p) (hp : p ∉ tsupport f) : ‖f p‖ ^ 2 = 0 := by
    simp [image_eq_zero_of_notMem_tsupport hp]
  have hdφ (p v) : fderiv ℝ (fun p => ‖f p‖ ^ 2) p v = 2 * ⟪f p, fderiv ℝ f p v⟫ := by
    have := ((hf.differentiable one_ne_zero p).hasFDerivAt.norm_sq).fderiv
    rw [this]
    simp
  have key (L : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ) (hv : L v = 1) :
      let G := fun p : ℝ × ℝ => ‖f p‖ ^ 2 * (slope s (p.1 ^ 2 + p.2 ^ 2) +
        L p * (slope' s (p.1 ^ 2 + p.2 ^ 2) * (2 * p.1 * v.1 + 2 * p.2 * v.2))) +
          2 * ⟪f p, fderiv ℝ f p v⟫ * (slope s (p.1 ^ 2 + p.2 ^ 2) * L p)
      Integrable G ∧ ∫ p, G p = 0 := by
    have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    have h2 (p) (hp : p ∈ tsupport f) :
        HasFDerivAt (fun p : ℝ × ℝ => slope s (p.1 ^ 2 + p.2 ^ 2) * L p)
          (slope s (p.1 ^ 2 + p.2 ^ 2) • L + L p • slope' s (p.1 ^ 2 + p.2 ^ 2) •
            ((2 * p.1) • .fst ℝ ℝ ℝ + (2 * p.2) • .snd ℝ ℝ ℝ)) p := by
      refine HasFDerivAt.mul (HasDerivAt.comp_hasFDerivAt (h₂ := slope s) p
        (hasDerivAt_slope (h0 p) (h1 p hp)) ?_) L.hasFDerivAt
      refine ((hasFDerivAt_fst.pow 2).add (hasFDerivAt_snd.pow 2)).congr_fderiv ?_
      simp
    have h3 : Integrable fun p => 2 * ⟪f p, fderiv ℝ f p v⟫ * (slope s (p.1 ^ 2 + p.2 ^ 2) * L p) :=
      hi (continuous_const.mul (hf.continuous.inner ((hf.continuous_fderiv one_ne_zero).clm_apply
        continuous_const))) (fun p hp => by simp [image_eq_zero_of_notMem_tsupport hp])
          (hm.mul L.continuous.continuousOn)
    have h4 : Integrable fun p : ℝ × ℝ => ‖f p‖ ^ 2 * (slope s (p.1 ^ 2 + p.2 ^ 2) +
        L p * (slope' s (p.1 ^ 2 + p.2 ^ 2) * (2 * p.1 * v.1 + 2 * p.2 * v.2))) :=
      hi hφ.continuous hφ0 (by fun_prop)
    refine ⟨h4.add h3, ?_⟩
    rw [integral_add h4 h3, ← eq_neg_iff_add_eq_zero]
    have h5 := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable (μ := volume)
      (B := ContinuousLinearMap.mul ℝ ℝ) (v := v) ?_ ?_
        (hi hφ.continuous hφ0 (hm.mul L.continuous.continuousOn))
          (fun p _ => (hφ.differentiable one_ne_zero p).hasFDerivAt)
            fun p hp => h2 p (closure_mono (fun p hp => Function.mem_support.2 fun h =>
              Function.mem_support.1 hp (by simp [h])) hp)
    · simpa [hdφ, hv, mul_add] using h5
    · simpa [hdφ] using h3
    · simpa [hv, mul_add] using h4
  obtain ⟨h2, h2'⟩ := key (.fst ℝ ℝ ℝ) (1, 0) rfl
  obtain ⟨h3, h3'⟩ := key (.snd ℝ ℝ ℝ) (0, 1) rfl
  refine ⟨hi hφ.continuous hφ0 (hN.continuousOn.mul (hm.pow 2)), integral_le
    (fun p => by positivity) h2 h2' h3 h3' ((integrable_norm_fderiv_sq hf hfc (1, 0)).add
      (integrable_norm_fderiv_sq hf hfc (0, 1))) fun p => ?_⟩
  by_cases hp : p ∈ tsupport f
  · exact weight_le hs (h1 p hp) _ _ _
  · simp only [image_eq_zero_of_notMem_tsupport hp, norm_zero, zero_pow two_ne_zero, zero_mul,
      inner_zero_left, mul_zero, zero_add]
    positivity

/-- The derivative of the smooth transition is bounded. -/
private theorem exists_abs_deriv_smoothTransition_le :
    ∃ M, 0 < M ∧ ∀ t, |deriv Real.smoothTransition t| ≤ M := by
  have h0 (t : ℝ) (h : t ∉ Icc (0 : ℝ) 1) : deriv Real.smoothTransition t = 0 := by
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    obtain h | h := h
    · exact IsLocalMin.deriv_eq_zero (.of_forall fun u => by
        simpa [Real.smoothTransition.zero_of_nonpos h.le] using Real.smoothTransition.nonneg u)
    · exact IsLocalMax.deriv_eq_zero (.of_forall fun u => by
        simpa [Real.smoothTransition.one_of_one_le h.le] using Real.smoothTransition.le_one u)
  obtain ⟨M, hM⟩ := ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv
    le_rfl).bounded_above_of_compact_support (.intro isCompact_Icc h0)
  exact ⟨max M 1, by positivity, fun t => (hM t).trans (le_max_left _ _)⟩

/-- The cut-off function of one point. -/
private theorem exists_steep {R δ : ℝ} (hR : 0 < R) (hR' : R < 1 / 2) (hδ : 0 < δ) :
    ∃ s, 0 < s ∧ s < 1 / 2 ∧ ∃ θ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ p, θ p ∈ Icc 0 1) ∧
      (∀ᶠ p in 𝓝 0, θ p = 0) ∧ (∀ p : ℝ × ℝ, R ≤ p.1 ^ 2 + p.2 ^ 2 → θ p = 1) ∧
      ∀ p : ℝ × ℝ, ‖fderiv ℝ θ p‖ ^ 2 ≤
        δ ^ 2 * ((p.1 ^ 2 + p.2 ^ 2) * slope s (p.1 ^ 2 + p.2 ^ 2) ^ 2) := by
  obtain ⟨M, hM, hM'⟩ := exists_abs_deriv_smoothTransition_le
  have hε : 0 < δ / (3 * M) := by positivity
  set ε := δ / (3 * M) with hε'
  have hlog := Real.log_neg hR (by linarith)
  obtain ⟨s, hs, hs', hs0⟩ : ∃ s : ℝ, 1 / ε + Real.log (-Real.log R) < Real.log (-Real.log s) ∧
      s < 1 / 2 ∧ 0 < s := by
    have h1 := Real.tendsto_log_atTop.comp
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    exact ((h1.eventually_gt_atTop _).and (((eventually_lt_nhds (by norm_num)).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  have h0 (p : ℝ × ℝ) : 0 < p.1 ^ 2 + p.2 ^ 2 + s := by positivity
  have hN : Continuous fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 := by fun_prop
  let g (p : ℝ × ℝ) : ℝ :=
    1 + ε * (Real.log (-Real.log R) - Real.log (-Real.log (p.1 ^ 2 + p.2 ^ 2 + s)))
  have hg (p : ℝ × ℝ) (hp : p.1 ^ 2 + p.2 ^ 2 < 1 / 2) (h : R ≤ p.1 ^ 2 + p.2 ^ 2) : 1 ≤ g p := by
    have h1 := Real.log_neg (h0 p) (by linarith)
    have h2 := Real.log_le_log (by linarith : 0 < -Real.log (p.1 ^ 2 + p.2 ^ 2 + s))
      (neg_le_neg (Real.log_le_log hR (by linarith : R ≤ p.1 ^ 2 + p.2 ^ 2 + s)))
    exact le_add_of_nonneg_right (mul_nonneg hε.le (by linarith))
  have hg' (p : ℝ × ℝ) (hp : p.1 ^ 2 + p.2 ^ 2 < 1 / 2) : ContDiffAt ℝ ∞ g p := by
    have h1 := Real.log_neg (h0 p) (by linarith)
    have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 + s) p := by fun_prop
    exact contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.sub
      ((h2.log (h0 p).ne').neg.log (neg_ne_zero.2 h1.ne))))
  let θ (p : ℝ × ℝ) : ℝ := if p.1 ^ 2 + p.2 ^ 2 < 1 / 2 then Real.smoothTransition (g p) else 1
  have h1 (p : ℝ × ℝ) (hp : p.1 ^ 2 + p.2 ^ 2 < 1 / 2) :
      θ =ᶠ[𝓝 p] fun p => Real.smoothTransition (g p) := by
    filter_upwards [hN.continuousAt.eventually_lt_const hp] with q hq
    exact if_pos hq
  have h2 (p : ℝ × ℝ) (hp : R ≤ p.1 ^ 2 + p.2 ^ 2) : θ p = 1 := by
    by_cases h : p.1 ^ 2 + p.2 ^ 2 < 1 / 2
    · exact (if_pos h).trans (Real.smoothTransition.one_of_one_le (hg p h hp))
    · exact if_neg h
  have h3 (p : ℝ × ℝ) (hp : ¬p.1 ^ 2 + p.2 ^ 2 < 1 / 2) : θ =ᶠ[𝓝 p] fun _ => 1 := by
    filter_upwards [hN.continuousAt.eventually_const_lt (hR'.trans_le (not_lt.1 hp))] with q hq
    exact h2 q hq.le
  refine ⟨s, hs0, hs', θ, contDiff_iff_contDiffAt.2 fun p => ?_, fun p => ?_, ?_, h2, fun p => ?_⟩
  · by_cases hp : p.1 ^ 2 + p.2 ^ 2 < 1 / 2
    · exact (Real.smoothTransition.contDiff.contDiffAt.comp p (hg' p hp)).congr_of_eventuallyEq
        (h1 p hp)
    · exact contDiffAt_const.congr_of_eventuallyEq (h3 p hp)
  · by_cases hp : p.1 ^ 2 + p.2 ^ 2 < 1 / 2
    · rw [(h1 p hp).self_of_nhds]
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · rw [(h3 p hp).self_of_nhds]
      exact ⟨zero_le_one, le_rfl⟩
  · have h4 : g 0 < 0 := by
      have h4 := mul_lt_mul_of_pos_left hs hε
      rw [mul_add, mul_one_div_cancel hε.ne'] at h4
      simp only [g, Prod.fst_zero, Prod.snd_zero, zero_pow two_ne_zero, zero_add]
      linarith
    filter_upwards [h1 0 (by simp), (hg' 0 (by simp)).continuousAt.eventually_lt_const h4] with p
      hp hp'
    rw [hp, Real.smoothTransition.zero_of_nonpos hp'.le]
  · by_cases hp : p.1 ^ 2 + p.2 ^ 2 < 1 / 2
    · have h4 := Real.log_neg (h0 p) (by linarith)
      have h5 : HasFDerivAt g ((ε * slope s (p.1 ^ 2 + p.2 ^ 2)) •
          ((2 * p.1) • .fst ℝ ℝ ℝ + (2 * p.2) • .snd ℝ ℝ ℝ)) p := by
        have h5 := ((((((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).add
          ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2)).add_const s).log (h0 p).ne').neg.log
            (neg_ne_zero.2 h4.ne)).const_sub (Real.log (-Real.log R))
        refine ((h5.const_mul ε).const_add 1).congr_fderiv ?_
        have := (h0 p).ne'
        have := h4.ne
        ext <;> simp [slope] <;> field_simp
      have h6 := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
        (g p)).hasDerivAt.comp_hasFDerivAt p h5
      have h7 : ‖(2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * p.2) • .snd ℝ ℝ ℝ‖ ≤
          2 * |p.1| + 2 * |p.2| := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
        exact add_le_add
          (mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_fst_le ..))
          (mul_le_of_le_one_right (by positivity) (ContinuousLinearMap.norm_snd_le ..))
      have h8 : ‖(2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * p.2) • .snd ℝ ℝ ℝ‖ ^ 2 ≤
          8 * (p.1 ^ 2 + p.2 ^ 2) := by
        refine (pow_le_pow_left₀ (norm_nonneg _) h7 2).trans ?_
        nlinarith [sq_nonneg (|p.1| - |p.2|), sq_abs p.1, sq_abs p.2]
      rw [(h1 p hp).fderiv_eq, show fderiv ℝ (fun p => Real.smoothTransition (g p)) p = _ from
        h6.fderiv, norm_smul, norm_smul, mul_pow, mul_pow, norm_mul, mul_pow]
      have h9 : ‖deriv Real.smoothTransition (g p)‖ ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hM' _) 2
      have h10 : δ ^ 2 = 9 * (M ^ 2 * ε ^ 2) := by
        rw [hε']
        field_simp
        norm_num
      rw [h10, Real.norm_eq_abs ε, Real.norm_eq_abs (slope _ _), sq_abs, sq_abs]
      calc _ ≤ M ^ 2 * (ε ^ 2 * slope s (p.1 ^ 2 + p.2 ^ 2) ^ 2 * (8 * (p.1 ^ 2 + p.2 ^ 2))) := by
            gcongr
        _ ≤ _ := by
            have h11 : 0 ≤ M ^ 2 * ε ^ 2 *
                ((p.1 ^ 2 + p.2 ^ 2) * slope s (p.1 ^ 2 + p.2 ^ 2) ^ 2) := by
              positivity
            linarith
    · rw [(h3 p hp).fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero, zero_pow two_ne_zero]
      positivity

variable (F) in
/-- Cut-off functions at the origin. -/
private theorem exists_zero {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∃ θ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ q, θ q ∈ Icc 0 1) ∧ (∀ᶠ q in 𝓝 0, θ q = 0) ∧
      (∀ q ∉ ball 0 r, θ q = 1) ∧ ∀ a : ℝ × ℝ → F, ContDiff ℝ 1 a →
        ∫ q, ‖fderiv ℝ θ q‖ ^ 2 * ‖a q‖ ^ 2 ≤
          η * ∫ q in ball 0 r, (‖a q‖ ^ 2 + ‖fderiv ℝ a q‖ ^ 2) := by
  obtain ⟨ρ, hρ, hρr, hρ'⟩ : ∃ ρ, 0 < ρ ∧ ρ < r ∧ ρ ≤ 1 / 4 :=
    ⟨min (r / 2) (1 / 4), by positivity, (min_le_left _ _).trans_lt (half_lt_self hr),
      min_le_right _ _⟩
  let χ : ContDiffBump (0 : ℝ × ℝ) := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  obtain ⟨K, hK⟩ := ((χ.contDiff (n := 1)).continuous_fderiv
    one_ne_zero).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  have hδ : 0 < √(η / (4 * (1 + K ^ 2))) := by positivity
  obtain ⟨s, hs, hs', θ, h1, h2, h3, h4, h5⟩ := exists_steep (R := (ρ / 2) ^ 2) (by positivity)
    (by nlinarith) hδ
  have hN (p : ℝ × ℝ) : ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, ← sq_abs p.1, ← sq_abs p.2]
    obtain h | h := le_total |p.1| |p.2|
    · rw [max_eq_right h]
      constructor <;> nlinarith [abs_nonneg p.1]
    · rw [max_eq_left h]
      constructor <;> nlinarith [abs_nonneg p.2]
  refine ⟨θ, h1, h2, h3, fun q hq => h4 q ((pow_le_pow_left₀ (by positivity) ?_ 2).trans (hN q).1),
    fun a ha => ?_⟩
  · rw [mem_ball_zero_iff, not_lt] at hq
    linarith
  let f (p : ℝ × ℝ) : F := χ p • a p
  have hf : ContDiff ℝ 1 f := χ.contDiff.smul ha
  have hfc : HasCompactSupport f := χ.hasCompactSupport.smul_right
  have hfs (p) (hp : p ∈ tsupport f) : ‖p‖ ≤ ρ :=
    mem_closedBall_zero_iff.1 (χ.tsupport_eq ▸ tsupport_smul_subset_left χ a hp)
  obtain ⟨h6, h7⟩ := integral_weight_le (R := 1 / 2) hs (by linarith) hf hfc fun p hp => by
    nlinarith [(hN p).2, norm_nonneg p, hfs p hp]
  have h8 (p v : ℝ × ℝ) (hv : ‖v‖ = 1) :
      ‖fderiv ℝ f p v‖ ^ 2 ≤ 2 * (1 + K ^ 2) * (‖a p‖ ^ 2 + ‖fderiv ℝ a p‖ ^ 2) := by
    have h8 : fderiv ℝ f p v = χ p • fderiv ℝ a p v + fderiv ℝ χ p v • a p := by
      rw [fderiv_fun_smul ((χ.contDiff (n := 1)).differentiable one_ne_zero p)
        (ha.differentiable one_ne_zero p)]
      rfl
    have h9 : ‖fderiv ℝ f p v‖ ≤ ‖fderiv ℝ a p‖ + K * ‖a p‖ := by
      rw [h8]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
        refine (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans ?_
        simpa [hv] using (fderiv ℝ a p).le_opNorm v
      · rw [norm_smul]
        refine mul_le_mul_of_nonneg_right (le_trans ?_ (hK p)) (norm_nonneg _)
        simpa [hv] using (fderiv ℝ χ p).le_opNorm v
    refine (pow_le_pow_left₀ (norm_nonneg _) h9 2).trans ?_
    nlinarith [sq_nonneg (‖fderiv ℝ a p‖ - K * ‖a p‖), sq_nonneg ‖a p‖, sq_nonneg ‖fderiv ℝ a p‖,
      mul_nonneg (sq_nonneg K) (sq_nonneg ‖fderiv ℝ a p‖)]
  have h9 (p) (hp : p ∉ ball (0 : ℝ × ℝ) r) : fderiv ℝ f p = 0 := by
    refine fderiv_of_notMem_tsupport ℝ fun h => ?_
    rw [mem_ball_zero_iff, not_lt] at hp
    linarith [hfs p h]
  have h10 {u : ℝ × ℝ → ℝ} (hu : Continuous u) : IntegrableOn u (ball 0 r) :=
    (hu.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      ball_subset_closedBall
  have h11 := hf.continuous_fderiv one_ne_zero
  have h12 := ha.continuous_fderiv one_ne_zero
  calc ∫ q, ‖fderiv ℝ θ q‖ ^ 2 * ‖a q‖ ^ 2
      ≤ ∫ q : ℝ × ℝ, η / (4 * (1 + K ^ 2)) *
        (‖f q‖ ^ 2 * ((q.1 ^ 2 + q.2 ^ 2) * slope s (q.1 ^ 2 + q.2 ^ 2) ^ 2)) := by
        refine integral_mono_of_nonneg (.of_forall fun q => by positivity) (h6.const_mul _)
          (.of_forall fun q => ?_)
        by_cases hq : q.1 ^ 2 + q.2 ^ 2 ≤ (ρ / 2) ^ 2
        · have h13 : f q = a q := by
            have h13 : χ q = 1 := χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2
              ((pow_le_pow_iff_left₀ (norm_nonneg q) (by positivity) two_ne_zero).1
                ((hN q).1.trans hq)))
            rw [show f q = χ q • a q from rfl, h13, one_smul]
          have h14 := mul_le_mul_of_nonneg_right (h5 q) (sq_nonneg ‖a q‖)
          rw [Real.sq_sqrt (by positivity)] at h14
          beta_reduce
          rw [h13]
          linarith
        · have h13 : θ =ᶠ[𝓝 q] fun _ => 1 := by
            filter_upwards [(by fun_prop : Continuous fun q : ℝ × ℝ =>
              q.1 ^ 2 + q.2 ^ 2).continuousAt.eventually_const_lt (not_le.1 hq)] with p hp
            exact h4 p hp.le
          beta_reduce
          rw [h13.fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero, zero_pow two_ne_zero,
            zero_mul]
          positivity
    _ ≤ η / (4 * (1 + K ^ 2)) *
        ∫ p in ball 0 r, (‖fderiv ℝ f p (1, 0)‖ ^ 2 + ‖fderiv ℝ f p (0, 1)‖ ^ 2) := by
        rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
          simp [h9 p hp]]
        exact mul_le_mul_of_nonneg_left h7 (by positivity)
    _ ≤ η / (4 * (1 + K ^ 2)) *
        ∫ p in ball 0 r, 4 * (1 + K ^ 2) * (‖a p‖ ^ 2 + ‖fderiv ℝ a p‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left (integral_mono (h10 (by fun_prop)) (h10 (by fun_prop))
          fun p => ?_) (by positivity)
        have h13 := h8 p (1, 0) (by simp)
        have h14 := h8 p (0, 1) (by simp)
        simp only
        linarith
    _ = _ := by
        rw [integral_const_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]

variable (F) in
/-- Cut-off functions at one point. -/
private theorem exists_one (z : ℝ × ℝ) {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∃ θ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ q, θ q ∈ Icc 0 1) ∧ (∀ᶠ q in 𝓝 z, θ q = 0) ∧
      (∀ q ∉ ball z r, θ q = 1) ∧ ∀ a : ℝ × ℝ → F, ContDiff ℝ 1 a →
        ∫ q, ‖fderiv ℝ θ q‖ ^ 2 * ‖a q‖ ^ 2 ≤
          η * ∫ q in ball z r, (‖a q‖ ^ 2 + ‖fderiv ℝ a q‖ ^ 2) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨θ, h1, h2, h3, h4, h5⟩ := exists_zero F hr hη
  have h0 (q) : q - z ∈ ball 0 r ↔ q ∈ ball z r := by simp [dist_eq_norm]
  refine ⟨fun q => θ (q - z), h1.comp (contDiff_id.sub contDiff_const), fun q => h2 _,
    ((continuous_id.sub continuous_const).tendsto' z 0 (sub_self z)).eventually h3,
    fun q hq => h4 _ (mt (h0 q).1 hq), fun a ha => ?_⟩
  have h6 := h5 (fun p => a (p + z)) (ha.comp (contDiff_id.add contDiff_const))
  have h7 (q) :
      indicator (ball 0 r) (fun q => ‖a (q + z)‖ ^ 2 + ‖fderiv ℝ a (q + z)‖ ^ 2) (q - z) =
        indicator (ball z r) (fun q => ‖a q‖ ^ 2 + ‖fderiv ℝ a q‖ ^ 2) q := by
    by_cases h : q ∈ ball z r
    · rw [indicator_of_mem ((h0 q).2 h), indicator_of_mem h, sub_add_cancel]
    · rw [indicator_of_notMem (mt (h0 q).1 h), indicator_of_notMem h]
  simp only [fderiv_comp_add_right] at h6
  rw [← integral_sub_right_eq_self _ z, ← integral_indicator measurableSet_ball,
    ← integral_sub_right_eq_self (indicator _ _) z] at h6
  simp only [h7, integral_indicator measurableSet_ball, sub_add_cancel] at h6
  simpa only [fderiv_comp_sub] using h6

/-- **Points have capacity zero, also against unbounded functions.**  Finitely many points of the
plane have a smooth cut-off function `θ`, zero near the points and one at distances at least `r`,
so that the mean of `‖dθ‖² ‖a‖²` is small against the mean of `‖a‖² + ‖da‖²` near the points, for
all functions `a`. -/
theorem exists_cutoff_forall_integral_le {Z : Set (ℝ × ℝ)} (hZ : Z.Finite) {r η : ℝ} (hr : 0 < r)
    (hη : 0 < η) :
    ∃ θ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ q, θ q ∈ Icc 0 1) ∧ (∀ z ∈ Z, ∀ᶠ q in 𝓝 z, θ q = 0) ∧
      (∀ q ∉ thickening r Z, θ q = 1) ∧ ∀ a : ℝ × ℝ → F, ContDiff ℝ 1 a →
        ∫ q, ‖fderiv ℝ θ q‖ ^ 2 * ‖a q‖ ^ 2 ≤
          η * ∫ q in thickening r Z, (‖a q‖ ^ 2 + ‖fderiv ℝ a q‖ ^ 2) := by
  have hI {Z : Set (ℝ × ℝ)} (hZ : Z.Finite) {a : ℝ × ℝ → F} (ha : ContDiff ℝ 1 a) :
      IntegrableOn (fun q => ‖a q‖ ^ 2 + ‖fderiv ℝ a q‖ ^ 2) (thickening r Z) := by
    have h1 := ha.continuous_fderiv one_ne_zero
    have h2 : Continuous fun q => ‖a q‖ ^ 2 + ‖fderiv ℝ a q‖ ^ 2 := by fun_prop
    exact (h2.continuousOn.integrableOn_compact (hZ.isCompact.cthickening (r := r))).mono_set
      (thickening_subset_cthickening r Z)
  have hJ {Z : Set (ℝ × ℝ)} (hZ : Z.Finite) {θ : ℝ × ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
      (h : ∀ q ∉ thickening r Z, θ q = 1) {a : ℝ × ℝ → F} (ha : ContDiff ℝ 1 a) :
      Integrable fun q => ‖fderiv ℝ θ q‖ ^ 2 * ‖a q‖ ^ 2 := by
    have h1 := hθ.continuous_fderiv (by simp)
    have h2 := ha.continuous
    refine (by fun_prop : Continuous fun q => ‖fderiv ℝ θ q‖ ^ 2 * ‖a q‖ ^ 2
      ).integrable_of_hasCompactSupport (.intro (hZ.isCompact.cthickening (r := r)) fun q hq => ?_)
    have h3 : θ =ᶠ[𝓝 q] fun _ => 1 := by
      filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds hq] with w hw
      exact h w fun h' => hw (thickening_subset_cthickening r Z h')
    rw [h3.fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, zero_mul]
  induction Z, hZ using Set.Finite.induction_on generalizing η with
  | empty => exact ⟨fun _ => 1, contDiff_const, fun _ => by simp, by simp, by simp, by simp⟩
  | @insert z Z _ hZ' ih =>
    have hsub : thickening r Z ⊆ thickening r (insert z Z) :=
      thickening_subset_of_subset r (subset_insert z Z)
    have hsub' : ball z r ⊆ thickening r (insert z Z) := ball_subset_thickening (mem_insert z Z) r
    obtain ⟨θ₁, h1, h2, h3, h4, h5⟩ := ih (η := η / 4) (by positivity)
    obtain ⟨θ₂, k1, k2, k3, k4, k5⟩ := exists_one F z hr (η := η / 4) (by positivity)
    refine ⟨fun q => θ₁ q * θ₂ q, h1.mul k1, fun q => ?_, ?_, fun q hq => ?_, fun a ha => ?_⟩
    · exact ⟨mul_nonneg (h2 q).1 (k2 q).1, mul_le_one₀ (h2 q).2 (k2 q).1 (k2 q).2⟩
    · rintro w (rfl | hw)
      · filter_upwards [k3] with q hq
        rw [hq, mul_zero]
      · filter_upwards [h3 w hw] with q hq
        rw [hq, zero_mul]
    · beta_reduce
      rw [h4 q fun h => hq (hsub h), k4 q fun h => hq (hsub' h), one_mul]
    have h6 (q) : ‖fderiv ℝ (fun q => θ₁ q * θ₂ q) q‖ ^ 2 * ‖a q‖ ^ 2 ≤
        2 * (‖fderiv ℝ θ₁ q‖ ^ 2 * ‖a q‖ ^ 2) + 2 * (‖fderiv ℝ θ₂ q‖ ^ 2 * ‖a q‖ ^ 2) := by
      have h6 : ‖fderiv ℝ (fun q => θ₁ q * θ₂ q) q‖ ≤ ‖fderiv ℝ θ₂ q‖ + ‖fderiv ℝ θ₁ q‖ := by
        rw [fderiv_fun_mul (h1.differentiable (by simp) q) (k1.differentiable (by simp) q)]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (h2 q).1, Real.norm_of_nonneg (k2 q).1]
        exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (h2 q).2)
          (mul_le_of_le_one_left (norm_nonneg _) (k2 q).2)
      rw [← mul_assoc, ← mul_assoc, ← add_mul]
      refine mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) h6 2).trans ?_)
        (sq_nonneg _)
      nlinarith [sq_nonneg (‖fderiv ℝ θ₂ q‖ - ‖fderiv ℝ θ₁ q‖)]
    have h7 := hI (hZ'.insert z) ha
    have h8 := setIntegral_mono_set h7 (.of_forall fun q => by positivity) hsub.eventuallyLE
    have h9 := setIntegral_mono_set h7 (.of_forall fun q => by positivity) hsub'.eventuallyLE
    have h10 := hJ hZ' h1 h4 ha
    have h11 := hJ (finite_singleton z) k1 (by simpa using k4) ha
    refine (integral_mono_of_nonneg (.of_forall fun q => by positivity)
      ((h10.const_mul 2).add (h11.const_mul 2)) (.of_forall h6)).trans ?_
    rw [integral_add' (h10.const_mul 2) (h11.const_mul 2), integral_const_mul, integral_const_mul]
    nlinarith [h5 a ha, k5 a ha, mul_le_mul_of_nonneg_left h8 hη.le,
      mul_le_mul_of_nonneg_left h9 hη.le]

end FloerAnalysis.GenericCurves
