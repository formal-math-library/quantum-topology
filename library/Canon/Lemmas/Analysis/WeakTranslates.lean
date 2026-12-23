/-
Translates of functions that converge weakly.
-/
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Translates of weakly convergent functions

If the integrals of a sequence of functions of a real variable converge against all test functions,
they converge against translates of a test function too, uniformly for bounded translations. This is
the Banach–Steinhaus theorem.

## Main results

* `exists_forall_abs_integral_sub_le`: the integrals against translates are equicontinuous.
* `tendsto_integral_mul_comp_add`: the integrals against convergent translates converge.
* `tendsto_integral_mul_of_forall`: pointwise convergence of bounded functions is enough.
-/

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Convolution ENNReal Interval

/-- If the integrals of the functions `c n` against each test function are bounded, their integrals
against the translates of a test function are equicontinuous. -/
theorem exists_forall_abs_integral_sub_le {c : ℕ → ℝ → ℝ} (hc : ∀ n, LocallyIntegrable (c n))
    (hb : ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ → ∃ C, ∀ n, |∫ t, c n t * ρ t| ≤ C)
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hs : HasCompactSupport ρ) (R : ℝ) :
    ∃ C, ∀ n, ∀ σ ∈ Icc (-R) R, ∀ τ ∈ Icc (-R) R,
      |(∫ t, c n t * ρ (τ - t)) - ∫ t, c n t * ρ (σ - t)| ≤ C * |τ - σ| := by
  set μ := (volume : Measure ℝ).restrict (Icc (-R) R) with hμ
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hρ' : ContDiff ℝ ∞ (deriv ρ) := (contDiff_infty_iff_deriv.1 hρ).2
  have hs' : HasCompactSupport (deriv ρ) := hs.deriv
  have hg (n : ℕ) : Continuous (c n ⋆[L] deriv ρ) :=
    hs'.continuous_convolution_right L (hc n) hρ'.continuous
  have hgb (n : ℕ) : MemLp (c n ⋆[L] deriv ρ) ∞ μ := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg n).continuousOn
    exact memLp_top_of_bound (hg n).aestronglyMeasurable C
      ((ae_restrict_iff' measurableSet_Icc).2 (.of_forall hC))
  let T (n : ℕ) : Lp ℝ 1 μ →L[ℝ] ℝ := (L.lpPairing μ 1 ∞).flip (hgb n).toLp
  have hT (n : ℕ) (φ : Lp ℝ 1 μ) : T n φ = ∫ s, φ s * (c n ⋆[L] deriv ρ) s ∂μ := by
    refine (L.lpPairing_eq_integral φ (hgb n).toLp).trans (integral_congr_ae ?_)
    filter_upwards [(hgb n).coeFn_toLp] with s h
    rw [h]
    rfl
  obtain ⟨r, hr⟩ := hs'.isCompact.isBounded.subset_closedBall 0
  have hz {s t : ℝ} (h : s ∈ Icc (-R) R) (ht : t ∉ closedBall (0 : ℝ) (R + r)) :
      deriv ρ (s - t) = 0 := image_eq_zero_of_notMem_tsupport fun hst => ht <| by
    have := hr hst
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at this ⊢
    have h1 := abs_le.2 h
    have h2 := abs_sub_abs_le_abs_sub t s
    rw [abs_sub_comm] at h2
    linarith
  obtain ⟨C, hC⟩ := banach_steinhaus (g := T) fun φ => by
    have hφ : Integrable φ μ := L1.integrable_coeFn φ
    have hsn : HasCompactSupport fun x => deriv ρ (-x) := hs'.comp_homeomorph (.neg ℝ)
    have hψ := hsn.contDiff_convolution_right L hφ.locallyIntegrable (hρ'.comp contDiff_neg)
    have hψs : HasCompactSupport (φ ⋆[L, μ] fun x => deriv ρ (-x)) := by
      refine .intro (isCompact_closedBall (0 : ℝ) (R + r)) fun t ht => ?_
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s h
      change φ s * deriv ρ (-(t - s)) = 0
      rw [neg_sub, hz h ht, mul_zero]
    obtain ⟨C, hC⟩ := hb _ hψ hψs
    refine ⟨C, fun n => ?_⟩
    rw [hT]
    rw [Real.norm_eq_abs]
    convert hC n using 2
    have h1 : Integrable (Function.uncurry fun s t => φ s * (c n t * deriv ρ (s - t)))
        (μ.prod volume) := by
      have h2 : Integrable ((closedBall (0 : ℝ) (R + r)).indicator (c n)) :=
        ((hc n).integrableOn_isCompact (isCompact_closedBall _ _)).integrable_indicator
          measurableSet_closedBall
      obtain ⟨M, hM⟩ := hρ'.continuous.bounded_above_of_compact_support hs'
      refine ((hφ.mul_prod h2).mul_const M).mono ?_ ?_
      · exact hφ.aestronglyMeasurable.comp_fst.mul ((hc n).aestronglyMeasurable.comp_snd.mul
          (hρ'.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable)
      · filter_upwards [Measure.quasiMeasurePreserving_fst.ae
          (ae_restrict_mem measurableSet_Icc)] with p hp
        by_cases ht : p.2 ∈ closedBall (0 : ℝ) (R + r)
        · simp only [Function.uncurry, norm_mul, indicator_of_mem ht, mul_assoc]
          gcongr
          exact (hM _).trans (le_abs_self M)
        · rw [Function.uncurry, hz hp ht, mul_zero, mul_zero, norm_zero]
          exact norm_nonneg _
    calc ∫ s, φ s * (c n ⋆[L] deriv ρ) s ∂μ = ∫ s, (∫ t, φ s * (c n t * deriv ρ (s - t))) ∂μ :=
          integral_congr_ae (.of_forall fun s => (integral_const_mul _ _).symm)
      _ = ∫ t, (∫ s, φ s * (c n t * deriv ρ (s - t)) ∂μ) := integral_integral_swap h1
      _ = _ := by
        refine integral_congr_ae (.of_forall fun t => ?_)
        change _ = c n t * ∫ s, φ s * deriv ρ (-(t - s)) ∂μ
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun s => ?_)
        simp only [neg_sub]
        ring
  refine ⟨C, fun n σ hσ τ hτ => ?_⟩
  have h1 (s : ℝ) : HasDerivAt (c n ⋆[L] ρ) ((c n ⋆[L] deriv ρ) s) s :=
    hs.hasDerivAt_convolution_right L (hc n) (hρ.of_le (mod_cast le_top)) s
  have h2 : (∫ t, c n t * ρ (τ - t)) - ∫ t, c n t * ρ (σ - t) =
      ∫ s in σ..τ, (c n ⋆[L] deriv ρ) s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h1 s)
      ((hg n).intervalIntegrable _ _)).symm
  rw [h2]
  have h3 : Ι σ τ ⊆ Icc (-R) R := uIoc_subset_uIcc.trans (uIcc_subset_Icc hσ hτ)
  have h4 : μ (Ι σ τ) = volume (Ι σ τ) := Measure.restrict_eq_self _ h3
  have h5 := (T n).le_of_opNorm_le (hC n)
    (indicatorConstLp 1 measurableSet_uIoc (h4.trans_ne (by simp)) (1 : ℝ))
  have h6 : μ.real (Ι σ τ) = |τ - σ| := by
    rw [measureReal_def, h4, Real.volume_uIoc, ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, h6, norm_one, one_mul,
    ENNReal.toReal_one, div_one, Real.rpow_one, hT] at h5
  rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc]
  refine le_of_eq_of_le (congrArg _ ?_) h5
  have h7 : volume.restrict (Ι σ τ) = μ.restrict (Ι σ τ) := by
    rw [Measure.restrict_restrict measurableSet_uIoc, inter_eq_left.2 h3]
  rw [h7, ← integral_indicator measurableSet_uIoc]
  refine integral_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := measurableSet_uIoc)
    (hμs := h4.trans_ne (by simp)) (c := (1 : ℝ))] with s h
  rw [h]
  by_cases hs : s ∈ Ι σ τ <;> simp [hs]

/-- **Weak convergence and translates**: if the integrals of the functions `c n` against all test
functions tend to those of `w`, and the numbers `τ n` tend to `σ`, the integrals of `c n` moved by
`τ n` tend to those of `w` moved by `σ`. -/
theorem tendsto_integral_mul_comp_add {c : ℕ → ℝ → ℝ} {w : ℝ → ℝ}
    (hc : ∀ᶠ n in atTop, LocallyIntegrable (c n))
    (h : ∀ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ → HasCompactSupport ρ →
      Tendsto (fun n => ∫ t, ρ t * c n t) atTop (𝓝 (∫ t, ρ t * w t)))
    {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hs : HasCompactSupport ρ) {τ : ℕ → ℝ} {σ : ℝ}
    (hτ : Tendsto τ atTop (𝓝 σ)) :
    Tendsto (fun n => ∫ t, ρ t * c n (t + τ n)) atTop (𝓝 (∫ t, ρ t * w (t + σ))) := by
  have h1 (f : ℝ → ℝ) (a : ℝ) : ∫ t, ρ t * f (t + a) = ∫ t, f t * ρ (-(a - t)) := by
    rw [← integral_add_right_eq_self (fun t => f t * ρ (-(a - t))) a]
    exact integral_congr_ae (.of_forall fun t => by simp [mul_comm])
  obtain ⟨R, hR⟩ := (isBounded_range_of_tendsto τ hτ).subset_closedBall 0
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hR
  obtain ⟨N, hN⟩ := eventually_atTop.1 hc
  obtain ⟨C, hC⟩ := exists_forall_abs_integral_sub_le (fun n => hN (n + N) (Nat.le_add_left N n))
    (fun ρ hρ hs => by
      obtain ⟨C, hC⟩ := (isBounded_range_of_tendsto _ (h ρ hρ hs)).exists_norm_le
      exact ⟨C, fun n => by simpa [mul_comm] using hC _ (mem_range_self (n + N))⟩)
    (hρ.comp contDiff_neg) (hs.comp_homeomorph (.neg ℝ)) R
  have h2 : Tendsto (fun n => ∫ t, c n t * ρ (-(σ - t))) atTop (𝓝 (∫ t, w t * ρ (-(σ - t)))) := by
    have := h _ (hρ.comp (contDiff_id.sub (contDiff_const (c := σ))))
      (hs.comp_homeomorph (.subRight σ))
    simpa [mul_comm] using this
  have h3 : Tendsto (fun n => (∫ t, c n t * ρ (-(τ n - t))) - ∫ t, c n t * ρ (-(σ - t))) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n => C * |τ n - σ|) ?_ ?_
    · filter_upwards [eventually_ge_atTop N] with n hn
      simpa [Nat.sub_add_cancel hn] using hC (n - N) σ (isClosed_Icc.mem_of_tendsto hτ
        (.of_forall fun n => hR (mem_range_self n))) (τ n) (hR (mem_range_self n))
    · simpa using ((hτ.sub_const σ).abs.const_mul C)
  simp_rw [h1]
  simpa using h3.add h2

/-- The integrals of bounded functions against a test function converge if the functions converge at
each point. -/
theorem tendsto_integral_mul_of_forall {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hs : HasCompactSupport ρ) {m : ι → ℝ → ℝ} {w : ℝ → ℝ} {K : ℝ}
    (hm : ∀ i, Continuous (m i)) (hK : ∀ i t, |m i t| ≤ K)
    (h : ∀ t, Tendsto (fun i => m i t) l (𝓝 (w t))) :
    Tendsto (fun i => ∫ t, ρ t * m i t) l (𝓝 (∫ t, ρ t * w t)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun t => |ρ t| * K)
    (.of_forall fun i => (hρ.mul (hm i)).aestronglyMeasurable) (.of_forall fun i => .of_forall
      fun t => ?_) ((hρ.integrable_of_hasCompactSupport hs).abs.mul_const K)
    (.of_forall fun t => (h t).const_mul _)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hK i t) (abs_nonneg _)
