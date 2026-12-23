import Canon.Lemmas.KnotResurgence.LogLaplace
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.NumberTheory.ZetaValues

/-!
# The Borel sums of Stirling's series

Stirling's series `∑ B_(n+1) / (n (n+1)) τⁿ`, the expansion of `log Γ(1/τ)` without its elementary
terms, has the Borel transform `∑ (1 / 2πik) log (1 - ζ / 2πik)`, the sum over the integers `k ≠ 0`.
So it is singular at all these points `2πik`, and its Borel sums are sums of Laplace integrals of
logarithms.
-/

noncomputable section

open Complex Filter MeasureTheory Set PowerSeries PowerSeries.LogLaplace

open scoped Nat Real Topology

namespace ComplementaryLemmas.StirlingSeries

/-- Stirling's series `∑ B_(n+1) / (n (n+1)) τⁿ`. -/
def series : PowerSeries ℂ := PowerSeries.mk fun n => (bernoulli (n + 1) : ℂ) / (n * (n + 1))

/-- The number `i / 2πk = -1 / 2πik`, and `0` for `k = 0`. -/
def slope (k : ℤ) : ℂ := I / (2 * π * k)

/-- The Borel transform of Stirling's series. -/
def transform (ζ : ℂ) : ℂ := -∑' k, slope k * log (1 + slope k * ζ)

theorem norm_slope (k : ℤ) : ‖slope k‖ = 1 / (2 * π * |(k : ℝ)|) := by
  simp [slope, abs_of_pos Real.pi_pos]

theorem norm_slope_le (k : ℤ) : ‖slope k‖ ≤ 1 / 6 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [slope]
  · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    rw [norm_slope]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith [Real.pi_gt_three])

theorem summable_norm_slope_sq : Summable fun k => ‖slope k‖ ^ 2 := by
  refine ((Real.summable_one_div_int_pow (p := 2)).2 one_lt_two |>.mul_left (1 / (2 * π) ^ 2)).congr
    fun k => ?_
  rw [norm_slope, div_pow, one_pow, mul_pow _ |(k : ℝ)|, sq_abs, one_div_mul_one_div]

/-- The sums of the powers of the slopes are Bernoulli numbers. -/
theorem hasSum_slope_pow {n : ℕ} (hn : n ≠ 0) :
    HasSum (fun k => slope k ^ (n + 1)) ((-1) ^ n * bernoulli (n + 1) / (n + 1)! : ℂ) := by
  have h := (hasSum_one_div_pow_mul_fourier_mul_bernoulliFun (k := n + 1) (by omega)
    (x := 0) ⟨le_rfl, zero_le_one⟩).mul_left ((I / (2 * π)) ^ (n + 1))
  have hI : (I / (2 * π)) ^ (n + 1) * (2 * π * I) ^ (n + 1) = (-1) ^ (n + 1) := by
    rw [← mul_pow, div_mul_comm, mul_div_cancel_left₀ _ (by simp [Real.pi_ne_zero]), I_mul_I]
  have e : ((-1) ^ n * bernoulli (n + 1) / (n + 1)! : ℂ) = (I / (2 * π)) ^ (n + 1) *
      (-(2 * π * I) ^ (n + 1) / (n + 1)! * bernoulliFun (n + 1) 0) := by
    rw [bernoulliFun_eval_zero]
    push_cast
    linear_combination (bernoulli (n + 1) / (n + 1)! : ℂ) * hI
  rw [e]
  refine h.congr_fun fun k => ?_
  rw [slope, ← div_div, div_pow, div_eq_mul_one_div]
  simp

/-! ### The transform -/

theorem slope_eq (k : ℤ) : slope k = ((1 / (2 * π * k) : ℝ) : ℂ) * I := by
  rw [slope]
  push_cast
  ring

theorem im_slope_mul (k : ℤ) (ζ : ℂ) : (slope k * ζ).im = 1 / (2 * π * k) * ζ.re := by
  rw [slope_eq, mul_assoc, im_ofReal_mul, I_mul_im]

theorem re_slope_mul (k : ℤ) (ζ : ℂ) : (slope k * ζ).re = -(1 / (2 * π * k) * ζ.im) := by
  rw [slope_eq, mul_assoc, re_ofReal_mul, I_mul_re, mul_neg]

/-- A bound for the logarithm on a line through `1` that is not real. -/
theorem norm_log_one_add_le_of_im {w : ℂ} (h : w.im ≠ 0) :
    ‖log (1 + w)‖ ≤ ‖w‖ ^ 2 / |w.im| := by
  have hs : ∀ s : ℝ, |w.im| ≤ ‖w‖ * ‖1 + s * w‖ := fun s => by
    have e : (w * (starRingEnd ℂ) (1 + s * w)).im = w.im := by simp; ring
    rw [← Complex.norm_conj (1 + s * w), ← norm_mul, ← e]
    exact abs_im_le_norm _
  have hw : 0 < ‖w‖ := norm_pos_iff.2 fun h0 => h (by simp [h0])
  have h1 := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun s : ℝ => log (1 + s * w))
    (f' := fun s => w / (1 + s * w)) (C := ‖w‖ ^ 2 / |w.im|) (fun s hs' => ?_) fun s _ => ?_
  · simpa using h1
  · have h3 : HasDerivAt (fun s : ℝ => 1 + (s : ℂ) * w) w s := by
      simpa using ((hasDerivAt_id s).ofReal_comp.mul_const w).const_add 1
    exact (h3.clog_real (one_add_mem_slitPlane (mem_slitPlane_iff.2 (.inr h))
      hs'.1)).hasDerivWithinAt
  · have h2 : 0 < ‖1 + s * w‖ := by
      by_contra h3
      have := hs s
      rw [le_antisymm (not_lt.1 h3) (norm_nonneg _), mul_zero] at this
      exact h (abs_nonpos_iff.1 this)
    rw [norm_div, div_le_div_iff₀ h2 (abs_pos.2 h), sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hs s) hw.le

/-- The terms of the transform off the imaginary axis. -/
theorem norm_term_le (k : ℤ) {ζ : ℂ} (h : ζ.re ≠ 0) :
    ‖slope k * log (1 + slope k * ζ)‖ ≤ ‖slope k‖ ^ 2 * (‖ζ‖ ^ 2 / |ζ.re|) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [slope]
  · have h0 : ‖slope k‖ ≠ 0 := by simp [slope, hk, Real.pi_ne_zero]
    have h1 : |(slope k * ζ).im| = ‖slope k‖ * |ζ.re| := by
      rw [im_slope_mul, abs_mul, norm_slope, abs_div, abs_mul, abs_of_pos Real.two_pi_pos, abs_one]
    have h2 := norm_log_one_add_le_of_im (w := slope k * ζ) fun h3 => by
      rw [h3, abs_zero] at h1
      exact mul_ne_zero h0 (abs_ne_zero.2 h) h1.symm
    rw [h1, norm_mul, mul_pow, sq ‖slope k‖, mul_assoc, mul_div_mul_left _ _ h0,
      mul_div_assoc] at h2
    rw [norm_mul, sq ‖slope k‖, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)

/-- A sum of functions with the bounds of the terms of the transform is analytic. -/
theorem analyticAt_tsum {F : ℤ → ℂ → ℂ} {u : ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ k ζ, (u * ζ).re ≠ 0 → DifferentiableAt ℂ (F k) ζ)
    (hle : ∀ k ζ, (u * ζ).re ≠ 0 →
      ‖F k ζ‖ ≤ ‖slope k‖ ^ 2 * (C * (‖u * ζ‖ ^ 2 / |(u * ζ).re|)))
    {ζ₀ : ℂ} (h : (u * ζ₀).re ≠ 0) : AnalyticAt ℂ (fun ζ => ∑' k, F k ζ) ζ₀ := by
  have hc : Continuous fun ζ : ℂ => (u * ζ).re := by fun_prop
  have hq : ContinuousAt (fun ζ : ℂ => ‖u * ζ‖ ^ 2 / |(u * ζ).re|) ζ₀ :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (abs_ne_zero.2 h)
  obtain ⟨U, hU, hUo, hζ₀⟩ := eventually_nhds_iff.1 ((hc.continuousAt.eventually_ne h).and
    (hq.eventually_lt (continuousAt_const (y := ‖u * ζ₀‖ ^ 2 / |(u * ζ₀).re| + 1)) (lt_add_one _)))
  refine (differentiableOn_tsum_of_summable_norm (summable_norm_slope_sq.mul_right
    (C * (‖u * ζ₀‖ ^ 2 / |(u * ζ₀).re| + 1)))
    (fun k ζ hζ => (hF k ζ (hU ζ hζ).1).differentiableWithinAt)
    hUo fun k ζ hζ => (hle k ζ (hU ζ hζ).1).trans ?_).analyticAt (hUo.mem_nhds hζ₀)
  gcongr
  exact (hU ζ hζ).2.le

/-- The transform is analytic off the imaginary axis. -/
theorem analyticAt_transform {ζ : ℂ} (h : ζ.re ≠ 0) : AnalyticAt ℂ transform ζ := by
  refine (analyticAt_tsum (u := 1) (C := 1) zero_le_one (fun k ζ hζ => ?_) (fun k ζ hζ => ?_)
    (by simpa using h)).neg
  · rw [one_mul] at hζ
    rcases eq_or_ne k 0 with rfl | hk
    · simp [slope]
    · refine (DifferentiableAt.clog (by fun_prop) (mem_slitPlane_iff.2 (.inr ?_))).const_mul _
      rw [add_im, one_im, zero_add, im_slope_mul]
      exact mul_ne_zero (by simp [hk, Real.pi_ne_zero]) hζ
  · rw [one_mul] at hζ ⊢
    rw [one_mul]
    exact norm_term_le k hζ

/-- The terms of the Taylor series of the logarithms in the transform. -/
def taylorTerm (z : ℂ) (p : ℤ × ℕ) : ℂ :=
  -(slope p.1 * ((-1) ^ (p.2 + 1) * (slope p.1 * z) ^ p.2 / p.2))

theorem summable_taylorTerm {z : ℂ} (hz : ‖z‖ < 1) : Summable (taylorTerm z) := by
  have h := summable_norm_slope_sq.mul_of_nonneg
      (summable_geometric_of_lt_one (norm_nonneg z) hz) (fun k => sq_nonneg ‖slope k‖)
      fun n => pow_nonneg (norm_nonneg z) n
  refine Summable.of_norm_bounded h fun ⟨k, n⟩ => ?_
  rcases n with - | n
  · simp [taylorTerm]
  · have h1 : ‖slope k‖ ^ n ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) ((norm_slope_le k).trans (by norm_num))
    have h2 : (1 : ℝ) ≤ n + 1 := by linarith [n.cast_nonneg (α := ℝ)]
    have h3 : ‖((n + 1 : ℕ) : ℂ)‖ = n + 1 := by
      rw [Complex.norm_natCast]; push_cast; ring
    have e : ‖taylorTerm z (k, n + 1)‖ =
        ‖slope k‖ ^ 2 * ‖z‖ ^ (n + 1) * (‖slope k‖ ^ n / (n + 1)) := by
      simp only [taylorTerm, norm_neg, norm_mul, norm_div, norm_pow, norm_one, one_pow, one_mul, h3]
      ring
    rw [e]
    exact mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (h1.trans h2) (by positivity))

theorem hasSum_taylorTerm_left {z : ℂ} (hz : ‖z‖ < 1) (k : ℤ) :
    HasSum (fun n => taylorTerm z (k, n)) (-(slope k * log (1 + slope k * z))) := by
  have h : ‖slope k * z‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_slope_le k, norm_nonneg z, norm_nonneg (slope k)]
  exact ((hasSum_taylorSeries_log h).mul_left (slope k)).neg

theorem hasSum_taylorTerm_right (z : ℂ) (n : ℕ) :
    HasSum (fun k => taylorTerm z (k, n)) (coeff n series / (n ! : ℂ) * z ^ n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [taylorTerm, series]
  · have h := (hasSum_slope_pow hn).mul_right ((-1) ^ n * z ^ n / n)
    have hs : ((-1) ^ n * (-1) ^ n : ℂ) = 1 := by rw [← mul_pow]; simp
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
    have e : coeff n series / (n ! : ℂ) * z ^ n =
        (-1) ^ n * bernoulli (n + 1) / (n + 1)! * ((-1) ^ n * z ^ n / n) := by
      rw [series, coeff_mk, Nat.factorial_succ]
      push_cast
      have h1 : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
      have h2 : (n + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero n
      field_simp
      linear_combination -(bernoulli (n + 1) * z ^ n : ℂ) * hs
    rw [e]
    refine h.congr_fun fun k => ?_
    simp only [taylorTerm]
    ring

/-- The transform is the Borel transform of Stirling's series. -/
theorem hasFPowerSeriesAt_transform : HasFPowerSeriesAt transform (borelSeries series) 0 := by
  refine hasFPowerSeriesAt_iff_hasSum.2 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
  have hz1 : ‖z‖ < 1 := by simpa using hz
  have h := (summable_taylorTerm hz1).hasSum
  have h1 := h.prod_fiberwise (hasSum_taylorTerm_left hz1)
  have h2 := ((Equiv.prodComm ℕ ℤ).hasSum_iff.2 h).prod_fiberwise (hasSum_taylorTerm_right z)
  rwa [transform, ← tsum_neg, h1.tsum_eq]

/-- Beyond finitely many terms the transform is analytic on a disc. -/
theorem analyticAt_tail {R : ℝ} {K : Finset ℤ} (hK : ∀ k ∉ K, ‖slope k‖ * R ≤ 1 / 2) {ζ : ℂ}
    (hζ : ‖ζ‖ < R) : AnalyticAt ℂ
      (fun ζ => ∑' k : {k // k ∉ K}, slope k * log (1 + slope k * ζ)) ζ := by
  have hle (k : {k // k ∉ K}) (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) R) : ‖slope k * w‖ ≤ 1 / 2 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hw).le (norm_nonneg _)).trans (hK k k.2)
  refine (differentiableOn_tsum_of_summable_norm (U := Metric.ball 0 R)
    ((summable_norm_slope_sq.subtype _).mul_right (3 / 2 * R)) (fun k w hw => ?_) Metric.isOpen_ball
    fun k w hw => ?_).analyticAt (Metric.isOpen_ball.mem_nhds (by simpa using hζ))
  · have h1 : 1 + slope k * w ∈ slitPlane :=
      mem_slitPlane_of_norm_lt_one ((hle k w hw).trans_lt (by norm_num))
    have h2 : DifferentiableAt ℂ (fun ζ => 1 + slope k * ζ) w := by fun_prop
    exact ((h2.clog h1).const_mul _).differentiableWithinAt
  · have h1 := norm_log_one_add_half_le_self (hle k w hw)
    rw [norm_mul] at h1
    rw [norm_mul, Function.comp_apply, sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) (norm_nonneg _)
    nlinarith [norm_nonneg (slope k), mem_ball_zero_iff.1 hw]

/-- The transform continues along every path that misses the points `2πik` with `k ≠ 0`. -/
theorem continuesAlong_series {γ : C(unitInterval, ℂ)} (h0 : γ 0 = 0)
    (hγ : ∀ t k, 1 + slope k * γ t ≠ 0) : ContinuesAlong (borelSeries series) γ := by
  have h (k : ℤ) : ContinuesAlong (borelSeries logSeries)
      (⟨fun t => slope k * γ t, by fun_prop⟩ : C(unitInterval, ℂ)) :=
    continuesAlong_logSeries (by simp [h0]) fun t => hγ t k
  choose G hG0 hGa hGe using h
  simp only [ContinuousMap.coe_mk] at hG0 hGa hGe
  obtain ⟨N, hN⟩ := exists_nat_ge (‖γ‖ + 1)
  let K : Finset ℤ := Finset.Icc (-N) N
  have hK : ∀ k ∉ K, ‖slope k‖ * (‖γ‖ + 1) ≤ 1 / 2 := fun k hk => by
    have h1 : (N : ℝ) ≤ |(k : ℝ)| := by
      rw [Finset.mem_Icc, ← abs_le, not_le] at hk
      exact_mod_cast hk.le
    have h2 : 0 < |(k : ℝ)| := lt_of_lt_of_le (by positivity) (hN.trans h1)
    rw [norm_slope, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  let tail : ℂ → ℂ := fun ζ => ∑' k : {k // k ∉ K}, slope k * log (1 + slope k * ζ)
  refine ⟨fun t ζ => -(∑ k ∈ K, slope k * G k t (slope k * ζ) + tail ζ), ?_, fun t => ?_,
    fun t => ?_⟩
  · have h1 (k : ℤ) : ∀ᶠ ζ in 𝓝 (0 : ℂ), G k 0 (slope k * ζ) = log (1 + slope k * ζ) := by
      have h2 := hG0 k
      rw [h0, mul_zero] at h2
      have h5 : ∀ᶠ w in 𝓝 (0 : ℂ), G k 0 w = log (1 + w) := by
        filter_upwards [hasFPowerSeriesAt_iff_hasSum.1 h2,
          hasFPowerSeriesAt_iff_hasSum.1 hasFPowerSeriesAt_logSeries] with w h3 h4
        exact h3.unique h4
      exact ((continuous_const_mul (slope k)).tendsto' 0 0 (mul_zero _)).eventually h5
    rw [h0]
    refine hasFPowerSeriesAt_transform.congr ?_
    filter_upwards [(Filter.eventually_all_finset K).2 fun k _ => h1 k,
      Metric.ball_mem_nhds (0 : ℂ) one_pos] with ζ h2 hζ
    have h3 := ((summable_taylorTerm (z := ζ) (by simpa using hζ)).hasSum.prod_fiberwise
      (hasSum_taylorTerm_left (by simpa using hζ))).summable.neg
    simp only [neg_neg] at h3
    rw [transform, ← h3.sum_add_tsum_subtype_compl K,
      Finset.sum_congr rfl fun k hk => congrArg (slope k * ·) (h2 k hk)]
  · refine ((Finset.analyticAt_fun_sum K fun k _ => ?_).add (analyticAt_tail hK ?_)).neg
    · exact analyticAt_const.mul ((hGa k t).fun_comp (f := fun ζ => slope k * ζ) (by fun_prop))
    · exact (γ.norm_coe_le_norm t).trans_lt (lt_add_one _)
  · filter_upwards [(Filter.eventually_all_finset K).2 fun k _ => hGe k t] with s hs
    have h1 : ∀ k ∈ K, ∀ᶠ ζ in 𝓝 (γ s), G k s (slope k * ζ) = G k t (slope k * ζ) := fun k hk =>
      ((continuous_const_mul (slope k)).tendsto (γ s)).eventually (hs k hk)
    filter_upwards [(Filter.eventually_all_finset K).2 h1] with ζ hζ
    rw [Finset.sum_congr rfl fun k hk => congrArg (slope k * ·) (hζ k hk)]

/-! ### The Borel sums -/

/-- The Borel sum of Stirling's series at `τ` along the ray through `u τ`, for `re u > 0`. -/
def borelSum (u τ : ℂ) : ℂ := -∑' k, slope k * laplace u (slope k * (u * τ))

theorem norm_integrand_le (k : ℤ) {u z : ℂ} (h : z.re ≠ 0) {s : ℝ} (hs : 0 < s) :
    ‖slope k * integrand u (slope k * z) s‖ ≤
      ‖slope k‖ ^ 2 * (‖z‖ ^ 2 / |z.re|) * (‖u‖ * (s * Real.exp (-(s * u.re)))) := by
  have h1 := norm_term_le k (ζ := s * z) (by simpa [hs.ne'] using h)
  have h2 : ‖(s : ℂ) * z‖ ^ 2 / |((s : ℂ) * z).re| = s * (‖z‖ ^ 2 / |z.re|) := by
    rw [re_ofReal_mul, abs_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le,
      abs_of_pos hs]
    field_simp
  have h3 : slope k * integrand u (slope k * z) s =
      u * cexp (-(s * u)) * (slope k * log (1 + slope k * (s * z))) := by
    rw [integrand, mul_left_comm (s : ℂ)]
    ring
  rw [h2] at h1
  rw [h3, norm_mul, norm_mul]
  calc ‖u‖ * ‖cexp (-(s * u))‖ * ‖slope k * log (1 + slope k * (s * z))‖
      ≤ ‖u‖ * Real.exp (-(s * u.re)) * (‖slope k‖ ^ 2 * (s * (‖z‖ ^ 2 / |z.re|))) := by
        gcongr
        exact norm_exp_neg_le hs.le le_rfl
    _ = _ := by ring

theorem integrableOn_bound {u : ℂ} (hu : 0 < u.re) :
    IntegrableOn (fun s : ℝ => ‖u‖ * (s * Real.exp (-(s * u.re)))) (Ioi 0) := by
  simpa [IntegrableOn] using (integrableOn_pow_mul_exp 1 hu).const_mul ‖u‖

theorem slope_mul_mem_slitPlane {k : ℤ} (hk : k ≠ 0) {z : ℂ} (h : z.re ≠ 0) :
    slope k * z ∈ slitPlane := by
  refine mem_slitPlane_iff.2 (.inr ?_)
  rw [im_slope_mul]
  exact mul_ne_zero (by simp [hk, Real.pi_ne_zero]) h

theorem integrableOn_term (k : ℤ) {u z : ℂ} (hu : 0 < u.re) (h : z.re ≠ 0) :
    IntegrableOn (fun s => slope k * integrand u (slope k * z) s) (Ioi 0) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [slope]
  · exact (integrableOn_integrand hu (slope_mul_mem_slitPlane hk h)).const_mul _

/-- The bound of the terms of the Borel sum. -/
theorem norm_mul_laplace_le (k : ℤ) {u z : ℂ} (hu : 0 < u.re) (h : z.re ≠ 0) :
    ‖slope k * laplace u (slope k * z)‖ ≤ ‖slope k‖ ^ 2 *
      ((∫ s in Ioi (0 : ℝ), ‖u‖ * (s * Real.exp (-(s * u.re)))) * (‖z‖ ^ 2 / |z.re|)) := by
  rw [laplace, ← integral_const_mul]
  refine (norm_integral_le_of_norm_le ((integrableOn_bound hu).const_mul
    (‖slope k‖ ^ 2 * (‖z‖ ^ 2 / |z.re|))) ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun s hs => norm_integrand_le k h hs))).trans_eq ?_
  rw [integral_const_mul]
  ring

theorem hasSum_laplace {u z : ℂ} (hu : 0 < u.re) (h : z.re ≠ 0) :
    HasSum (fun k => slope k * laplace u (slope k * z))
      (-∫ s in Ioi (0 : ℝ), u * cexp (-(s * u)) * transform (s * z)) := by
  have h1 := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi (0 : ℝ)))
    (fun k => integrableOn_term k hu h) ?_
  · have e : ∫ s in Ioi (0 : ℝ), ∑' k, slope k * integrand u (slope k * z) s =
        -∫ s in Ioi (0 : ℝ), u * cexp (-(s * u)) * transform (s * z) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only [transform, mul_neg, neg_neg, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [integrand, mul_left_comm (s : ℂ)]
      ring
    rw [← e]
    exact h1.congr_fun fun k => by rw [laplace, integral_const_mul]
  · refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun s => norm_nonneg _) (fun k => ?_)
      (summable_norm_slope_sq.mul_right (‖z‖ ^ 2 / |z.re| *
        ∫ s in Ioi (0 : ℝ), ‖u‖ * (s * Real.exp (-(s * u.re)))))
    rw [← mul_assoc, ← integral_const_mul]
    exact setIntegral_mono_on (integrableOn_term k hu h).norm ((integrableOn_bound hu).const_mul _)
      measurableSet_Ioi fun s hs => norm_integrand_le k h hs

theorem norm_transform_le {ζ : ℂ} (h : ζ.re ≠ 0) :
    ‖transform ζ‖ ≤ (∑' k, ‖slope k‖ ^ 2) * (‖ζ‖ ^ 2 / |ζ.re|) := by
  rw [transform, norm_neg]
  exact tsum_of_norm_bounded (summable_norm_slope_sq.hasSum.mul_right _) fun k => norm_term_le k h

theorem integrableOn_transform {u z : ℂ} (hu : 0 < u.re) (h : z.re ≠ 0) :
    IntegrableOn (fun s : ℝ => u * cexp (-(s * u)) * transform (s * z)) (Ioi 0) := by
  refine Integrable.mono' ((integrableOn_bound hu).const_mul
    ((∑' k, ‖slope k‖ ^ 2) * (‖z‖ ^ 2 / |z.re|))) (ContinuousOn.aestronglyMeasurable
      (fun s hs => ContinuousAt.continuousWithinAt ?_) measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_))
  · have h1 : ((s : ℂ) * z).re ≠ 0 := by
      rw [re_ofReal_mul]
      exact mul_ne_zero (ne_of_gt hs) h
    exact ContinuousAt.mul (by fun_prop)
      (ContinuousAt.comp' (analyticAt_transform h1).continuousAt (by fun_prop))
  · have hs' : 0 < s := hs
    have h1 := norm_transform_le (ζ := s * z) (by simpa [hs'.ne'] using h)
    rw [re_ofReal_mul, abs_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs'.le,
      abs_of_pos hs'] at h1
    rw [norm_mul, norm_mul]
    calc ‖u‖ * ‖cexp (-(s * u))‖ * ‖transform (s * z)‖
        ≤ ‖u‖ * Real.exp (-(s * u.re)) *
          ((∑' k, ‖slope k‖ ^ 2) * ((s * ‖z‖) ^ 2 / (s * |z.re|))) := by
          gcongr
          exact norm_exp_neg_le hs'.le le_rfl
      _ = _ := by field_simp

/-- **The Borel sums of Stirling's series** off the imaginary axis. -/
theorem hasBorelSumAlong_series {τ : ℂ} {θ : ℝ} (hθ : 0 < Real.cos θ)
    (h : ((Circle.exp θ : ℂ) * τ).re ≠ 0) :
    HasBorelSumAlong series τ θ (borelSum (Circle.exp θ) τ) := by
  have hu : 0 < (Circle.exp θ : ℂ).re := by rwa [re_circle]
  refine ⟨transform, hasFPowerSeriesAt_transform, fun t ht => ?_, ?_⟩
  · rcases ht.eq_or_lt with rfl | ht
    · simpa using hasFPowerSeriesAt_transform.analyticAt
    · refine analyticAt_transform ?_
      rw [mul_assoc, re_ofReal_mul]
      exact mul_ne_zero ht.ne' h
  · rw [borelSum, (hasSum_laplace hu h).tsum_eq, neg_neg]
    simpa only [mul_assoc, id] using
      intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_transform hu h) tendsto_id

/-- The Borel sum is the same for all rays on one side of the imaginary axis. -/
theorem borelSum_congr {u v τ : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) {ε : ℝ}
    (h : 0 < ε * (u * τ).re) (h' : 0 < ε * (v * τ).re) : borelSum u τ = borelSum v τ := by
  rw [borelSum, borelSum, neg_inj]
  refine tsum_congr fun k => ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp [slope]
  have hd (w : ℂ) : (w * (slope k * τ) * ((ε * k : ℝ) * -I)).re = ε * (w * τ).re / (2 * π) := by
    have h1 : w * (slope k * τ) * ((ε * k : ℝ) * -I) = ((ε / (2 * π) : ℝ) : ℂ) * (w * τ) := by
      rw [slope]
      push_cast
      field_simp
      linear_combination -(w * τ * ε) * I_sq
    rw [h1, re_ofReal_mul]
    ring
  rw [mul_left_comm, mul_left_comm _ v, laplace_eq_laplace (d := (ε * k : ℝ) * -I)
    (fun z hz => mem_slitPlane_iff.2 (.inr fun h0 => ?_)) hu (by rw [hd]; positivity) hv
    (by rw [hd]; positivity)]
  rw [mul_left_comm, re_ofReal_mul] at hz
  simp [h0] at hz

/-- The Borel sum is analytic in `τ`. -/
theorem analyticAt_borelSum {u τ : ℂ} (hu : 0 < u.re) (h : (u * τ).re ≠ 0) :
    AnalyticAt ℂ (borelSum u) τ := by
  refine (analyticAt_tsum (integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall fun s hs => ?_))) (fun k z hz => ?_)
    (fun k z hz => norm_mul_laplace_le k hu hz) h).neg
  · have : (0 : ℝ) < s := hs
    simp only [Pi.zero_apply]
    positivity
  · rcases eq_or_ne k 0 with rfl | hk
    · simp [slope]
    · have h1 := differentiableAt_laplace (p₀ := u) (p₁ := 0) (q₀ := 0) (q₁ := slope k * u)
        (z₀ := z) (by simpa using hu) (by simpa [mul_assoc] using slope_mul_mem_slitPlane hk hz)
      simpa [mul_assoc] using h1.const_mul (slope k)

/-- **The jump of the Borel sums across the imaginary axis.** -/
theorem hasSum_jump {u v τ : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) {ε : ℝ} (hτ : 0 < ε * τ.im)
    (h : ε * (u * τ).re < 0) (h' : 0 < ε * (v * τ).re) :
    HasSum (fun k : ℤ => if 0 < ε * k then -(1 / k : ℂ) * cexp (-(2 * π * I * k) / τ) else 0)
      (borelSum u τ - borelSum v τ) := by
  have h1 := hasSum_laplace hu (z := u * τ) fun h0 => by simp [h0] at h
  have h2 := hasSum_laplace hv (z := v * τ) fun h0 => by simp [h0] at h'
  have e : borelSum u τ - borelSum v τ = (∑' k, slope k * laplace v (slope k * (v * τ))) -
      ∑' k, slope k * laplace u (slope k * (u * τ)) := by
    rw [borelSum, borelSum]; ring
  rw [e]
  refine (h2.summable.hasSum.sub h1.summable.hasSum).congr_fun fun k => ?_
  have hε : ε ≠ 0 := fun h0 => by simp [h0] at hτ
  rcases eq_or_ne k 0 with rfl | hk
  · simp [slope]
  have hk0 : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
  have hx (x : ℝ) : 1 / (2 * π * k) * x = ε * x / (2 * π * (ε * k)) := by field_simp
  rw [← mul_sub, mul_left_comm _ v, mul_left_comm _ u]
  rcases (mul_ne_zero hε hk0).lt_or_gt with hk1 | hk1
  · have hre : 0 < (slope k * τ).re := by
      rw [re_slope_mul, hx, neg_pos]
      exact div_neg_of_pos_of_neg hτ (mul_neg_of_pos_of_neg Real.two_pi_pos hk1)
    have hc (w : ℂ) (hw : 0 < w.re) :
        0 < (w * (slope k * τ) * (starRingEnd ℂ) (slope k * τ)).re := by
      rw [mul_assoc, mul_conj, re_mul_ofReal]
      exact mul_pos hw (normSq_pos.2 fun h0 => by simp [h0] at hre)
    rw [if_neg hk1.not_gt, laplace_eq_laplace (fun z hz => ?_) hu (hc u hu) hv (hc v hv), sub_self,
      mul_zero]
    rw [mem_slitPlane_iff]
    by_contra hz'
    push Not at hz'
    rw [mul_re, hz'.2, zero_mul, sub_zero, conj_re] at hz
    nlinarith [hz'.1]
  · rw [if_pos hk1, laplace_jump ?_ hu ?_ hv ?_]
    · have hτ0 : τ ≠ 0 := fun h0 => by simp [h0] at hτ
      have hk2 : (k : ℂ) ≠ 0 := Int.cast_ne_zero.2 hk
      have h3 : 1 / (slope k * τ) = -(2 * π * I * k) / τ := by
        rw [slope]
        field_simp
        rw [I_sq, neg_neg]
      have h4 : slope k * (2 * π * I) = -(1 / k) := by
        rw [slope]
        field_simp
        exact I_sq
      rw [h3, ← mul_assoc, h4]
    · rw [re_slope_mul, hx, neg_lt_zero]
      positivity
    · rw [mul_left_comm, im_slope_mul, hx]
      exact div_neg_of_neg_of_pos h (by positivity)
    · rw [mul_left_comm, im_slope_mul, hx]
      positivity

end ComplementaryLemmas.StirlingSeries
