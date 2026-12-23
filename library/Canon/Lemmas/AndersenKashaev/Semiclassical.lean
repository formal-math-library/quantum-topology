import Canon.Lemmas.AndersenKashaev.Line
import Canon.Lemmas.StateIntegral.PhiFunctionalEquation
import Canon.Lemmas.Dilogarithm.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The semiclassical limit of Faddeev's quantum dilogarithm

For small `b` the logarithm of `Φ_b` at `u / (2πb)` is `S(u) / b ^ 2` up to `O(b ^ 2)`, uniformly
on closed left half strips, where `S(u) = -(i / 2π) Li₂(-exp u)`.
-/

open MeasureTheory Filter Topology Complex
open scoped Real

noncomputable section

namespace AndersenKashaev

/-- The point `t + i/4` of the line of integration. -/
def linePoint (t : ℝ) : ℂ :=
  t + (1 / 4 : ℝ) * I

/-- The real part of a point of the line. -/
@[simp] theorem linePoint_re (t : ℝ) : (linePoint t).re = t := by simp [linePoint]

/-- The imaginary part of a point of the line. -/
@[simp] theorem linePoint_im (t : ℝ) : (linePoint t).im = 1 / 4 := by simp [linePoint]

/-- The line misses the origin. -/
theorem linePoint_ne_zero (t : ℝ) : linePoint t ≠ 0 := fun h => by
  simpa using congrArg Complex.im h

/-- The line is continuous. -/
@[fun_prop]
theorem continuous_linePoint : Continuous linePoint := by
  unfold linePoint; fun_prop

/-- The Fourier integral of `v ^ n / (4 v ^ 2 sinh v)` along the line `Im v = 1/4`. -/
def sinhMoment (n : ℕ) (u : ℂ) : ℂ :=
  ∫ t : ℝ, exp (-I * u * (linePoint t) / π) * (linePoint t) ^ n /
    (4 * (linePoint t) ^ 2 * sinh (linePoint t))

/-- The point of the line `Im v = 1/4` is at distance at least `1/4` from zero. -/
theorem quarter_le_norm_linePoint (t : ℝ) : (1 / 4 : ℝ) ≤ ‖linePoint t‖ := by
  simpa using abs_im_le_norm (linePoint t)

/-- `sinh` does not vanish on the line `Im v = 1/4`. -/
theorem sinh_linePoint_ne_zero (t : ℝ) : sinh (linePoint t) ≠ 0 :=
  StateIntegral.sinh_ne_zero_of_abs_im_lt (linePoint_ne_zero t)
    (by rw [linePoint_im, abs_of_pos (by norm_num)]; linarith [Real.pi_gt_three])

/-- The exponential factor of the moments. -/
theorem norm_exp_moment (u : ℂ) (t : ℝ) :
    ‖exp (-I * u * (linePoint t) / π)‖ = Real.exp ((u.re / 4 + u.im * t) / π) := by
  rw [norm_exp, div_ofReal_re]
  congr 2
  simp only [mul_re, mul_im, neg_re, neg_im, I_re, I_im, linePoint_re, linePoint_im]
  ring

/-- The integrand of a moment of order at most two decays like `exp (-(1 - |Im u| / π) |t|)`. -/
theorem exists_norm_moment_le :
    ∃ K : ℝ, 0 < K ∧ ∀ n ≤ 2, ∀ (u : ℂ) (t : ℝ),
      ‖exp (-I * u * (linePoint t) / π) * (linePoint t) ^ n /
        (4 * (linePoint t) ^ 2 * sinh (linePoint t))‖ ≤
      K * Real.exp (u.re / (4 * π)) * Real.exp (-(1 - |u.im| / π) * |t|) := by
  obtain ⟨L, hL, hLb⟩ := exists_exp_le_norm_sinh_line (a := 1) (c := 1 / 4) (by simp)
    (by norm_num) (by simp only [inv_one, one_re, mul_one]
                      rw [abs_of_pos (by norm_num)]; linarith [Real.pi_gt_three])
  refine ⟨4 / L, by positivity, fun n hn u t => ?_⟩
  set v : ℂ := linePoint t with hv
  have hv0 : (1 / 4 : ℝ) ≤ ‖v‖ := quarter_le_norm_linePoint t
  have hs : L * Real.exp |t| ≤ ‖sinh v‖ := by
    have := hLb t
    rwa [one_re, one_mul, one_mul] at this
  have hvn : ‖v‖ ^ n / (4 * ‖v‖ ^ 2) ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    interval_cases n <;> nlinarith
  have hexp : ‖exp (-I * u * v / π)‖ ≤
      Real.exp (u.re / (4 * π)) * Real.exp (|u.im| / π * |t|) := by
    rw [hv, norm_exp_moment, ← Real.exp_add, Real.exp_le_exp,
      show (u.re / 4 + u.im * t) / π = u.re / (4 * π) + u.im * t / π by ring,
      show |u.im| / π * |t| = |u.im * t| / π by rw [abs_mul]; ring]
    gcongr
    exact le_abs_self _
  rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, RCLike.norm_ofNat]
  calc ‖exp (-I * u * v / π)‖ * ‖v‖ ^ n / (4 * ‖v‖ ^ 2 * ‖sinh v‖)
      = ‖v‖ ^ n / (4 * ‖v‖ ^ 2) * (‖exp (-I * u * v / π)‖ / ‖sinh v‖) := by ring
    _ ≤ 4 * (Real.exp (u.re / (4 * π)) * Real.exp (|u.im| / π * |t|) / (L * Real.exp |t|)) := by
        gcongr
    _ = _ := by
        rw [show -(1 - |u.im| / π) * |t| = |u.im| / π * |t| - |t| by ring, Real.exp_sub]
        field_simp

/-- The integrand of a moment is continuous along the line. -/
theorem continuous_moment (n : ℕ) (u : ℂ) :
    Continuous fun t : ℝ => exp (-I * u * (linePoint t) / π) *
      (linePoint t) ^ n /
        (4 * (linePoint t) ^ 2 * sinh (linePoint t)) := by
  refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
  simp [sinh_linePoint_ne_zero t, linePoint_ne_zero t]

/-- A moment of order at most two is integrable for `|Im u| < π`. -/
theorem integrable_moment {n : ℕ} (hn : n ≤ 2) {u : ℂ} (hu : |u.im| < π) :
    Integrable fun t : ℝ => exp (-I * u * (linePoint t) / π) *
      (linePoint t) ^ n /
        (4 * (linePoint t) ^ 2 * sinh (linePoint t)) := by
  obtain ⟨K, -, hK⟩ := exists_norm_moment_le
  refine ((StateIntegral.integrable_exp_neg_mul_abs (sub_pos.2 ?_)).const_mul _).mono'
    (continuous_moment n u).aestronglyMeasurable (Eventually.of_forall fun t => hK n hn u t)
  rw [div_lt_one Real.pi_pos]
  exact hu

/-- The moments of order at most two are exponentially small to the left. -/
theorem exists_norm_sinhMoment_le {n : ℕ} (hn : n ≤ 2) {Y : ℝ} (hY : Y < π) :
    ∃ C : ℝ, ∀ u : ℂ, |u.im| ≤ Y → ‖sinhMoment n u‖ ≤ C * Real.exp (u.re / (4 * π)) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_moment_le
  have hδ : 0 < 1 - Y / π := sub_pos.2 (by rwa [div_lt_one Real.pi_pos])
  refine ⟨K * ∫ t : ℝ, Real.exp (-(1 - Y / π) * |t|), fun u hu => ?_⟩
  refine (norm_integral_le_of_norm_le
    (g := fun t : ℝ => K * Real.exp (u.re / (4 * π)) * Real.exp (-(1 - Y / π) * |t|))
    ((StateIntegral.integrable_exp_neg_mul_abs hδ).const_mul _)
    (Eventually.of_forall fun t => ?_)).trans (le_of_eq ?_)
  · refine (hK n hn u t).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
    exact mul_le_mul_of_nonneg_right (neg_le_neg (by gcongr)) (abs_nonneg t)
  · rw [integral_const_mul]; ring

/-- A moment of order at most one is differentiable, with derivative the next one. -/
theorem hasDerivAt_sinhMoment {n : ℕ} (hn : n ≤ 1) {u₀ : ℂ} (hu : |u₀.im| < π) :
    HasDerivAt (sinhMoment n) (-I / π * sinhMoment (n + 1) u₀) u₀ := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_moment_le
  set r : ℝ := (π - |u₀.im|) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set v : ℝ → ℂ := linePoint with hv
  set G : ℕ → ℂ → ℝ → ℂ := fun m u t => exp (-I * u * v t / π) * v t ^ m /
    (4 * v t ^ 2 * sinh (v t)) with hG
  have hδ : 0 < 1 - (|u₀.im| + r) / π := sub_pos.2 (by rw [div_lt_one Real.pi_pos, hr]; linarith)
  rw [sinhMoment, ← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds u₀ hr0)
    (F' := fun u t => -I / π * G (n + 1) u t)
    (bound := fun t => 1 / π * (K * Real.exp ((|u₀.re| + r) / (4 * π)) *
      Real.exp (-(1 - (|u₀.im| + r) / π) * |t|)))
    (Eventually.of_forall fun u => (continuous_moment n u).aestronglyMeasurable)
    (integrable_moment (le_trans hn one_le_two) hu)
    (continuous_const.mul (continuous_moment (n + 1) u₀)).aestronglyMeasurable
    (Eventually.of_forall fun t u hu' => ?_)
    (((StateIntegral.integrable_exp_neg_mul_abs hδ).const_mul _).const_mul _)
    (Eventually.of_forall fun t u _ => ?_)).2
  · have hd : ‖u - u₀‖ < r := mem_ball_iff_norm.1 hu'
    have hre : u.re ≤ |u₀.re| + r := by
      have := ((le_abs_self _).trans (abs_re_le_norm (u - u₀))).trans hd.le
      rw [sub_re] at this
      linarith [le_abs_self u₀.re]
    have him : |u.im| ≤ |u₀.im| + r := by
      have := (abs_im_le_norm (u - u₀)).trans hd.le
      rw [sub_im] at this
      linarith [abs_sub_abs_le_abs_sub u.im u₀.im]
    rw [norm_mul, norm_div, norm_neg, norm_I, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    refine mul_le_mul_of_nonneg_left ((hK (n + 1) (by omega) u t).trans ?_) (by positivity)
    gcongr
  · have h : HasDerivAt (fun u : ℂ => -I * u * v t / π) (-I * v t / π) u := by
      simpa using (((hasDerivAt_id u).const_mul (-I)).mul_const (v t)).div_const (π : ℂ)
    refine ((h.cexp.mul_const (v t ^ n)).div_const _).congr_deriv ?_
    simp only [hG, pow_succ]
    ring

/-- The second moment is a multiple of the logistic function. -/
theorem sinhMoment_two {u : ℂ} (hu : |u.im| < π) :
    sinhMoment 2 u = -(π * I / 2) * (exp u / (1 + exp u)) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  have hz : |(u / (2 * π)).im| < (1 : ℝ)⁻¹ / 2 := by
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring, div_ofReal_im, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * π), inv_one, div_lt_iff₀ (by positivity)]
    linarith
  have h := StateIntegral.one_add_mul_integral_exp_div_sinh (b := 1) (c := 1 / 4) one_pos
    (by norm_num) (by linarith [Real.pi_gt_three]) hz
  rw [ofReal_one, mul_one, mul_one, show 2 * (π : ℂ) * (u / (2 * π)) = u by field_simp] at h
  have e : (∫ t : ℝ, StateIntegral.sinhKernel 1 (u / (2 * π)) (linePoint t)) =
      4 * sinhMoment 2 u := by
    rw [sinhMoment, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have h0 := linePoint_ne_zero t
    simp only [StateIntegral.sinhKernel, ofReal_one, div_one]
    rw [show -2 * I * (u / (2 * π)) * (linePoint t) =
      -I * u * (linePoint t) / π by field_simp]
    field_simp
  change (1 + exp u) * (∫ t : ℝ, StateIntegral.sinhKernel 1 (u / (2 * π)) (linePoint t)) = _ at h
  rw [e] at h
  have h1 : 1 + exp u ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h
    simp [hπ] at h
  field_simp
  linear_combination h / 2

/-- Off the lines `Im u = ±π` the number `1 + exp u` avoids the negative real axis. -/
theorem one_add_exp_mem_slitPlane {u : ℂ} (hu : |u.im| < π) : 1 + exp u ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra h
  rw [not_or, not_lt, not_not, add_re, one_re, add_im, one_im, zero_add, exp_re, exp_im] at h
  have hs : Real.sin u.im = 0 :=
    (mul_eq_zero.1 h.2).resolve_left (Real.exp_pos _).ne'
  rw [(Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.1 hu).1 (abs_lt.1 hu).2).1 hs, Real.cos_zero,
    mul_one] at h
  linarith [Real.exp_pos u.re]

/-- The derivative of `u ↦ log (1 + exp u)`. -/
theorem hasDerivAt_log_one_add_exp {u : ℂ} (hu : |u.im| < π) :
    HasDerivAt (fun u => log (1 + exp u)) (exp u / (1 + exp u)) u := by
  exact (Complex.hasDerivAt_exp u).const_add 1 |>.clog (one_add_exp_mem_slitPlane hu)

/-- The horizontal limit at the left end of `log (1 + exp u)`. -/
theorem tendsto_log_one_add_exp (h : ℝ) :
    Tendsto (fun r : ℝ => log (1 + exp (r + h * I))) atBot (𝓝 0) := by
  have h0 : Tendsto (fun r : ℝ => 1 + exp ((r : ℂ) + h * I)) atBot (𝓝 1) := by
    have : Tendsto (fun r : ℝ => exp ((r : ℂ) + h * I)) atBot (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa [norm_exp] using Real.tendsto_exp_atBot
    simpa using this.const_add 1
  simpa [Function.comp_def] using (continuousAt_clog one_mem_slitPlane).tendsto.comp h0

/-- A function with zero derivative in the strip which tends to zero at the left end of each
horizontal line is zero. -/
theorem eq_zero_of_hasDerivAt_zero {G : ℂ → ℂ} (hd : ∀ u : ℂ, |u.im| < π → HasDerivAt G 0 u)
    (hl : ∀ h : ℝ, |h| < π → Tendsto (fun r : ℝ => G (r + h * I)) atBot (𝓝 0)) {u : ℂ}
    (hu : |u.im| < π) : G u = 0 := by
  have hd' : ∀ r : ℝ, HasDerivAt (fun r : ℝ => G (r + u.im * I)) 0 r := fun r => by
    have := (hd ((r : ℂ) + u.im * I) (by simpa using hu)).comp (r : ℂ)
      ((hasDerivAt_id' (r : ℂ)).add_const (u.im * I))
    rw [zero_mul] at this
    exact this.comp_ofReal
  have hc : ∀ r : ℝ, G (r + u.im * I) = G (u.re + u.im * I) := fun r =>
    is_const_of_deriv_eq_zero (fun r => (hd' r).differentiableAt) (fun r => (hd' r).deriv) r u.re
  have hlim := (hl u.im hu).congr fun r => hc r
  rw [re_add_im] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- The horizontal limit at the left end of a moment. -/
theorem tendsto_sinhMoment {n : ℕ} (hn : n ≤ 2) {h : ℝ} (hh : |h| < π) :
    Tendsto (fun r : ℝ => sinhMoment n (r + h * I)) atBot (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_norm_sinhMoment_le hn hh
  refine squeeze_zero_norm (fun r => hC (r + h * I) (by simp)) ?_
  have e : ∀ r : ℝ, ((r : ℂ) + h * I).re = r := fun r => by simp
  simp only [e]
  simpa using (Real.tendsto_exp_atBot.comp
    (tendsto_id.atBot_div_const (by positivity : (0 : ℝ) < 4 * π))).const_mul C

/-- The first moment is a multiple of `log (1 + exp u)`. -/
theorem sinhMoment_one {u : ℂ} (hu : |u.im| < π) :
    sinhMoment 1 u = -(1 / 2 : ℂ) * log (1 + exp u) := by
  refine eq_neg_of_add_eq_zero_left (b := (1 / 2 : ℂ) * log (1 + exp u)) ?_ |>.trans (by ring)
  refine eq_zero_of_hasDerivAt_zero (G := fun u => sinhMoment 1 u + 1 / 2 * log (1 + exp u))
    (fun v hv => ?_) (fun h hh => ?_) hu
  · refine ((hasDerivAt_sinhMoment le_rfl hv).add
      ((hasDerivAt_log_one_add_exp hv).const_mul (1 / 2 : ℂ))).congr_deriv ?_
    rw [sinhMoment_two hv]
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
    generalize exp v / (1 + exp v) = w
    field_simp
    linear_combination (w : ℂ) * I_sq
  · simpa using (tendsto_sinhMoment one_le_two hh).add
      ((tendsto_log_one_add_exp h).const_mul (1 / 2 : ℂ))

/-- The leading term of the semiclassical expansion. -/
theorem sinhMoment_zero {u : ℂ} (hu : |u.im| < π) :
    sinhMoment 0 u = -(I / (2 * π)) * dilog (-exp u) := by
  refine eq_neg_of_add_eq_zero_left (b := I / (2 * π) * dilog (-exp u)) ?_ |>.trans (by ring)
  refine eq_zero_of_hasDerivAt_zero (G := fun u => sinhMoment 0 u + I / (2 * π) * dilog (-exp u))
    (fun v hv => ?_) (fun h hh => ?_) hu
  · have hd := (hasDerivAt_dilog_of_one_sub_mem_slitPlane (neg_ne_zero.2 (exp_ne_zero v))
      (by rw [sub_neg_eq_add]; exact one_add_exp_mem_slitPlane hv)).comp v
      (Complex.hasDerivAt_exp v).neg
    refine ((hasDerivAt_sinhMoment zero_le_one hv).add
      (hd.const_mul (I / (2 * π)))).congr_deriv ?_
    rw [sinhMoment_one hv, sub_neg_eq_add]
    have := exp_ne_zero v
    field_simp
    ring
  · have hz : Tendsto (fun r : ℝ => -exp ((r : ℂ) + h * I)) atBot (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa [norm_exp] using Real.tendsto_exp_atBot
    have hd : Tendsto (fun r : ℝ => dilog (-exp ((r : ℂ) + h * I))) atBot (𝓝 (dilog 0)) :=
      (differentiableAt_dilog (z := 0) (by simp)).continuousAt.tendsto.comp hz
    rw [show dilog 0 = 0 by simp [dilog]] at hd
    simpa using (tendsto_sinhMoment zero_le_two hh).add (hd.const_mul (I / (2 * π)))

/-- The difference `1 / sinh w - 1 / w` is at most `3 |w|` in the strip `|Im w| ≤ 1/2`. -/
theorem norm_inv_sinh_sub_inv_le {w : ℂ} (hw : w ≠ 0) (him : |w.im| ≤ 1 / 2) :
    ‖(sinh w)⁻¹ - w⁻¹‖ ≤ 3 * ‖w‖ := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  rcases le_total ‖w‖ 1 with h1 | h1
  · have b1 := exp_bound h1 (n := 3) (by norm_num)
    have b2 := exp_bound (x := -w) (by rwa [norm_neg]) (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, norm_neg] at b1 b2
    norm_num [Nat.factorial] at b1 b2
    have hs : ‖sinh w - w‖ ≤ 2 / 9 * ‖w‖ ^ 3 := by
      rw [show sinh w - w = ((exp w - (1 + w + w ^ 2 / 2)) -
        (exp (-w) - (1 + -w + w ^ 2 / 2))) / 2 by rw [sinh]; ring, norm_div, RCLike.norm_ofNat]
      have := norm_sub_le (exp w - (1 + w + w ^ 2 / 2)) (exp (-w) - (1 + -w + w ^ 2 / 2))
      linarith
    have h3 : ‖w‖ ^ 3 ≤ ‖w‖ := pow_le_of_le_one hn.le h1 three_ne_zero
    have hl : 7 / 9 * ‖w‖ ≤ ‖sinh w‖ := by
      have := norm_sub_norm_le w (sinh w)
      rw [norm_sub_rev] at this
      linarith
    have hsn : sinh w ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hl)
    rw [show (sinh w)⁻¹ - w⁻¹ = -((sinh w - w) / (sinh w * w)) by field_simp; ring, norm_neg,
      norm_div, norm_mul, div_le_iff₀ (by positivity)]
    nlinarith [hs, mul_le_mul_of_nonneg_right hl (mul_nonneg hn.le hn.le)]
  · have hre : (3 / 4 : ℝ) ≤ |w.re| := by
      have h2 : w.im * w.im ≤ 1 / 4 := by nlinarith [abs_mul_abs_self w.im, abs_nonneg w.im]
      have h3 : 1 ≤ w.re * w.re + w.im * w.im := by
        rw [← normSq_apply, normSq_eq_norm_sq]; nlinarith
      nlinarith [abs_mul_abs_self w.re, abs_nonneg w.re]
    have hl : 3 / 4 ≤ ‖sinh w‖ := by
      refine le_trans ?_ (StateIntegral.abs_sinh_re_le_norm_sinh w)
      rw [Real.abs_sinh]
      exact hre.trans (Real.self_le_sinh_iff.2 (abs_nonneg _))
    refine (norm_sub_le _ _).trans ?_
    rw [norm_inv, norm_inv]
    have i1 : ‖sinh w‖⁻¹ ≤ (3 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hl
    have i2 : ‖w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    norm_num at i1
    linarith

/-- On a closed left half strip `log Φ_b (u / 2πb) = S(u) / b ^ 2 + O(b ^ 2)`. -/
theorem exists_faddeevPhi_semiclassical {Y : ℝ} (hY : Y < π) :
    ∃ C : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ u : ℂ, u.re ≤ 0 → |u.im| ≤ Y →
      ∃ R : ℂ, ‖R‖ ≤ C * b ^ 2 ∧
        faddeevPhi b (u / (2 * π * b)) = exp (sinhMoment 0 u / b ^ 2 + R) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_moment_le
  have hδ : 0 < 1 - Y / π := sub_pos.2 (by rwa [div_lt_one Real.pi_pos])
  refine ⟨3 * K * ∫ t : ℝ, Real.exp (-(1 - Y / π) * |t|), fun b hb hb1 u hre him => ?_⟩
  have hb' : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
  set v : ℝ → ℂ := linePoint with hv
  set z : ℂ := u / (2 * π * b) with hz
  have hc : StateIntegral.IsPhiHeight b (b * (1 / 4)) := by
    refine ⟨by positivity, ?_, ?_⟩ <;> rw [abs_of_pos (by positivity : 0 < b * (1 / 4))]
    · nlinarith [Real.pi_gt_three, mul_le_mul hb1 hb1 hb.le zero_le_one]
    · rw [mul_div_assoc, mul_comm, div_mul_cancel₀ _ hb.ne']; linarith [Real.pi_gt_three]
  have hzim : |z.im| < (b + b⁻¹) / 2 := by
    rw [hz, show (2 : ℂ) * π * b = ((2 * π * b : ℝ) : ℂ) by push_cast; ring, div_ofReal_im,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π * b), div_lt_iff₀ (by positivity)]
    have : (b + b⁻¹) / 2 * (2 * π * b) = π * b ^ 2 + π := by field_simp
    rw [this]
    linarith [mul_pos Real.pi_pos (pow_pos hb 2)]
  set D : ℝ → ℂ := fun t => exp (-I * u * v t / π) * v t ^ 1 / (4 * v t ^ 2 * sinh (v t)) *
    ((sinh ((b ^ 2 : ℂ) * v t))⁻¹ - ((b ^ 2 : ℂ) * v t)⁻¹) with hD
  have hkey : ∀ t : ℝ, (b : ℂ) * StateIntegral.phiKernel b z ((b * t : ℝ) + (b * (1 / 4) : ℝ) * I) =
      exp (-I * u * v t / π) * v t ^ 0 / (4 * v t ^ 2 * sinh (v t)) / (b : ℂ) ^ 2 + D t := by
    intro t
    have hv0 : v t ≠ 0 := linePoint_ne_zero t
    have hw : ((b * t : ℝ) : ℂ) + (b * (1 / 4) : ℝ) * I = b * v t := by
      simp only [hv, linePoint]; push_cast; ring
    rw [hw, StateIntegral.phiKernel, hz, show -2 * I * (u / (2 * π * b)) * (b * v t) =
      -I * u * v t / π by field_simp, show (b : ℂ) * v t / b = v t by field_simp,
      show (b : ℂ) * (b * v t) = b ^ 2 * v t by ring]
    simp only [hD]
    generalize sinh ((b : ℂ) ^ 2 * v t) = σ
    generalize hτ : sinh (v t) = τ
    have hτ0 : τ ≠ 0 := hτ ▸ sinh_linePoint_ne_zero t
    field_simp
    ring
  have hDb : ∀ t, ‖D t‖ ≤ 3 * K * b ^ 2 * Real.exp (-(1 - Y / π) * |t|) := by
    intro t
    have hv0 : v t ≠ 0 := linePoint_ne_zero t
    have hs := norm_inv_sinh_sub_inv_le (w := (b ^ 2 : ℂ) * v t) (by simp [hb.ne', hv0]) (by
      simp only [hv, ← ofReal_pow, im_ofReal_mul, linePoint_im]
      rw [abs_of_nonneg (by positivity)]
      nlinarith)
    have hk : ‖exp (-I * u * v t / π) * v t ^ 2 / (4 * v t ^ 2 * sinh (v t))‖ ≤
        K * Real.exp (-(1 - Y / π) * |t|) := by
      refine (hK 2 le_rfl u t).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (Real.exp_pos _).le
        (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg hre (by positivity)))).trans ?_)
        hK0.le
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg (by gcongr)) (abs_nonneg t))
    calc ‖D t‖ ≤ ‖exp (-I * u * v t / π) * v t ^ 1 / (4 * v t ^ 2 * sinh (v t))‖ *
          (3 * ‖(b ^ 2 : ℂ) * v t‖) := by rw [hD, norm_mul]; gcongr
      _ = 3 * b ^ 2 * ‖exp (-I * u * v t / π) * v t ^ 2 / (4 * v t ^ 2 * sinh (v t))‖ := by
          simp only [norm_mul, norm_div, norm_pow, norm_real, Real.norm_of_nonneg hb.le]
          ring
      _ ≤ 3 * b ^ 2 * (K * Real.exp (-(1 - Y / π) * |t|)) := by gcongr
      _ = _ := by ring
  have hDint : Integrable D := by
    refine ((StateIntegral.integrable_exp_neg_mul_abs hδ).const_mul (3 * K * b ^ 2)).mono'
      (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall hDb)
    simp only [hD]
    refine (continuous_moment 1 u).mul (Continuous.sub ?_ ?_)
    · refine Continuous.inv₀ (by fun_prop) fun t => StateIntegral.sinh_ne_zero_of_abs_im_lt
        (by simp [hb.ne', hv, linePoint_ne_zero t]) ?_
      simp only [hv, ← ofReal_pow, im_ofReal_mul, linePoint_im]
      rw [abs_of_nonneg (by positivity)]
      nlinarith [Real.pi_gt_three]
    · exact Continuous.inv₀ (by fun_prop) fun t => by simp [hb.ne', hv, linePoint_ne_zero t]
  refine ⟨∫ t, D t, ?_, ?_⟩
  · refine (norm_integral_le_of_norm_le ((StateIntegral.integrable_exp_neg_mul_abs hδ).const_mul _)
      (Eventually.of_forall hDb)).trans (le_of_eq ?_)
    rw [integral_const_mul]; ring
  · rw [StateIntegral.faddeevPhi_eq_of_height hb hc (by positivity) hzim]
    congr 1
    have hcv := Measure.integral_comp_mul_left
      (fun t : ℝ => StateIntegral.phiKernel b z (t + (b * (1 / 4) : ℝ) * I)) b
    rw [abs_inv, abs_of_pos hb, real_smul] at hcv
    have e : (∫ t : ℝ, StateIntegral.phiKernel b z (t + (b * (1 / 4) : ℝ) * I)) =
        ∫ t : ℝ, (b : ℂ) * StateIntegral.phiKernel b z ((b * t : ℝ) + (b * (1 / 4) : ℝ) * I) := by
      rw [integral_const_mul, hcv, ← mul_assoc, ofReal_inv, mul_inv_cancel₀ hb', one_mul]
    rw [e, integral_congr_ae (Eventually.of_forall hkey), integral_add
      ((integrable_moment zero_le_two (him.trans_lt hY)).div_const _) hDint, integral_div,
      sinhMoment]

end AndersenKashaev
