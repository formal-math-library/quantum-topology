import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The product `∏ (1 - exp (-(w + j τ)))` near `τ = 0`

For `Re w > 0` and `Re τ > 0` the logarithm of the infinite product
`∏ j ≥ 0, (1 - exp (-(w + j τ)))` is a Lambert series.  For `τ = θ / N` with `θ` fixed and `N → ∞`
it is close to `-N / θ` times the dilogarithm of `exp (-w)` plus half the logarithm of
`1 - exp (-w)`.

## Main definitions

* `ComplementaryLemmas.FigureEight.expDilog w`: the dilogarithm of `exp (-w)`.
* `ComplementaryLemmas.FigureEight.logPochhammer τ w`: the logarithm of the product.

## Main results

* `ComplementaryLemmas.FigureEight.hasDerivAt_expDilog`: the derivative of the dilogarithm.
* `ComplementaryLemmas.FigureEight.exp_logPochhammer_eq_mul`: the first factor of the product.
* `ComplementaryLemmas.FigureEight.tendstoUniformlyOn_logPochhammer`: the logarithm near `τ = 0`.
-/

noncomputable section

open Complex Filter Topology Set

namespace ComplementaryLemmas.FigureEight

/-- The dilogarithm `∑ m ≥ 1, exp (-m w) / m ^ 2` of `exp (-w)`, for `Re w ≥ 0`. -/
def expDilog (w : ℂ) : ℂ := ∑' m : ℕ, exp (-(((m : ℂ) + 1) * w)) / ((m : ℂ) + 1) ^ 2

/-- The logarithm of the product `∏ j ≥ 0, (1 - exp (-(w + j τ)))`, for `Re w > 0` and
`Re τ > 0`, as a Lambert series. -/
def logPochhammer (τ w : ℂ) : ℂ :=
  -∑' m : ℕ, exp (-(((m : ℂ) + 1) * w)) / (((m : ℂ) + 1) * (1 - exp (-(((m : ℂ) + 1) * τ))))

theorem natCast_add_one_ne_zero (m : ℕ) : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m

theorem norm_natCast_add_one (m : ℕ) : ‖(m : ℂ) + 1‖ = m + 1 := by
  rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]

theorem norm_exp_neg_mul (m : ℕ) (w : ℂ) :
    ‖exp (-(((m : ℂ) + 1) * w))‖ = Real.exp (-((m + 1) * w.re)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

theorem summable_exp_neg_mul {δ : ℝ} (hδ : 0 < δ) :
    Summable fun m : ℕ => Real.exp (-((m + 1) * δ)) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul 0 hδ)
  refine h.congr fun m => ?_
  push_cast
  ring_nf

theorem norm_expDilog_term_le (m : ℕ) {δ : ℝ} {w : ℂ} (hw : δ ≤ w.re) :
    ‖exp (-(((m : ℂ) + 1) * w)) / ((m : ℂ) + 1) ^ 2‖ ≤ Real.exp (-((m + 1) * δ)) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [norm_div, norm_pow, norm_natCast_add_one, norm_exp_neg_mul]
  exact (div_le_self (Real.exp_nonneg _) (one_le_pow₀ (by linarith))).trans
    (Real.exp_le_exp.2 (by nlinarith))

theorem isOpen_rightHalfPlane (δ : ℝ) : IsOpen {w : ℂ | δ < w.re} :=
  isOpen_lt continuous_const continuous_re

theorem norm_exp_neg_lt_one {w : ℂ} (hw : 0 < w.re) : ‖exp (-w)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff, neg_re]
  linarith

/-- The logarithmic series. -/
theorem hasSum_neg_log_one_sub_exp {w : ℂ} (hw : 0 < w.re) :
    HasSum (fun m : ℕ => exp (-(((m : ℂ) + 1) * w)) / ((m : ℂ) + 1)) (-log (1 - exp (-w))) := by
  have h := (hasSum_nat_add_iff' 1).2 (hasSum_taylorSeries_neg_log (norm_exp_neg_lt_one hw))
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, div_zero, sub_zero] at h
  refine (congrArg (HasSum · _) (funext fun m => ?_)).mpr h
  rw [← Complex.exp_nat_mul, Nat.cast_succ, mul_neg]

theorem hasDerivAt_expDilog {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt expDilog (log (1 - exp (-w))) w := by
  have hU := isOpen_rightHalfPlane (w.re / 2)
  have hwU : w ∈ {w' : ℂ | w.re / 2 < w'.re} := by
    show w.re / 2 < w.re
    linarith
  have hs := summable_exp_neg_mul (half_pos hw)
  have hd : ∀ m : ℕ, DifferentiableOn ℂ
      (fun w : ℂ => exp (-(((m : ℂ) + 1) * w)) / ((m : ℂ) + 1) ^ 2) {w' : ℂ | w.re / 2 < w'.re} :=
    fun m => by fun_prop
  have hb : ∀ (m : ℕ) (w' : ℂ), w' ∈ {w' : ℂ | w.re / 2 < w'.re} →
      ‖exp (-(((m : ℂ) + 1) * w')) / ((m : ℂ) + 1) ^ 2‖ ≤ Real.exp (-((m + 1) * (w.re / 2))) :=
    fun m w' hw' => norm_expDilog_term_le m (le_of_lt hw')
  have h1 := differentiableOn_tsum_of_summable_norm hs hd hU hb
  have h2 := hasSum_deriv_of_summable_norm hs hd hU hb hwU
  refine (h1.differentiableAt (hU.mem_nhds hwU)).hasDerivAt.congr_deriv ?_
  refine h2.unique ?_
  rw [← neg_neg (log _)]
  refine (congrArg (HasSum · _) (funext fun m => ?_)).mpr (hasSum_neg_log_one_sub_exp hw).neg
  have h4 : HasDerivAt (fun w : ℂ => exp (-(((m : ℂ) + 1) * w)) / ((m : ℂ) + 1) ^ 2)
      (exp (-(((m : ℂ) + 1) * w)) * -(((m : ℂ) + 1) * 1) / ((m : ℂ) + 1) ^ 2) w :=
    (((hasDerivAt_id w).const_mul ((m : ℂ) + 1)).neg.cexp).div_const _
  have := natCast_add_one_ne_zero m
  rw [h4.deriv]
  field_simp

theorem hasSum_expDilog {w : ℂ} (hw : 0 < w.re) :
    HasSum (fun m : ℕ => exp (-(((m : ℂ) + 1) * w)) / ((m : ℂ) + 1) ^ 2) (expDilog w) :=
  (Summable.of_norm_bounded (summable_exp_neg_mul hw) fun m =>
    norm_expDilog_term_le m le_rfl).hasSum

/-- The dilogarithm is continuous up to the imaginary axis. -/
theorem continuousOn_expDilog : ContinuousOn expDilog {w | 0 ≤ w.re} := by
  have hs : Summable fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2 := by
    simpa using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine continuousOn_tsum (fun m => by fun_prop) hs fun m w hw => ?_
  rw [norm_div, norm_pow, norm_natCast_add_one, norm_exp_neg_mul]
  refine div_le_div_of_nonneg_right (Real.exp_le_one_iff.2 ?_) (by positivity)
  have : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have hw' : 0 ≤ w.re := hw
  nlinarith

/-- The distance of `exp (-(m τ))` from `1`. -/
theorem le_norm_one_sub_exp {τ : ℂ} (hτ : 0 < τ.re) (m : ℕ) :
    1 - Real.exp (-τ.re) ≤ ‖1 - exp (-(((m : ℂ) + 1) * τ))‖ := by
  have h1 := norm_sub_norm_le 1 (exp (-(((m : ℂ) + 1) * τ)))
  rw [norm_one, norm_exp_neg_mul] at h1
  refine le_trans (sub_le_sub_left (Real.exp_le_exp.2 ?_) 1) h1
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

theorem one_sub_exp_neg_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - Real.exp (-t) := by
  have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)
  linarith

theorem one_sub_exp_ne_zero {τ : ℂ} (hτ : 0 < τ.re) (m : ℕ) :
    1 - exp (-(((m : ℂ) + 1) * τ)) ≠ 0 := fun h => by
  have h1 := le_norm_one_sub_exp hτ m
  rw [h, norm_zero] at h1
  linarith [one_sub_exp_neg_pos hτ]

theorem norm_logPochhammer_term_le {τ : ℂ} (hτ : 0 < τ.re) (m : ℕ) {δ : ℝ} {w : ℂ}
    (hw : δ ≤ w.re) :
    ‖exp (-(((m : ℂ) + 1) * w)) / (((m : ℂ) + 1) * (1 - exp (-(((m : ℂ) + 1) * τ))))‖ ≤
      (1 - Real.exp (-τ.re))⁻¹ * Real.exp (-((m + 1) * δ)) := by
  have h0 := one_sub_exp_neg_pos hτ
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [norm_div, norm_mul, norm_natCast_add_one, norm_exp_neg_mul, div_eq_inv_mul]
  refine mul_le_mul (inv_anti₀ h0 ?_) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_nonneg _)
    (by positivity)
  have h1 := le_norm_one_sub_exp hτ m
  nlinarith

theorem hasSum_logPochhammer {τ w : ℂ} (hτ : 0 < τ.re) (hw : 0 < w.re) :
    HasSum (fun m : ℕ =>
      exp (-(((m : ℂ) + 1) * w)) / (((m : ℂ) + 1) * (1 - exp (-(((m : ℂ) + 1) * τ)))))
        (-logPochhammer τ w) := by
  rw [logPochhammer, neg_neg]
  exact (Summable.of_norm_bounded ((summable_exp_neg_mul hw).mul_left _) fun m =>
    norm_logPochhammer_term_le hτ m le_rfl).hasSum

theorem differentiableOn_logPochhammer {τ : ℂ} (hτ : 0 < τ.re) :
    DifferentiableOn ℂ (logPochhammer τ) {w | 0 < w.re} := fun w (hw : 0 < w.re) => by
  have hwU : w ∈ {w' : ℂ | w.re / 2 < w'.re} := by
    show w.re / 2 < w.re
    linarith
  exact ((differentiableOn_tsum_of_summable_norm ((summable_exp_neg_mul (half_pos hw)).mul_left _)
    (fun m => by fun_prop) (isOpen_rightHalfPlane (w.re / 2)) fun m w' hw' =>
      norm_logPochhammer_term_le hτ m (le_of_lt hw')).neg.differentiableAt
        ((isOpen_rightHalfPlane (w.re / 2)).mem_nhds hwU)).differentiableWithinAt

/-- The first factor of the product. -/
theorem logPochhammer_eq_add {τ w : ℂ} (hτ : 0 < τ.re) (hw : 0 < w.re) :
    logPochhammer τ w = logPochhammer τ (w + τ) + log (1 - exp (-w)) := by
  have hw' : 0 < (w + τ).re := by rw [add_re]; linarith
  have h1 := (hasSum_logPochhammer hτ hw).sub (hasSum_logPochhammer hτ hw')
  have h2 : (fun m : ℕ => exp (-(((m : ℂ) + 1) * w)) /
        (((m : ℂ) + 1) * (1 - exp (-(((m : ℂ) + 1) * τ)))) -
      exp (-(((m : ℂ) + 1) * (w + τ))) / (((m : ℂ) + 1) * (1 - exp (-(((m : ℂ) + 1) * τ))))) =
      fun m : ℕ => exp (-(((m : ℂ) + 1) * w)) / ((m : ℂ) + 1) := by
    funext m
    have h3 := one_sub_exp_ne_zero hτ m
    have h4 := natCast_add_one_ne_zero m
    rw [mul_add, neg_add, exp_add, ← sub_div]
    field_simp
  rw [h2] at h1
  linear_combination -h1.unique (hasSum_neg_log_one_sub_exp hw)

theorem exp_logPochhammer_eq_mul {τ w : ℂ} (hτ : 0 < τ.re) (hw : 0 < w.re) :
    exp (logPochhammer τ w) = (1 - exp (-w)) * exp (logPochhammer τ (w + τ)) := by
  rw [logPochhammer_eq_add hτ hw, exp_add, exp_log, mul_comm]
  intro h
  have h1 := norm_exp_neg_lt_one hw
  rw [← sub_eq_zero.1 h, norm_one] at h1
  exact lt_irrefl _ h1

/-- The difference of `1 / (1 - exp (-x))` from `1 / x + 1 / 2` in a sector. -/
theorem exists_norm_inv_sub_le {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, ∀ x : ℂ, 0 < x.re → ‖x‖ ≤ c * x.re →
    ‖(1 - exp (-x))⁻¹ - x⁻¹ - 1 / 2‖ ≤ C * ‖x‖ := by
  set κ := 1 - Real.exp (-(1 / (2 * c))) with hκ
  have h0 : 0 < κ := one_sub_exp_neg_pos (by positivity)
  refine ⟨2 / κ + 7, fun x hx hxc => ?_⟩
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  rcases le_or_gt ‖x‖ (1 / 2) with h | h
  · -- near the origin
    set r := exp (-x) - (1 - x + x ^ 2 / 2) with hr
    have h1 : ‖r‖ ≤ 2 / 9 * ‖x‖ ^ 3 := by
      have h2 := exp_bound (x := -x) (by rw [norm_neg]; linarith) (n := 3) (by norm_num)
      rw [norm_neg] at h2
      refine le_trans (le_of_eq ?_) (h2.trans_eq ?_)
      · rw [hr, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        simp [Nat.factorial]
        ring_nf
      · norm_num [Nat.factorial]
        ring
    have h3 : ‖x‖ / 2 ≤ ‖1 - exp (-x)‖ := by
      have h4 : 1 - exp (-x) = x - (x ^ 2 / 2 + r) := by
        rw [hr]
        ring
      have h5 := norm_sub_norm_le x (x ^ 2 / 2 + r)
      have h6 := norm_add_le (x ^ 2 / 2) r
      rw [norm_div, norm_pow, Complex.norm_two] at h6
      rw [h4]
      nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg ‖x‖), mul_le_mul_of_nonneg_left h hn.le]
    have hd : 1 - exp (-x) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h3)
    have h7 : (1 - exp (-x))⁻¹ - x⁻¹ - 1 / 2 =
        (x ^ 3 / 2 + (2 + x) * r) / (2 * x * (1 - exp (-x))) := by
      rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hx0) hd)]
      field_simp
      rw [hr]
      ring
    have h8 : ‖x ^ 3 / 2 + (2 + x) * r‖ ≤ 2 * ‖x‖ ^ 3 := by
      have h9 := norm_add_le (x ^ 3 / 2) ((2 + x) * r)
      have h10 := norm_add_le 2 x
      rw [norm_div, norm_pow, Complex.norm_two, norm_mul] at h9
      rw [Complex.norm_two] at h10
      have h11 := mul_le_mul (h10.trans (by linarith : 2 + ‖x‖ ≤ 5 / 2)) h1 (norm_nonneg r)
        (by norm_num)
      linarith [pow_pos hn 3]
    rw [h7, norm_div, norm_mul, norm_mul, Complex.norm_two, div_le_iff₀ (by positivity)]
    have : 0 < 2 / κ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖x‖), pow_pos hn 3]
  · -- away from the origin
    have h1 : κ ≤ ‖1 - exp (-x)‖ := by
      have h2 := norm_sub_norm_le 1 (exp (-x))
      rw [norm_one, Complex.norm_exp, neg_re] at h2
      refine le_trans (sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg ?_)) 1) h2
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h3 : ‖(1 - exp (-x))⁻¹‖ ≤ κ⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ h0 h1
    have h4 : ‖x⁻¹‖ ≤ 2 := by
      rw [norm_inv, inv_le_comm₀ hn two_pos]
      linarith
    refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    have h5 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    have h6 : κ⁻¹ ≤ 2 / κ * ‖x‖ := by
      rw [div_mul_eq_mul_div, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (by linarith) h0.le
    rw [h5]
    linarith

/-- **The logarithm of the product near `τ = 0`.** -/
theorem tendstoUniformlyOn_logPochhammer {θ : ℂ} (hθ : 0 < θ.re) {Z : Set ℂ} (hZ : IsCompact Z)
    (hZ' : Z ⊆ {w | 0 < w.re}) :
    TendstoUniformlyOn (fun (N : ℕ) w => logPochhammer (θ / N) w - N * -(expDilog w / θ))
      (fun w => log (1 - exp (-w)) / 2) atTop Z := by
  obtain rfl | hne := Z.eq_empty_or_nonempty
  · exact tendstoUniformlyOn_empty
  obtain ⟨w₀, hw₀, hmin⟩ := hZ.exists_isMinOn hne continuous_re.continuousOn
  have hδ : 0 < w₀.re := hZ' hw₀
  have hθ0 : θ ≠ 0 := fun h => by simp [h] at hθ
  have hθn : 0 < ‖θ‖ := norm_pos_iff.2 hθ0
  obtain ⟨C, hC⟩ := exists_norm_inv_sub_le (div_pos hθn hθ)
  set M := ∑' m : ℕ, Real.exp (-((m + 1) * w₀.re)) with hM
  have hlim : Tendsto (fun N : ℕ => C * ‖θ‖ * M / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [hlim.eventually_lt_const hε, eventually_gt_atTop 0] with N hNε hN w hw
  refine lt_of_le_of_lt ?_ hNε
  have hw0 : 0 < w.re := hZ' hw
  have hwδ : w₀.re ≤ w.re := hmin hw
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hτ : 0 < (θ / N).re := by
    rw [div_natCast_re]
    exact div_pos hθ hNr
  have h1 := ((hasSum_logPochhammer hτ hw0).sub
    ((hasSum_expDilog hw0).mul_left (N / θ))).sub ((hasSum_neg_log_one_sub_exp hw0).div_const 2)
  have h2 := (summable_exp_neg_mul hδ).hasSum.mul_left (C * ‖θ‖ / N)
  have h3 := h1.norm_le_of_bounded h2 fun m => ?_
  · rw [dist_eq_norm]
    refine (le_of_eq ?_).trans (h3.trans_eq ?_)
    · congr 1
      field_simp
      ring
    · ring
  · set x := ((m : ℂ) + 1) * (θ / N) with hx
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm0 := natCast_add_one_ne_zero m
    have hxre : x.re = (m + 1) * (θ / N).re := by simp [hx, mul_re]
    have hxn : ‖x‖ = (m + 1) * (‖θ‖ / N) := by
      rw [hx, norm_mul, norm_natCast_add_one, norm_div, Complex.norm_natCast]
    have h5 := hC x (hxre ▸ mul_pos hm hτ) (by
      rw [hxn, hxre, div_natCast_re]
      apply le_of_eq
      field_simp)
    have h6 : exp (-(((m : ℂ) + 1) * w)) / (((m : ℂ) + 1) * (1 - exp (-x))) -
        N / θ * (exp (-(((m : ℂ) + 1) * w)) / ((m : ℂ) + 1) ^ 2) -
          exp (-(((m : ℂ) + 1) * w)) / ((m : ℂ) + 1) / 2 =
        exp (-(((m : ℂ) + 1) * w)) / ((m : ℂ) + 1) * ((1 - exp (-x))⁻¹ - x⁻¹ - 1 / 2) := by
      have h7 : N / θ * (exp (-(((m : ℂ) + 1) * w)) / ((m : ℂ) + 1) ^ 2) =
          exp (-(((m : ℂ) + 1) * w)) / ((m : ℂ) + 1) * x⁻¹ := by
        rw [hx]
        field_simp
      rw [h7, div_mul_eq_div_div]
      ring
    rw [h6, norm_mul, norm_div, norm_natCast_add_one, norm_exp_neg_mul]
    refine (mul_le_mul (div_le_div_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_left hwδ hm.le))) hm.le) h5 (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [hxn]
    field_simp

end ComplementaryLemmas.FigureEight
