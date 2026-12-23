/-
A cut-off function for a collar of variable width around the line `t = 0` of the plane.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.Analysis.SmoothWave

/-!
# The cut-off function of a collar of variable width

For a positive smooth function `ε` on the line, `LineGerm.cutoff ε` is a smooth function on the
plane `ℝ × ℝ` with values in `[0, 1]` that is `1` on the collar `|t| ≤ ε s / 2` of the line
`t = 0`, vanishes where `ε s ≤ |t|` and does not increase with `|t|`.  Its partial derivatives
are bounded in terms of `ε` and the derivative of `ε`.

## Main definitions and results

* `LineGerm.step`: a smooth non-increasing function that is `1` up to `1 / 2` and `0` from `1`
  on.
* `LineGerm.cutoff ε`: the cut-off function `(s, t) ↦ step ((t / ε s) ^ 2)`.
* `LineGerm.hasDerivAt_cutoff_fst`, `LineGerm.hasDerivAt_cutoff_snd`: its partial derivatives.
* `LineGerm.abs_cutoffFst_le`, `LineGerm.abs_cutoffSnd_le`, `LineGerm.mul_cutoffSnd_nonpos`:
  bounds for them.
-/

open scoped ContDiff Topology
open Set

namespace LineGerm

/-- A smooth step: equal to `1` up to `1 / 2`, to `0` from `1` on, and non-increasing. -/
noncomputable def step (u : ℝ) : ℝ :=
  Real.smoothTransition (2 * (1 - u))

/-- The step is smooth. -/
theorem contDiff_step : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The step is nonnegative. -/
theorem step_nonneg (u : ℝ) : 0 ≤ step u :=
  Real.smoothTransition.nonneg _

/-- The step is at most `1`. -/
theorem step_le_one (u : ℝ) : step u ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The step is `1` up to `1 / 2`. -/
theorem step_of_le_half {u : ℝ} (h : u ≤ 1 / 2) : step u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The step vanishes from `1` on. -/
theorem step_of_one_le {u : ℝ} (h : 1 ≤ u) : step u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The derivative of the step. -/
theorem hasDerivAt_step (u : ℝ) :
    HasDerivAt step (deriv Real.smoothTransition (2 * (1 - u)) * -2) u := by
  have h1 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (2 * (1 - u)))
      (2 * (1 - u)) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h2 : HasDerivAt (fun u : ℝ => 2 * (1 - u)) (-2) u := by
    have := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).const_mul 2
    simpa using this
  exact h1.comp u h2

/-- The derivative of the step is not positive. -/
theorem deriv_step_nonpos (u : ℝ) : deriv step u ≤ 0 := by
  rw [(hasDerivAt_step u).deriv]
  nlinarith [Real.deriv_smoothTransition_nonneg (2 * (1 - u))]

/-- The derivative of the step is at least `-4`. -/
theorem neg_four_le_deriv_step (u : ℝ) : -4 ≤ deriv step u := by
  rw [(hasDerivAt_step u).deriv]
  nlinarith [Real.deriv_smoothTransition_le_two (2 * (1 - u))]

/-- The derivative of the step vanishes from `1` on. -/
theorem deriv_step_of_one_le {u : ℝ} (h : 1 ≤ u) : deriv step u = 0 := by
  rw [(hasDerivAt_step u).deriv, Real.deriv_smoothTransition_of_nonpos (by linarith), zero_mul]

/-- The cut-off function of the collar of width `ε` around the line `t = 0` of the plane: it is
`1` where `|t| ≤ ε s / 2` and `0` where `ε s ≤ |t|`. -/
noncomputable def cutoff (ε : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  step ((p.2 / ε p.1) ^ 2)

variable {ε : ℝ → ℝ}

/-- The cut-off function is smooth. -/
theorem contDiff_cutoff (hε : ContDiff ℝ ∞ ε) (hpos : ∀ s, 0 < ε s) :
    ContDiff ℝ ∞ (cutoff ε) :=
  contDiff_step.comp
    ((contDiff_snd.div (hε.comp contDiff_fst) fun p => (hpos p.1).ne').pow 2)

/-- The cut-off function is nonnegative. -/
theorem cutoff_nonneg (ε : ℝ → ℝ) (p : ℝ × ℝ) : 0 ≤ cutoff ε p :=
  step_nonneg _

/-- The cut-off function is at most `1`. -/
theorem cutoff_le_one (ε : ℝ → ℝ) (p : ℝ × ℝ) : cutoff ε p ≤ 1 :=
  step_le_one _

/-- The cut-off function is `1` on the collar of half the width. -/
theorem cutoff_of_abs_le (hpos : ∀ s, 0 < ε s) {p : ℝ × ℝ} (h : |p.2| ≤ ε p.1 / 2) :
    cutoff ε p = 1 := by
  apply step_of_le_half
  have h1 : |p.2 / ε p.1| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (hpos _), div_le_iff₀ (hpos _)]
    linarith
  have h2 : (p.2 / ε p.1) ^ 2 ≤ (1 / 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  linarith

/-- The cut-off function vanishes outside the collar. -/
theorem cutoff_of_le_abs (hpos : ∀ s, 0 < ε s) {p : ℝ × ℝ} (h : ε p.1 ≤ |p.2|) :
    cutoff ε p = 0 := by
  apply step_of_one_le
  have h1 : 1 ≤ |p.2 / ε p.1| := by
    rw [abs_div, abs_of_pos (hpos _), le_div_iff₀ (hpos _)]
    linarith
  rw [← sq_abs]
  exact one_le_pow₀ h1

/-- The partial derivative of the cut-off function in `t`. -/
noncomputable def cutoffSnd (ε : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv step ((p.2 / ε p.1) ^ 2) * (2 * p.2 / ε p.1 ^ 2)

/-- The partial derivative of the cut-off function in `s`. -/
noncomputable def cutoffFst (ε : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv step ((p.2 / ε p.1) ^ 2) * (-(2 * p.2 ^ 2 * deriv ε p.1) / ε p.1 ^ 3)

/-- The derivative of the cut-off function along a vertical line. -/
theorem hasDerivAt_cutoff_snd (hpos : ∀ s, 0 < ε s) (s t : ℝ) :
    HasDerivAt (fun t' => cutoff ε (s, t')) (cutoffSnd ε (s, t)) t := by
  have h1 : HasDerivAt (fun t' : ℝ => (t' / ε s) ^ 2) (2 * t / ε s ^ 2) t := by
    have h : HasDerivAt (fun t' : ℝ => (t' / ε s) ^ 2) _ t :=
      ((hasDerivAt_id' t).div_const (ε s)).fun_pow 2
    refine h.congr_deriv ?_
    have := (hpos s).ne'
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
  exact ((contDiff_step.differentiable (by simp)) _).hasDerivAt.comp t h1

/-- The derivative of the cut-off function along a horizontal line. -/
theorem hasDerivAt_cutoff_fst (hε : ContDiff ℝ ∞ ε) (hpos : ∀ s, 0 < ε s) (s t : ℝ) :
    HasDerivAt (fun s' => cutoff ε (s', t)) (cutoffFst ε (s, t)) s := by
  have hεd : HasDerivAt ε (deriv ε s) s := ((hε.differentiable (by simp)) s).hasDerivAt
  have h1 : HasDerivAt (fun s' : ℝ => (t / ε s') ^ 2) (-(2 * t ^ 2 * deriv ε s) / ε s ^ 3) s := by
    have h : HasDerivAt (fun s' : ℝ => (t / ε s') ^ 2) _ s :=
      ((hasDerivAt_const s t).fun_div hεd (hpos s).ne').fun_pow 2
    refine h.congr_deriv ?_
    have := (hpos s).ne'
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp
    ring
  exact ((contDiff_step.differentiable (by simp)) _).hasDerivAt.comp s h1

/-- The partial derivatives of the cut-off function vanish outside the collar. -/
theorem deriv_step_eq_zero_of_le_abs (hpos : ∀ s, 0 < ε s) {p : ℝ × ℝ} (h : ε p.1 ≤ |p.2|) :
    deriv step ((p.2 / ε p.1) ^ 2) = 0 := by
  apply deriv_step_of_one_le
  have h1 : 1 ≤ |p.2 / ε p.1| := by
    rw [abs_div, abs_of_pos (hpos _), le_div_iff₀ (hpos _)]
    linarith
  rw [← sq_abs]
  exact one_le_pow₀ h1

/-- The product of `t` and the `t`-derivative of the cut-off function is not positive: the
cut-off function does not increase with `|t|`. -/
theorem mul_cutoffSnd_nonpos (hpos : ∀ s, 0 < ε s) (p : ℝ × ℝ) : p.2 * cutoffSnd ε p ≤ 0 := by
  have h1 : p.2 * cutoffSnd ε p = deriv step ((p.2 / ε p.1) ^ 2) * (2 * (p.2 / ε p.1) ^ 2) := by
    simp only [cutoffSnd]
    have := (hpos p.1).ne'
    field_simp
  rw [h1]
  exact mul_nonpos_of_nonpos_of_nonneg (deriv_step_nonpos _) (by positivity)

/-- The `t`-derivative of the cut-off function is at most `8 / ε`. -/
theorem abs_cutoffSnd_le (hpos : ∀ s, 0 < ε s) (p : ℝ × ℝ) : |cutoffSnd ε p| ≤ 8 / ε p.1 := by
  have hε0 := hpos p.1
  rcases le_or_gt (ε p.1) |p.2| with h | h
  · simp only [cutoffSnd]
    rw [deriv_step_eq_zero_of_le_abs hpos h, zero_mul, abs_zero]
    positivity
  · simp only [cutoffSnd]
    rw [abs_mul]
    have h1 : |deriv step ((p.2 / ε p.1) ^ 2)| ≤ 4 :=
      abs_le.2 ⟨neg_four_le_deriv_step _, (deriv_step_nonpos _).trans (by norm_num)⟩
    have h2 : |2 * p.2 / ε p.1 ^ 2| ≤ 2 / ε p.1 := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ε p.1 ^ 2),
        abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_div_iff₀ (by positivity) hε0]
      nlinarith [abs_nonneg p.2]
    calc |deriv step ((p.2 / ε p.1) ^ 2)| * |2 * p.2 / ε p.1 ^ 2|
        ≤ 4 * (2 / ε p.1) := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
      _ = 8 / ε p.1 := by ring

/-- The `s`-derivative of the cut-off function is at most `8 |ε'| / ε`. -/
theorem abs_cutoffFst_le (hpos : ∀ s, 0 < ε s) (p : ℝ × ℝ) :
    |cutoffFst ε p| ≤ 8 * |deriv ε p.1| / ε p.1 := by
  have hε0 := hpos p.1
  rcases le_or_gt (ε p.1) |p.2| with h | h
  · simp only [cutoffFst]
    rw [deriv_step_eq_zero_of_le_abs hpos h, zero_mul, abs_zero]
    positivity
  · simp only [cutoffFst]
    rw [abs_mul]
    have h1 : |deriv step ((p.2 / ε p.1) ^ 2)| ≤ 4 :=
      abs_le.2 ⟨neg_four_le_deriv_step _, (deriv_step_nonpos _).trans (by norm_num)⟩
    have h3 : p.2 ^ 2 ≤ ε p.1 ^ 2 := by
      rw [← sq_abs p.2]
      exact pow_le_pow_left₀ (abs_nonneg _) h.le 2
    have h2 : |-(2 * p.2 ^ 2 * deriv ε p.1) / ε p.1 ^ 3| ≤ 2 * |deriv ε p.1| / ε p.1 := by
      rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ε p.1 ^ 3),
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg p.2),
        div_le_div_iff₀ (by positivity) hε0]
      have h4 : 0 ≤ |deriv ε p.1| := abs_nonneg _
      have h5 : 2 * p.2 ^ 2 * |deriv ε p.1| * ε p.1 ≤ 2 * ε p.1 ^ 2 * |deriv ε p.1| * ε p.1 := by
        gcongr
      calc 2 * p.2 ^ 2 * |deriv ε p.1| * ε p.1 ≤ 2 * ε p.1 ^ 2 * |deriv ε p.1| * ε p.1 := h5
        _ = 2 * |deriv ε p.1| * ε p.1 ^ 3 := by ring
    calc |deriv step ((p.2 / ε p.1) ^ 2)| * |-(2 * p.2 ^ 2 * deriv ε p.1) / ε p.1 ^ 3|
        ≤ 4 * (2 * |deriv ε p.1| / ε p.1) := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
      _ = 8 * |deriv ε p.1| / ε p.1 := by ring

/-- The cut-off function vanishes identically near a point outside the closed collar, so its
`s`-derivative vanishes there. -/
theorem cutoffFst_of_le_abs (hpos : ∀ s, 0 < ε s) {p : ℝ × ℝ} (h : ε p.1 ≤ |p.2|) :
    cutoffFst ε p = 0 := by
  simp only [cutoffFst]
  rw [deriv_step_eq_zero_of_le_abs hpos h, zero_mul]

/-- The `t`-derivative of the cut-off function vanishes outside the collar. -/
theorem cutoffSnd_of_le_abs (hpos : ∀ s, 0 < ε s) {p : ℝ × ℝ} (h : ε p.1 ≤ |p.2|) :
    cutoffSnd ε p = 0 := by
  simp only [cutoffSnd]
  rw [deriv_step_eq_zero_of_le_abs hpos h, zero_mul]

end LineGerm
