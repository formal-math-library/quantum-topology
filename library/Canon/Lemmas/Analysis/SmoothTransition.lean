import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The smooth transition function

Further properties of Mathlib's smooth transition function `Real.smoothTransition`: symmetry about
the midpoint, strict monotonicity on `[0, 1]`, and its slope at the midpoint. They are used to
build explicit smooth curves that are straight near their end points.
-/

open Real

/-- On the positive half-line the glue function `expNegInvGlue` is strictly increasing. -/
theorem expNegInvGlue_lt_of_pos_of_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    expNegInvGlue x < expNegInvGlue y := by
  have hy : 0 < y := hx.trans hxy
  simp only [expNegInvGlue, not_le.2 hx, not_le.2 hy, if_false]
  apply Real.exp_lt_exp.2
  have := (inv_lt_inv₀ hy hx).2 hxy
  linarith

/-- At a positive point `x` the glue function `expNegInvGlue` has derivative
`expNegInvGlue x / x ^ 2`. -/
theorem expNegInvGlue_hasDerivAt_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt expNegInvGlue (expNegInvGlue x * (x ^ 2)⁻¹) x := by
  have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
    have := ((hasDerivAt_inv hx.ne').neg).exp
    simpa using this
  have h2 : expNegInvGlue x = Real.exp (-x⁻¹) := by simp [expNegInvGlue, not_le.2 hx]
  rw [h2]
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  simp [expNegInvGlue, not_le.2 hy]

/-- The smooth transition is symmetric about the point `(1/2, 1/2)` of its graph. -/
theorem Real.smoothTransition_one_sub (x : ℝ) :
    smoothTransition (1 - x) = 1 - smoothTransition x := by
  have h := smoothTransition.pos_denom x
  simp only [smoothTransition, sub_sub_cancel]
  rw [eq_sub_iff_add_eq, add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div,
    add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), div_self h.ne']

/-- The smooth transition takes the value `1/2` at the midpoint. -/
theorem Real.smoothTransition_half : smoothTransition (1 / 2) = 1 / 2 := by
  have h := Real.smoothTransition_one_sub (1 / 2)
  norm_num at h
  linarith

/-- The smooth transition is strictly increasing on `[0, 1]`. -/
theorem Real.smoothTransition_lt_of_lt {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) (hxy : x < y) :
    smoothTransition x < smoothTransition y := by
  have dx := smoothTransition.pos_denom x
  have dy := smoothTransition.pos_denom y
  simp only [smoothTransition]
  rw [div_lt_div_iff₀ dx dy]
  have h1 : expNegInvGlue x ≤ expNegInvGlue y := expNegInvGlue.monotone hxy.le
  have h2 : expNegInvGlue (1 - y) ≤ expNegInvGlue (1 - x) := expNegInvGlue.monotone (by linarith)
  have n1 := expNegInvGlue.nonneg x
  have n2 := expNegInvGlue.nonneg (1 - y)
  rcases hx.eq_or_lt with rfl | hx'
  · have : 0 < expNegInvGlue y := expNegInvGlue.pos_of_pos hxy
    have : 0 < expNegInvGlue (1 - 0) := expNegInvGlue.pos_of_pos (by norm_num)
    simp only [expNegInvGlue.zero, zero_mul, zero_add]
    positivity
  · have h1' : expNegInvGlue x < expNegInvGlue y := expNegInvGlue_lt_of_pos_of_lt hx' hxy
    have px : 0 < expNegInvGlue x := expNegInvGlue.pos_of_pos hx'
    have p1x : 0 < expNegInvGlue (1 - x) := expNegInvGlue.pos_of_pos (by linarith)
    nlinarith [mul_le_mul h1 h2 n2 (px.le.trans h1), mul_pos px p1x]

/-- Left of the midpoint the smooth transition is below `1/2`. -/
theorem Real.smoothTransition_lt_half {x : ℝ} (hx : x < 1 / 2) : smoothTransition x < 1 / 2 := by
  rcases le_or_gt x 0 with h | h
  · rw [smoothTransition.zero_of_nonpos h]; norm_num
  · rw [← Real.smoothTransition_half]
    exact Real.smoothTransition_lt_of_lt h.le (by norm_num) hx

/-- Right of the midpoint the smooth transition is above `1/2`. -/
theorem Real.half_lt_smoothTransition {x : ℝ} (hx : 1 / 2 < x) : 1 / 2 < smoothTransition x := by
  have := Real.smoothTransition_lt_half (x := 1 - x) (by linarith)
  rw [Real.smoothTransition_one_sub] at this
  linarith

/-- The smooth transition takes the value `1/2` only at the midpoint. -/
theorem Real.smoothTransition_eq_half_iff {x : ℝ} : smoothTransition x = 1 / 2 ↔ x = 1 / 2 := by
  constructor
  · intro h
    rcases lt_trichotomy x (1 / 2) with h1 | h1 | h1
    · exact absurd h (Real.smoothTransition_lt_half h1).ne
    · exact h1
    · exact absurd h (Real.half_lt_smoothTransition h1).ne'
  · rintro rfl; exact Real.smoothTransition_half

/-- At the midpoint the smooth transition has slope `2`. -/
theorem Real.smoothTransition_hasDerivAt_half : HasDerivAt smoothTransition 2 (1 / 2) := by
  have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hf := expNegInvGlue_hasDerivAt_of_pos (x := 1 / 2) (by norm_num)
  have hg : HasDerivAt (fun y : ℝ => expNegInvGlue (1 - y))
      (-(expNegInvGlue (1 / 2) * ((1 / 2 : ℝ) ^ 2)⁻¹)) (1 / 2) := by
    have h := expNegInvGlue_hasDerivAt_of_pos (x := 1 - 1 / 2) (by norm_num)
    have h' := h.comp (1 / 2 : ℝ) ((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1)
    rw [e] at h'
    simpa [Function.comp_def] using h'
  have hp : 0 < expNegInvGlue (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
  have hden : expNegInvGlue (1 / 2) + expNegInvGlue (1 - 1 / 2) ≠ 0 :=
    (smoothTransition.pos_denom (1 / 2)).ne'
  have h : HasDerivAt (fun y : ℝ => expNegInvGlue y / (expNegInvGlue y + expNegInvGlue (1 - y)))
      _ (1 / 2) := hf.div (hf.add hg) hden
  rw [e] at h
  have h2 : (fun y : ℝ => expNegInvGlue y / (expNegInvGlue y + expNegInvGlue (1 - y)))
      = smoothTransition := rfl
  rw [h2] at h
  convert h using 1
  field_simp
  ring
