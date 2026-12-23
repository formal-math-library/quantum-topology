/-
Estimates along the parallel of the solid torus of the node at slot `2` of the Y-clasper of the
3-torus.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Canon.Lemmas.Clasper.TorusY.LoopsBasic

/-!
# Estimates along the parallel at slot `2` of the node

The parallel `s ↦ slotRot 2 (stdTube (s, 1))` of the solid torus of the node at slot `2` of the
Y-clasper of the torus is the curve `(-sin (3s) / 4, ω² (1 + (41/20) e^{is}))`, `ω = e^{2πi/3}`.
In the frame of the leaf at slot `2` its planar coordinate is `21/5 - (41/20) e^{is}`.  This file
collects the values along it of the functions on the model space that make up the two sheet
functions `Clasper.TorusY.sheetA`, `Clasper.TorusY.sheetB`:

* the wall function and the height of the sheet at the frame point, in terms of `cos s` and
  `sin s`;
* the phase `exp (2πi (h + 8 - σ) / 16)` of a point of height `h` over a point where the sheet
  has height `σ`;
* the level `Clasper.TorusY.nodeTwoLevel` of the point with respect to the core at slot `0`,
  sheared upwards, whose collapse is the cone function at slot `0`; the cone function at slot
  `1` is the collapse of the conjugate of the level at `-s`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper.TorusY

/-! ### The wall function and the height of the sheet -/

/-- The point of the circle at the angle `π` is `-1`. -/
private theorem exp_pi_eq_neg_one : Circle.exp Real.pi = -1 := by
  apply Circle.ext
  rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  rfl

/-- The wall function is `-1` at distance at least `2/5` outside the circle `|ζ - 1| = 2`. -/
theorem wallFn_eq_neg_one_of_le {ζ : ℂ} (h : 12 / 5 ≤ ‖ζ - 1‖) : wallFn ζ = -1 := by
  rw [wallFn, min_eq_left (by linarith), max_eq_right (by norm_num), mul_one, exp_pi_eq_neg_one]

/-- The wall function is `-1` at distance at least `2/5` inside the circle `|ζ - 1| = 2`. -/
theorem wallFn_eq_neg_one_of_ge {ζ : ℂ} (h : ‖ζ - 1‖ ≤ 8 / 5) : wallFn ζ = -1 := by
  rw [wallFn, min_eq_right (by linarith), max_eq_left (by linarith), mul_neg, mul_one,
    Circle.exp_neg, exp_pi_eq_neg_one, inv_neg_one]

/-- The wall function is `1` only on the circle `|ζ - 1| = 2`. -/
theorem wallFn_ne_one {ζ : ℂ} (h : ‖ζ - 1‖ ≠ 2) : wallFn ζ ≠ 1 := by
  intro h1
  rw [wallFn, Circle.exp_eq_one] at h1
  obtain ⟨n, hn⟩ := h1
  have hpi := Real.pi_pos
  set r := 5 / 2 * (‖ζ - 1‖ - 2) with hr
  have hc : max (-1) (min 1 r) = 2 * n :=
    mul_left_cancel₀ hpi.ne' (by rw [hn]; ring)
  have hl : (-1 : ℝ) ≤ max (-1) (min 1 r) := le_max_left _ _
  have hu : max (-1) (min 1 r) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have hn0 : n = 0 := by
    have h3 : (-1 : ℝ) < n := by linarith
    have h4 : (n : ℝ) < 1 := by linarith
    have h3' : (-1 : ℤ) < n := by exact_mod_cast h3
    have h4' : n < 1 := by exact_mod_cast h4
    omega
  rw [hn0, Int.cast_zero, mul_zero] at hc
  have hr0 : r = 0 := by
    rcases le_total 1 r with h1 | h1
    · rw [min_eq_left h1, max_eq_right (by norm_num)] at hc
      norm_num at hc
    · rw [min_eq_right h1] at hc
      rcases le_total (-1) r with h2 | h2
      · rwa [max_eq_right h2] at hc
      · rw [max_eq_left h2] at hc
        norm_num at hc
  exact h (by linarith)

/-- The sheet runs at height `8` at distance at least `2/5` from the circle `|ζ - 1| = 2`. -/
theorem sheetHeight_eq_eight {ζ : ℂ} (h : 2 / 5 ≤ |‖ζ - 1‖ - 2|) : sheetHeight ζ = 8 := by
  rw [sheetHeight, min_eq_left (by linarith), max_eq_right (by norm_num)]
  ring

/-- The sheet runs above the height `-Im ((ζ - 1)³) / (4 |ζ - 1|³)` of the core. -/
theorem le_sheetHeight (ζ : ℂ) :
    -((ζ - 1) ^ 3).im / (4 * ‖ζ - 1‖ ^ 3) ≤ sheetHeight ζ := by
  have h1 : |((ζ - 1) ^ 3).im / (4 * ‖ζ - 1‖ ^ 3)| ≤ 1 / 4 := by
    have h2 : |((ζ - 1) ^ 3).im| ≤ ‖ζ - 1‖ ^ 3 := by
      rw [← norm_pow]
      exact Complex.abs_im_le_norm _
    have h3 : 0 ≤ ‖ζ - 1‖ ^ 3 := by positivity
    rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * ‖ζ - 1‖ ^ 3)]
    rcases h3.eq_or_lt with h4 | h4
    · rw [← h4, mul_zero, div_zero]
      norm_num
    · rw [div_le_iff₀ (by positivity)]
      linarith
  have h5 : (0 : ℝ) ≤ max 0 (min 1 (5 * |‖ζ - 1‖ - 2| - 1)) := le_max_left _ _
  have h6 := abs_le.1 h1
  rw [sheetHeight]
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 8 + ((ζ - 1) ^ 3).im / (4 * ‖ζ - 1‖ ^ 3)) h5]

/-- The sheet runs at a positive height over the points `ζ` with `Im ((ζ - 1)³) < 0`. -/
theorem sheetHeight_pos {ζ : ℂ} (h : ((ζ - 1) ^ 3).im < 0) : 0 < sheetHeight ζ := by
  have h0 : ζ - 1 ≠ 0 := by
    rintro h0
    rw [h0] at h
    simp at h
  have h1 : 0 < ‖ζ - 1‖ := norm_pos_iff.2 h0
  exact lt_of_lt_of_le (div_pos (neg_pos.2 h) (by positivity)) (le_sheetHeight ζ)

/-- Within distance `1/5` of the circle `|ζ - 1| = 2` the sheet runs at a negative height over
the points `ζ` with `Im ((ζ - 1)³) > 0`. -/
theorem sheetHeight_neg {ζ : ℂ} (h : |‖ζ - 1‖ - 2| ≤ 1 / 5) (h' : 0 < ((ζ - 1) ^ 3).im) :
    sheetHeight ζ < 0 := by
  have h1 : 0 < ‖ζ - 1‖ := by linarith [(abs_le.1 h).1]
  rw [sheetHeight_of_abs_le h, neg_div]
  exact neg_lt_zero.2 (div_pos h' (by positivity))

/-! ### The frame point -/

/-- The point of parameter `s` of the parallel, in the frame of the leaf at slot `2` and measured
from the point `1`. -/
theorem frame_sub_one (s : ℝ) :
    (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I) : ℂ) - 1 =
      ⟨16 / 5 - 41 / 20 * Real.cos s, -(41 / 20 * Real.sin s)⟩ := by
  apply Complex.ext
  · simp [Complex.exp_ofReal_mul_I_re]
    ring
  · simp [Complex.exp_ofReal_mul_I_im]

/-- The squared distance of the frame point from the point `1`. -/
theorem norm_frame_sub_one_sq (s : ℝ) :
    ‖(21 / 5 - 41 / 20 * Complex.exp (s * Complex.I) : ℂ) - 1‖ ^ 2 =
      5777 / 400 - 328 / 25 * Real.cos s := by
  rw [frame_sub_one, Complex.sq_norm, Complex.normSq_mk]
  linear_combination (1681 / 400) * Real.cos_sq_add_sin_sq s

/-- The frame point is at distance at least `23/20` from the point `1`. -/
theorem le_norm_frame_sub_one (s : ℝ) :
    23 / 20 ≤ ‖(21 / 5 - 41 / 20 * Complex.exp (s * Complex.I) : ℂ) - 1‖ := by
  have h := norm_frame_sub_one_sq s
  have hc := Real.cos_le_one s
  by_contra hlt
  push Not at hlt
  nlinarith [norm_nonneg ((21 / 5 - 41 / 20 * Complex.exp (s * Complex.I) : ℂ) - 1)]

/-- The frame point is not the point `1`. -/
theorem frame_ne_one (s : ℝ) : (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I) : ℂ) ≠ 1 := by
  intro h
  have h1 := le_norm_frame_sub_one s
  rw [h, sub_self, norm_zero] at h1
  norm_num at h1

/-- The frame point lies outside the collar of the wall where `cos s ≤ 3473/5248`. -/
theorem frame_outer {s : ℝ} (h : Real.cos s ≤ 3473 / 5248) :
    12 / 5 ≤ ‖(21 / 5 - 41 / 20 * Complex.exp (s * Complex.I) : ℂ) - 1‖ := by
  have h1 := norm_frame_sub_one_sq s
  by_contra hlt
  push Not at hlt
  nlinarith [norm_nonneg ((21 / 5 - 41 / 20 * Complex.exp (s * Complex.I) : ℂ) - 1)]

/-- The frame point lies inside the collar of the wall where `4753/5248 ≤ cos s`. -/
theorem frame_inner {s : ℝ} (h : 4753 / 5248 ≤ Real.cos s) :
    ‖(21 / 5 - 41 / 20 * Complex.exp (s * Complex.I) : ℂ) - 1‖ ≤ 8 / 5 := by
  have h1 := norm_frame_sub_one_sq s
  by_contra hlt
  push Not at hlt
  nlinarith [norm_nonneg ((21 / 5 - 41 / 20 * Complex.exp (s * Complex.I) : ℂ) - 1)]

/-- The frame point lies in the inner collar of the wall where
`3841/5248 ≤ cos s ≤ 4481/5248`. -/
theorem frame_collar {s : ℝ} (h1 : 3841 / 5248 ≤ Real.cos s) (h2 : Real.cos s ≤ 4481 / 5248) :
    |‖(21 / 5 - 41 / 20 * Complex.exp (s * Complex.I) : ℂ) - 1‖ - 2| ≤ 1 / 5 := by
  have h := norm_frame_sub_one_sq s
  have h0 := norm_nonneg ((21 / 5 - 41 / 20 * Complex.exp (s * Complex.I) : ℂ) - 1)
  rw [abs_le]
  constructor
  · by_contra hlt
    push Not at hlt
    nlinarith
  · by_contra hlt
    push Not at hlt
    nlinarith

/-- The frame point lies on or outside the wall exactly where `cos s ≤ 4177/5248`. -/
theorem frame_off_nonneg_iff (s : ℝ) :
    0 ≤ 5 / 2 * (‖(21 / 5 - 41 / 20 * Complex.exp (s * Complex.I) : ℂ) - 1‖ - 2) ↔
      Real.cos s ≤ 4177 / 5248 := by
  have h := norm_frame_sub_one_sq s
  have h0 := norm_nonneg ((21 / 5 - 41 / 20 * Complex.exp (s * Complex.I) : ℂ) - 1)
  constructor
  · intro h1
    nlinarith
  · intro h1
    by_contra hlt
    push Not at hlt
    nlinarith

/-- The wall function at the frame point is `-1` where `cos s ≤ 3473/5248` and where
`4753/5248 ≤ cos s`. -/
theorem wallFn_frame_eq_neg_one {s : ℝ}
    (h : Real.cos s ≤ 3473 / 5248 ∨ 4753 / 5248 ≤ Real.cos s) :
    wallFn (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I)) = -1 :=
  h.elim (fun h => wallFn_eq_neg_one_of_le (frame_outer h))
    fun h => wallFn_eq_neg_one_of_ge (frame_inner h)

/-- The sheet runs at height `8` over the frame point where `cos s ≤ 3473/5248` and where
`4753/5248 ≤ cos s`. -/
theorem sheetHeight_frame_eq_eight {s : ℝ}
    (h : Real.cos s ≤ 3473 / 5248 ∨ 4753 / 5248 ≤ Real.cos s) :
    sheetHeight (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I)) = 8 := by
  apply sheetHeight_eq_eight
  rcases h with h | h
  · exact le_trans (by linarith [frame_outer h]) (le_abs_self _)
  · exact le_trans (by linarith [frame_inner h]) (neg_le_abs _)

/-- The wall function at the frame point is not `1` where `cos s ≠ 4177/5248`. -/
theorem wallFn_frame_ne_one {s : ℝ} (h : Real.cos s ≠ 4177 / 5248) :
    wallFn (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I)) ≠ 1 := by
  apply wallFn_ne_one
  intro h2
  have h1 := norm_frame_sub_one_sq s
  rw [h2] at h1
  exact h (by linarith)

/-- The imaginary part of the cube of the frame point measured from the point `1`. -/
theorem im_frame_sub_one_cube (s : ℝ) :
    (((21 / 5 - 41 / 20 * Complex.exp (s * Complex.I) : ℂ) - 1) ^ 3).im =
      -(41 / 20 * Real.sin s) *
        (3 * (16 / 5 - 41 / 20 * Real.cos s) ^ 2 - (41 / 20 * Real.sin s) ^ 2) := by
  rw [frame_sub_one]
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_im, Complex.mul_re]
  ring

/-- The number `3 (16/5 - (41/20) cos s)² - ((41/20) sin s)²` is positive for every `s`. -/
private theorem frame_factor_pos (s : ℝ) :
    0 < 3 * (16 / 5 - 41 / 20 * Real.cos s) ^ 2 - (41 / 20 * Real.sin s) ^ 2 := by
  nlinarith [Real.cos_sq_add_sin_sq s, Real.cos_le_one s, sq_nonneg (1 - Real.cos s)]

/-- The sheet runs at a positive height over the frame point where `sin s > 0`. -/
theorem sheetHeight_frame_pos {s : ℝ} (h : 0 < Real.sin s) :
    0 < sheetHeight (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I)) := by
  apply sheetHeight_pos
  rw [im_frame_sub_one_cube]
  nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 41 / 20) h) (frame_factor_pos s)]

/-- The sheet runs at a negative height over the frame point where `sin s < 0` and
`3841/5248 ≤ cos s ≤ 4481/5248`. -/
theorem sheetHeight_frame_neg {s : ℝ} (h : Real.sin s < 0) (h1 : 3841 / 5248 ≤ Real.cos s)
    (h2 : Real.cos s ≤ 4481 / 5248) :
    sheetHeight (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I)) < 0 := by
  apply sheetHeight_neg (frame_collar h1 h2)
  rw [im_frame_sub_one_cube]
  nlinarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 41 / 20) (neg_pos.2 h))
    (frame_factor_pos s)]

/-- The height of the sheet over the frame point lies between `-1/4` and `8`. -/
theorem sheetHeight_frame_mem (s : ℝ) :
    sheetHeight (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I)) ∈ Set.Icc (-1 / 4 : ℝ) 8 :=
  sheetHeight_mem (frame_ne_one s)

/-- The height of the sheet over the frame point is a continuous function of the parameter. -/
theorem continuous_sheetHeight_frame :
    Continuous fun s : ℝ => sheetHeight (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I)) := by
  have hW : Continuous fun s : ℝ =>
      (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I) : ℂ) - 1 := by fun_prop
  have hden : ∀ s : ℝ,
      4 * ‖(21 / 5 - 41 / 20 * Complex.exp (s * Complex.I) : ℂ) - 1‖ ^ 3 ≠ 0 := by
    intro s
    have := le_norm_frame_sub_one s
    positivity
  have him : Continuous fun s : ℝ =>
      (((21 / 5 - 41 / 20 * Complex.exp (s * Complex.I) : ℂ) - 1) ^ 3).im :=
    Complex.continuous_im.comp (hW.pow 3)
  have hd : Continuous fun s : ℝ =>
      4 * ‖(21 / 5 - 41 / 20 * Complex.exp (s * Complex.I) : ℂ) - 1‖ ^ 3 :=
    continuous_const.mul (hW.norm.pow 3)
  unfold sheetHeight
  exact (him.neg.div hd hden).add ((continuous_const.add (him.div hd hden)).mul
    (continuous_const.max (continuous_const.min
      ((continuous_const.mul ((hW.norm.sub continuous_const).abs)).sub continuous_const))))

/-- The frame point lies in the sector `Re w ≥ (11/20) |w|` of the right half plane, within
distance `7` of the origin. -/
theorem frame_sector (s : ℝ) :
    (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I) : ℂ) ≠ 0 ∧
      11 / 20 * ‖(21 / 5 - 41 / 20 * Complex.exp (s * Complex.I) : ℂ)‖ ≤
        (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I) : ℂ).re ∧
      ‖(21 / 5 - 41 / 20 * Complex.exp (s * Complex.I) : ℂ)‖ ≤ 7 := by
  have hre : (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I) : ℂ).re =
      21 / 5 - 41 / 20 * Real.cos s := by
    simp [Complex.exp_ofReal_mul_I_re]
  have him : (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I) : ℂ).im =
      -(41 / 20 * Real.sin s) := by
    simp [Complex.exp_ofReal_mul_I_im]
  have hc := Real.cos_le_one s
  have hc' := Real.neg_one_le_cos s
  have hcs := Real.cos_sq_add_sin_sq s
  have hn := Complex.sq_norm (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I) : ℂ)
  rw [Complex.normSq_apply, hre, him] at hn
  have h0 := norm_nonneg (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I) : ℂ)
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have h1 := congrArg Complex.re h
    rw [hre, Complex.zero_re] at h1
    linarith
  · rw [hre]
    by_contra hlt
    push Not at hlt
    nlinarith [sq_nonneg (Real.sin s), sq_nonneg (Real.cos s)]
  · by_contra hlt
    push Not at hlt
    nlinarith

/-! ### The phase of the height above the sheet -/

/-- The phase of the height of the point of parameter `s` of the parallel above the sheet: the
number `exp (2πi (h + 8 - σ) / 16)` for the height `h = -sin (3s) / 4` of the point and the
height `σ` of the sheet over the frame point. -/
def nodeTwoPhase (s : ℝ) : ℂ :=
  (Circle.exp (2 * Real.pi * -(Real.sin (3 * s) / 4) / 16) : ℂ) *
    (liftFn (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I)) : ℂ)

/-- The phase is the point `exp (iπ (h + 8 - σ) / 8)` of the circle. -/
theorem nodeTwoPhase_eq (s : ℝ) :
    nodeTwoPhase s = Complex.exp (((Real.pi * (-(Real.sin (3 * s) / 4) + 8 -
      sheetHeight (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I))) / 8 : ℝ) : ℂ) *
        Complex.I) := by
  rw [nodeTwoPhase, liftFn, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The phase is a continuous function of the parameter. -/
theorem continuous_nodeTwoPhase : Continuous nodeTwoPhase := by
  have h : nodeTwoPhase = fun s : ℝ => Complex.exp (((Real.pi * (-(Real.sin (3 * s) / 4) + 8 -
      sheetHeight (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I))) / 8 : ℝ) : ℂ) *
        Complex.I) := funext nodeTwoPhase_eq
  rw [h]
  have h1 : Continuous fun s : ℝ => Real.pi * (-(Real.sin (3 * s) / 4) + 8 -
      sheetHeight (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I))) / 8 :=
    (continuous_const.mul ((((Real.continuous_sin.comp
      (continuous_const.mul continuous_id)).div_const 4).neg.add continuous_const).sub
        continuous_sheetHeight_frame)).div_const 8
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp h1).mul continuous_const)

/-- The real part of the phase: the cosine of `π (h + 8 - σ) / 8`. -/
private theorem nodeTwoPhase_re (s : ℝ) :
    (nodeTwoPhase s).re = Real.cos (Real.pi * (-(Real.sin (3 * s) / 4) + 8 -
      sheetHeight (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I))) / 8) := by
  rw [nodeTwoPhase_eq, Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of the phase: the sine of `π (h + 8 - σ) / 8`. -/
private theorem nodeTwoPhase_im (s : ℝ) :
    (nodeTwoPhase s).im = Real.sin (Real.pi * (-(Real.sin (3 * s) / 4) + 8 -
      sheetHeight (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I))) / 8) := by
  rw [nodeTwoPhase_eq, Complex.exp_ofReal_mul_I_im]

/-- If `sin (π a / 8) = 0` then `a` is an integer multiple of `8`. -/
private theorem eq_of_sin_pi_mul_div_eq_zero {a : ℝ} (h : Real.sin (Real.pi * a / 8) = 0) :
    ∃ n : ℤ, a = 8 * n := by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  refine ⟨n, ?_⟩
  have h1 : Real.pi * (a - 8 * n) = 0 := by linarith
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd h2 Real.pi_pos.ne'
  · linarith

/-- The phase is not sent to `-1` by the collapse where the point does not lie at the height of
the sheet. -/
theorem wedgeCollapse_nodeTwoPhase_ne_neg_one {s : ℝ}
    (h : -(Real.sin (3 * s) / 4) ≠
      sheetHeight (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I))) :
    wedgeCollapse (nodeTwoPhase s) ≠ -1 := by
  intro h1
  obtain ⟨hre, him⟩ := wedgeCollapse_eq_neg_one_iff.1 h1
  rw [nodeTwoPhase_re] at hre
  rw [nodeTwoPhase_im] at him
  obtain ⟨n, hn⟩ := eq_of_sin_pi_mul_div_eq_zero him
  have hσ := sheetHeight_frame_mem s
  have hs3 := Real.sin_le_one (3 * s)
  have hs3' := Real.neg_one_le_sin (3 * s)
  have h3 : (-1 : ℝ) < n := by linarith [hσ.2]
  have h4 : (n : ℝ) < 2 := by linarith [hσ.1]
  have h3' : (-1 : ℤ) < n := by exact_mod_cast h3
  have h4' : n < 2 := by exact_mod_cast h4
  have h5 : n = 0 ∨ n = 1 := by omega
  rcases h5 with h5 | h5
  · rw [hn, h5, Int.cast_zero, mul_zero, mul_zero, zero_div, Real.cos_zero] at hre
    norm_num at hre
  · rw [h5, Int.cast_one, mul_one] at hn
    exact h (by linarith)

/-- The phase is sent to `1` by the collapse where the sheet runs at height `8`. -/
theorem wedgeCollapse_nodeTwoPhase_eq_one {s : ℝ}
    (h : Real.cos s ≤ 3473 / 5248 ∨ 4753 / 5248 ≤ Real.cos s) :
    wedgeCollapse (nodeTwoPhase s) = 1 := by
  apply wedgeCollapse_of_re_nonneg
  rw [nodeTwoPhase_re, sheetHeight_frame_eq_eight h]
  have hs3 := Real.sin_le_one (3 * s)
  have hs3' := Real.neg_one_le_sin (3 * s)
  have hpi := Real.pi_pos
  apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le
  · nlinarith
  · nlinarith

/-- Where `sin (3s) < 0` the point lies at a positive height and its phase avoids the
non-negative real axis. -/
theorem nodeTwoPhase_re_neg_or {s : ℝ} (h : Real.sin (3 * s) < 0) :
    (nodeTwoPhase s).re < 0 ∨ (nodeTwoPhase s).im ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hre, him⟩ := hcon
  rw [nodeTwoPhase_re] at hre
  rw [nodeTwoPhase_im] at him
  obtain ⟨n, hn⟩ := eq_of_sin_pi_mul_div_eq_zero him
  have hσ := sheetHeight_frame_mem s
  have hs3' := Real.neg_one_le_sin (3 * s)
  have h3 : (0 : ℝ) < n := by linarith [hσ.2]
  have h4 : (n : ℝ) < 2 := by linarith [hσ.1]
  have h3' : (0 : ℤ) < n := by exact_mod_cast h3
  have h4' : n < 2 := by exact_mod_cast h4
  have h5 : n = 1 := by omega
  rw [hn, h5, Int.cast_one, mul_one, mul_div_cancel_right₀ _ (by norm_num : (8 : ℝ) ≠ 0),
    Real.cos_pi] at hre
  norm_num at hre

/-- Where `sin (3s) < 0` and the sheet runs at height `8`, the phase lies in the upper half
plane. -/
theorem nodeTwoPhase_im_pos {s : ℝ} (h : Real.sin (3 * s) < 0)
    (h' : Real.cos s ≤ 3473 / 5248 ∨ 4753 / 5248 ≤ Real.cos s) : 0 < (nodeTwoPhase s).im := by
  rw [nodeTwoPhase_im, sheetHeight_frame_eq_eight h']
  have hs3' := Real.neg_one_le_sin (3 * s)
  have hpi := Real.pi_pos
  apply Real.sin_pos_of_pos_of_lt_pi
  · have : 0 < Real.pi * -(Real.sin (3 * s) / 4) := mul_pos hpi (by linarith)
    linarith
  · nlinarith

/-- Where `sin (3s) < 0`, `sin s < 0` and the frame point lies in the inner collar, the sheet
runs below the point and the phase lies in the lower half plane. -/
theorem nodeTwoPhase_im_neg {s : ℝ} (h : Real.sin (3 * s) < 0) (h0 : Real.sin s < 0)
    (h1 : 3841 / 5248 ≤ Real.cos s) (h2 : Real.cos s ≤ 4481 / 5248) :
    (nodeTwoPhase s).im < 0 := by
  rw [nodeTwoPhase_im]
  have hσ := sheetHeight_frame_neg h0 h1 h2
  have hσ' := (sheetHeight_frame_mem s).1
  have hs3' := Real.neg_one_le_sin (3 * s)
  have hpi := Real.pi_pos
  set σ := sheetHeight (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I)) with hσdef
  have e : Real.sin (Real.pi * (-(Real.sin (3 * s) / 4) + 8 - σ) / 8) =
      -Real.sin (Real.pi * (-(Real.sin (3 * s) / 4) - σ) / 8) := by
    rw [show Real.pi * (-(Real.sin (3 * s) / 4) + 8 - σ) / 8 =
      Real.pi * (-(Real.sin (3 * s) / 4) - σ) / 8 + Real.pi by ring, Real.sin_add_pi]
  rw [e]
  apply neg_lt_zero.2
  apply Real.sin_pos_of_pos_of_lt_pi
  · have : 0 < Real.pi * (-(Real.sin (3 * s) / 4) - σ) := mul_pos hpi (by linarith)
    linarith
  · nlinarith

/-! ### The level with respect to the core at slot `0` -/

/-- The level of the point of parameter `s` of the parallel with respect to the core of the
standard solid torus, sheared upwards: the cone function at slot `0` is its collapse. -/
def nodeTwoLevel (s : ℝ) : ℂ :=
  ⟨(coreLevel (slotRot 2 (stdTube (s, 1)))).re,
    (coreLevel (slotRot 2 (stdTube (s, 1)))).im + (coreLevel (slotRot 2 (stdTube (s, 1)))).re⟩

/-- The cone function at slot `0` along the parallel. -/
theorem coneP_node_two (s : ℝ) :
    coneP (slotRot 2 (stdTube (s, 1))) = wedgeCollapse (nodeTwoLevel s) :=
  rfl

/-- The height of the point of parameter `s` of the parallel. -/
theorem node_two_fst (s : ℝ) : (slotRot 2 (stdTube (s, 1))).1 = -(Real.sin (3 * s) / 4) := by
  show -(Real.sin (3 * s) / 4) - (1 : ℂ).im / 20 = _
  simp

/-- The planar coordinate of the point of parameter `s` of the parallel. -/
theorem node_two_snd (s : ℝ) :
    (slotRot 2 (stdTube (s, 1))).2 =
      ⟨-1 / 2 * (1 + 41 / 20 * Real.cos s) + Real.sqrt 3 / 2 * (41 / 20 * Real.sin s),
        -1 / 2 * (41 / 20 * Real.sin s) - Real.sqrt 3 / 2 * (1 + 41 / 20 * Real.cos s)⟩ := by
  have h := stdTube_coords s 1
  show slotDir 2 * (stdTube (s, 1)).2 = _
  rw [slotDir_two]
  apply Complex.ext
  · rw [Complex.mul_re, h.2.1, h.2.2, Complex.one_re]
    ring
  · rw [Complex.mul_im, h.2.1, h.2.2, Complex.one_re]
    ring

/-- The square of `√3` is `3`. -/
private theorem sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- The number `√3` lies between `17/10` and `87/50`. -/
private theorem sqrt_three_bounds : 17 / 10 < Real.sqrt 3 ∧ Real.sqrt 3 < 87 / 50 := by
  have h := sqrt_three_sq
  have h0 := Real.sqrt_nonneg 3
  constructor
  · by_contra hlt
    push Not at hlt
    nlinarith
  · by_contra hlt
    push Not at hlt
    nlinarith

/-- The squared distance of the point of parameter `s` of the parallel from the axis of the
cone at slot `0`. -/
theorem norm_node_two_sub_one_sq (s : ℝ) :
    ‖(slotRot 2 (stdTube (s, 1))).2 - 1‖ ^ 2 =
      2881 / 400 + 41 * Real.sqrt 3 / 10 * Real.cos (s + Real.pi / 6) := by
  have e : (slotRot 2 (stdTube (s, 1))).2 - 1 =
      ⟨-1 / 2 * (1 + 41 / 20 * Real.cos s) + Real.sqrt 3 / 2 * (41 / 20 * Real.sin s) - 1,
        -1 / 2 * (41 / 20 * Real.sin s) - Real.sqrt 3 / 2 * (1 + 41 / 20 * Real.cos s)⟩ := by
    rw [node_two_snd]
    apply Complex.ext <;> simp
  rw [e, Complex.sq_norm, Complex.normSq_mk, Real.cos_add, Real.cos_pi_div_six,
    Real.sin_pi_div_six]
  linear_combination (1681 / 1600 + 1681 / 1600 * Real.sqrt 3 ^ 2) * Real.cos_sq_add_sin_sq s +
    (2081 / 1600 - 41 / 40 * Real.cos s) * sqrt_three_sq

/-- The point of parameter `s` of the parallel lies in the box on which the cone functions on
the torus are those of the model space. -/
theorem node_two_bounds (s : ℝ) :
    |(slotRot 2 (stdTube (s, 1))).1| < 8 ∧ ‖(slotRot 2 (stdTube (s, 1))).2‖ < 40 := by
  constructor
  · rw [node_two_fst, abs_lt]
    constructor <;> linarith [Real.sin_le_one (3 * s), Real.neg_one_le_sin (3 * s)]
  · have hsq := norm_node_two_sub_one_sq s
    have h0 := norm_nonneg ((slotRot 2 (stdTube (s, 1))).2 - 1)
    have ht := sqrt_three_bounds
    have hc := Real.cos_le_one (s + Real.pi / 6)
    have h1 : ‖(slotRot 2 (stdTube (s, 1))).2 - 1‖ ≤ 5 := by
      by_contra hlt
      push Not at hlt
      nlinarith [mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ 41 * Real.sqrt 3 / 10)]
    have h2 : ‖(slotRot 2 (stdTube (s, 1))).2‖ ≤
        ‖(slotRot 2 (stdTube (s, 1))).2 - 1‖ + ‖(1 : ℂ)‖ := by
      simpa using norm_add_le ((slotRot 2 (stdTube (s, 1))).2 - 1) 1
    rw [norm_one] at h2
    linarith

/-- The point of parameter `s` of the parallel in the frame of the leaf at slot `2`. -/
theorem node_two_eq_frame (s : ℝ) :
    slotRot 2 (stdTube (s, 1)) =
      (-(Real.sin (3 * s) / 4),
        slotDir 2 * (26 / 5 - (21 / 5 - 41 / 20 * Complex.exp (s * Complex.I)))) := by
  apply Prod.ext
  · exact node_two_fst s
  · show slotDir 2 * (1 + ((2 + (1 : ℂ).re / 20 : ℝ) : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) = _
    congr 1
    rw [Complex.one_re]
    push_cast
    ring

/-- The imaginary part of the cube of the planar coordinate of the point of parameter `s` of
the parallel, measured from the axis of the cone at slot `0`. -/
theorem im_node_two_sub_one_cube (s : ℝ) :
    (((slotRot 2 (stdTube (s, 1))).2 - 1) ^ 3).im =
      -(3 * Real.sqrt 3) + 369 / 20 * Real.sin (s - Real.pi / 3) +
        3 * Real.sqrt 3 * (41 / 20) ^ 2 * Real.sin (2 * s - Real.pi / 6) +
          (41 / 20) ^ 3 * Real.sin (3 * s) := by
  have e : (slotRot 2 (stdTube (s, 1))).2 - 1 =
      ⟨-1 / 2 * (1 + 41 / 20 * Real.cos s) + Real.sqrt 3 / 2 * (41 / 20 * Real.sin s) - 1,
        -1 / 2 * (41 / 20 * Real.sin s) - Real.sqrt 3 / 2 * (1 + 41 / 20 * Real.cos s)⟩ := by
    rw [node_two_snd]
    apply Complex.ext <;> simp
  rw [e, Real.sin_sub, Real.sin_sub, Real.sin_two_mul, Real.cos_two_mul, Real.sin_three_mul,
    Real.cos_pi_div_six, Real.sin_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three]
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_im, Complex.mul_re]
  linear_combination
    ((35301 / 3200) * Real.sqrt 3 + (-5043 / 3200) * Real.sqrt 3 ^ 3 +
      (2274393 / 64000) * Real.sin s + (-206763 / 64000) * Real.sin s * Real.sqrt 3 ^ 2 +
      (620289 / 64000) * Real.cos s * Real.sqrt 3 +
      (-206763 / 64000) * Real.cos s * Real.sqrt 3 ^ 3) * Real.cos_sq_add_sin_sq s +
    ((-4643 / 3200) * Real.sqrt 3 + (137637 / 64000) * Real.sin s +
      (-157563 / 64000) * Real.cos s * Real.sqrt 3 + (5043 / 1600) * Real.cos s * Real.sin s +
      (5043 / 1600) * Real.cos s ^ 2 * Real.sqrt 3 +
      (206763 / 16000) * Real.cos s ^ 2 * Real.sin s +
      (68921 / 16000) * Real.cos s ^ 3 * Real.sqrt 3) * sqrt_three_sq

/-- The cone function at slot `1` along the parallel: the parallel is symmetric under the
reflection which exchanges the slots `0` and `1`. -/
theorem coneV_node_two (s : ℝ) :
    coneV (slotRot 2 (stdTube (s, 1))) = wedgeCollapse ((starRingEnd ℂ) (nodeTwoLevel (-s))) := by
  have hconj : (starRingEnd ℂ) (slotDir 1) * (slotRot 2 (stdTube (s, 1))).2 =
      (starRingEnd ℂ) (slotRot 2 (stdTube (-s, 1))).2 := by
    rw [node_two_snd, node_two_snd, slotDir_one, Real.cos_neg, Real.sin_neg]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      linear_combination (-(1 + 41 / 20 * Real.cos s) / 4) * sqrt_three_sq
    · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      linear_combination (-(41 / 20 * Real.sin s) / 4) * sqrt_three_sq
  have key : coreLevel ((slotRot 2 (stdTube (s, 1))).1,
      (starRingEnd ℂ) (slotDir 1) * (slotRot 2 (stdTube (s, 1))).2) =
        (starRingEnd ℂ) (coreLevel (slotRot 2 (stdTube (-s, 1)))) := by
    have h1 : (starRingEnd ℂ) (slotRot 2 (stdTube (-s, 1))).2 - 1 =
        (starRingEnd ℂ) ((slotRot 2 (stdTube (-s, 1))).2 - 1) := by
      rw [map_sub, map_one]
    rw [hconj]
    apply Complex.ext
    · show ‖(starRingEnd ℂ) (slotRot 2 (stdTube (-s, 1))).2 - 1‖ - 2 =
        ‖(slotRot 2 (stdTube (-s, 1))).2 - 1‖ - 2
      rw [h1, Complex.norm_conj]
    · show (slotRot 2 (stdTube (s, 1))).1 +
          (((starRingEnd ℂ) (slotRot 2 (stdTube (-s, 1))).2 - 1) ^ 3).im / 32 =
        -((slotRot 2 (stdTube (-s, 1))).1 + (((slotRot 2 (stdTube (-s, 1))).2 - 1) ^ 3).im / 32)
      rw [h1, ← map_pow, Complex.conj_im, node_two_fst, node_two_fst, mul_neg, Real.sin_neg]
      ring
  show wedgeCollapse ⟨(coreLevel ((slotRot 2 (stdTube (s, 1))).1,
      (starRingEnd ℂ) (slotDir 1) * (slotRot 2 (stdTube (s, 1))).2)).re,
    (coreLevel ((slotRot 2 (stdTube (s, 1))).1,
      (starRingEnd ℂ) (slotDir 1) * (slotRot 2 (stdTube (s, 1))).2)).im -
    (coreLevel ((slotRot 2 (stdTube (s, 1))).1,
      (starRingEnd ℂ) (slotDir 1) * (slotRot 2 (stdTube (s, 1))).2)).re⟩ = _
  rw [key]
  congr 1
  apply Complex.ext
  · simp [nodeTwoLevel]
  · simp [nodeTwoLevel]
    ring

/-- The level is a continuous function of the parameter. -/
theorem continuous_nodeTwoLevel : Continuous nodeTwoLevel := by
  have h : nodeTwoLevel = fun s : ℝ => coreLevel (slotRot 2 (stdTube (s, 1))) +
      ((coreLevel (slotRot 2 (stdTube (s, 1)))).re : ℂ) * Complex.I := by
    funext s
    apply Complex.ext <;> simp [nodeTwoLevel]
  have hm : Continuous fun s : ℝ => slotRot 2 (stdTube (s, 1)) := by
    have h1 : Continuous fun s : ℝ => stdTube (s, 1) :=
      contDiff_stdTube.continuous.comp (continuous_id.prodMk continuous_const)
    exact (continuous_fst.comp h1).prodMk (continuous_const.mul (continuous_snd.comp h1))
  have hl : Continuous fun s : ℝ => coreLevel (slotRot 2 (stdTube (s, 1))) :=
    continuous_coreLevel.comp hm
  rw [h]
  exact hl.add ((Complex.continuous_ofReal.comp (Complex.continuous_re.comp hl)).mul
    continuous_const)

/-- An angle within `y ≤ π` of an integer multiple of `2π` has cosine at least `cos y`. -/
private theorem cos_le_cos_of_abs_sub_le {θ y : ℝ} (k : ℤ) (hy : y ≤ Real.pi)
    (h : |θ - k * (2 * Real.pi)| ≤ y) : Real.cos y ≤ Real.cos θ := by
  rw [← Real.cos_sub_int_mul_two_pi θ k, ← Real.cos_abs (θ - k * (2 * Real.pi))]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hy h

/-- The real part of the level: the distance from `1` of the planar component of the point of the
parallel, minus `2`. -/
private theorem nodeTwoLevel_re_eq (s : ℝ) :
    (nodeTwoLevel s).re = ‖(slotRot 2 (stdTube (s, 1))).2 - 1‖ - 2 :=
  rfl

/-- The imaginary part of the level in terms of the point of the parallel. -/
private theorem nodeTwoLevel_im_eq (s : ℝ) :
    (nodeTwoLevel s).im = -(Real.sin (3 * s) / 4) +
      (((slotRot 2 (stdTube (s, 1))).2 - 1) ^ 3).im / 32 +
        (‖(slotRot 2 (stdTube (s, 1))).2 - 1‖ - 2) := by
  rw [← node_two_fst]
  rfl

/-- The parallel is outside the cylinder over the core at slot `0` for `s` between `-140°` and
`80°`, modulo `360°`. -/
theorem nodeTwoLevel_re_nonneg {s : ℝ} (k : ℤ) (h1 : -(7 * Real.pi / 9) + 2 * Real.pi * k ≤ s)
    (h2 : s ≤ 4 * Real.pi / 9 + 2 * Real.pi * k) : 0 ≤ (nodeTwoLevel s).re := by
  have hpi := Real.pi_pos
  have hc : -(7 / 20) ≤ Real.cos (s + Real.pi / 6) := by
    have h3 : Real.cos (11 * Real.pi / 18) ≤ Real.cos (s + Real.pi / 6) := by
      apply cos_le_cos_of_abs_sub_le k (by linarith)
      rw [abs_le]
      constructor <;> linarith
    have h4 : Real.cos (11 * Real.pi / 18) = -Real.sin (Real.pi / 9) := by
      rw [← Real.cos_add_pi_div_two]
      congr 1
      ring
    have h5 : Real.sin (Real.pi / 9) ≤ Real.pi / 9 := Real.sin_le (by positivity)
    have h6 := Real.pi_lt_d2
    rw [h4] at h3
    norm_num at h6
    linarith
  have hsq := norm_node_two_sub_one_sq s
  have h0 := norm_nonneg ((slotRot 2 (stdTube (s, 1))).2 - 1)
  have ht := sqrt_three_bounds
  rw [nodeTwoLevel_re_eq]
  by_contra hlt
  push Not at hlt
  nlinarith [mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ 41 * Real.sqrt 3 / 10)]

/-- An angle within `y ≤ π` of an odd multiple of `π` has cosine at most `-cos y`. -/
private theorem cos_le_neg_cos_of_abs_sub_le {θ y : ℝ} (k : ℤ) (hy : y ≤ Real.pi)
    (h : |θ - Real.pi - k * (2 * Real.pi)| ≤ y) : Real.cos θ ≤ -Real.cos y := by
  have h1 := cos_le_cos_of_abs_sub_le (θ := θ - Real.pi) k hy h
  rw [Real.cos_sub_pi] at h1
  linarith

/-- The parallel is inside the cylinder over the core at slot `0` for `s` between `90°` and
`210°`, modulo `360°`. -/
theorem nodeTwoLevel_re_neg {s : ℝ} (k : ℤ) (h1 : Real.pi / 2 + 2 * Real.pi * k ≤ s)
    (h2 : s ≤ 7 * Real.pi / 6 + 2 * Real.pi * k) : (nodeTwoLevel s).re < 0 := by
  have hpi := Real.pi_pos
  have hc : Real.cos (s + Real.pi / 6) ≤ -(1 / 2) := by
    rw [← Real.cos_pi_div_three]
    apply cos_le_neg_cos_of_abs_sub_le k (by linarith)
    rw [abs_le]
    constructor <;> linarith
  have hsq := norm_node_two_sub_one_sq s
  have h0 := norm_nonneg ((slotRot 2 (stdTube (s, 1))).2 - 1)
  have ht := sqrt_three_bounds
  rw [nodeTwoLevel_re_eq]
  by_contra hlt
  push Not at hlt
  nlinarith [mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ 41 * Real.sqrt 3 / 10)]

/-- The parallel is under the cone over the core at slot `0` for `s` between `120°` and `180°`,
modulo `360°`. -/
theorem nodeTwoLevel_im_neg {s : ℝ} (k : ℤ) (h1 : 2 * Real.pi / 3 + 2 * Real.pi * k ≤ s)
    (h2 : s ≤ Real.pi + 2 * Real.pi * k) : (nodeTwoLevel s).im < 0 := by
  have hpi := Real.pi_pos
  have hc : Real.cos (s + Real.pi / 6) ≤ -(Real.sqrt 3 / 2) := by
    rw [← Real.cos_pi_div_six]
    apply cos_le_neg_cos_of_abs_sub_le k (by linarith)
    rw [abs_le]
    constructor <;> linarith
  have hsq := norm_node_two_sub_one_sq s
  have h0 := norm_nonneg ((slotRot 2 (stdTube (s, 1))).2 - 1)
  have ht := sqrt_three_bounds
  have h3 := sqrt_three_sq
  have hr : ‖(slotRot 2 (stdTube (s, 1))).2 - 1‖ ≤ 11 / 10 := by
    by_contra hlt
    push Not at hlt
    nlinarith [mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ 41 * Real.sqrt 3 / 10)]
  have him : |(((slotRot 2 (stdTube (s, 1))).2 - 1) ^ 3).im| ≤ (11 / 10) ^ 3 := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_pow]
    exact pow_le_pow_left₀ h0 hr 3
  have hs3 := Real.neg_one_le_sin (3 * s)
  rw [nodeTwoLevel_im_eq]
  have := (abs_le.1 him).2
  norm_num at this
  linarith

/-- The parallel is above the cone over the core at slot `0` for `s` between `80°` and `90°`
and between `210°` and `220°`, modulo `360°`. -/
theorem nodeTwoLevel_im_pos {s : ℝ} (k : ℤ)
    (h : 4 * Real.pi / 9 + 2 * Real.pi * k ≤ s ∧ s ≤ Real.pi / 2 + 2 * Real.pi * k ∨
      7 * Real.pi / 6 + 2 * Real.pi * k ≤ s ∧ s ≤ 11 * Real.pi / 9 + 2 * Real.pi * k) :
    0 < (nodeTwoLevel s).im := by
  have hpi := Real.pi_pos
  -- the point is close to the cylinder
  have hc : -(1 / 2) ≤ Real.cos (s + Real.pi / 6) := by
    have h3 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    rw [← h3]
    rcases h with h | h
    · apply cos_le_cos_of_abs_sub_le k (by linarith)
      rw [abs_le]
      constructor <;> linarith
    · apply cos_le_cos_of_abs_sub_le (k + 1) (by linarith)
      rw [abs_le]
      push_cast
      constructor <;> linarith
  -- the three sines
  have hs1 : 2 / 9 ≤ Real.sin (s - Real.pi / 3) := by
    have h3 : Real.cos (7 * Real.pi / 18) ≤ Real.cos (s - Real.pi / 3 - Real.pi / 2) := by
      apply cos_le_cos_of_abs_sub_le k (by linarith)
      rw [abs_le]
      rcases h with h | h <;> constructor <;> linarith
    have h4 : Real.cos (7 * Real.pi / 18) = Real.sin (Real.pi / 9) := by
      rw [← Real.cos_pi_div_two_sub]
      congr 1
      ring
    have h5 : 2 / Real.pi * (Real.pi / 9) ≤ Real.sin (Real.pi / 9) :=
      Real.mul_le_sin (by positivity) (by linarith)
    have h6 : 2 / Real.pi * (Real.pi / 9) = 2 / 9 := by
      field_simp
    rw [Real.cos_sub_pi_div_two] at h3
    linarith
  have hs2 : 1 / 2 ≤ Real.sin (2 * s - Real.pi / 6) := by
    rw [← Real.cos_pi_div_three, ← Real.cos_sub_pi_div_two]
    rcases h with h | h
    · apply cos_le_cos_of_abs_sub_le (2 * k) (by linarith)
      rw [abs_le]
      push_cast
      constructor <;> linarith
    · apply cos_le_cos_of_abs_sub_le (2 * k + 1) (by linarith)
      rw [abs_le]
      push_cast
      constructor <;> linarith
  have hs3 := Real.neg_one_le_sin (3 * s)
  have hsq := norm_node_two_sub_one_sq s
  have h0 := norm_nonneg ((slotRot 2 (stdTube (s, 1))).2 - 1)
  have ht := sqrt_three_bounds
  have hr : 19 / 10 ≤ ‖(slotRot 2 (stdTube (s, 1))).2 - 1‖ := by
    by_contra hlt
    push Not at hlt
    nlinarith [mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ 41 * Real.sqrt 3 / 10)]
  rw [nodeTwoLevel_im_eq, im_node_two_sub_one_cube]
  nlinarith [mul_le_mul_of_nonneg_left hs2 (by linarith : (0 : ℝ) ≤ Real.sqrt 3)]

/-- Minus the collapse is not `1` off the real axis. -/
theorem neg_wedgeCollapse_ne_one {u : ℂ} (h : u.im ≠ 0) : -wedgeCollapse u ≠ 1 := by
  intro h1
  have h2 : wedgeCollapse u = -1 := by rw [← h1, neg_neg]
  exact h (wedgeCollapse_eq_neg_one_iff.1 h2).2

/-- The cone function at slot `0` is `1` along the parallel for `s` between `-140°` and `80°`,
modulo `360°`. -/
theorem wedgeCollapse_nodeTwoLevel_eq_one {s : ℝ} (k : ℤ)
    (h1 : -(7 * Real.pi / 9) + 2 * Real.pi * k ≤ s)
    (h2 : s ≤ 4 * Real.pi / 9 + 2 * Real.pi * k) : wedgeCollapse (nodeTwoLevel s) = 1 :=
  wedgeCollapse_of_re_nonneg (nodeTwoLevel_re_nonneg k h1 h2)

/-- The cone function at slot `1` is `1` along the parallel for `-s` between `-140°` and `80°`,
modulo `360°`. -/
theorem wedgeCollapse_conj_nodeTwoLevel_eq_one {s : ℝ} (k : ℤ)
    (h1 : -(7 * Real.pi / 9) + 2 * Real.pi * k ≤ -s)
    (h2 : -s ≤ 4 * Real.pi / 9 + 2 * Real.pi * k) :
    wedgeCollapse ((starRingEnd ℂ) (nodeTwoLevel (-s))) = 1 :=
  wedgeCollapse_of_re_nonneg (by rw [Complex.conj_re]; exact nodeTwoLevel_re_nonneg k h1 h2)

/-! ### Values of the cosine -/

/-- The cosine decreases with the absolute value of the angle, up to `π`. -/
theorem cos_le_cos_of_abs_le {x y : ℝ} (hy : y ≤ Real.pi) (h : |x| ≤ y) :
    Real.cos y ≤ Real.cos x := by
  rw [← Real.cos_abs x]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) hy h

/-- The cosine decreases with the absolute value of the angle, up to `π`. -/
theorem cos_le_cos_of_le_abs {x y : ℝ} (hx : 0 ≤ x) (hy : |y| ≤ Real.pi) (h : x ≤ |y|) :
    Real.cos y ≤ Real.cos x := by
  rw [← Real.cos_abs y]
  exact Real.cos_le_cos_of_nonneg_of_le_pi hx hy h

/-- For `0 ≤ x ≤ hi` the cosine of `x` is at least `1 - hi² / 2`. -/
private theorem le_cos_of_le {x hi : ℝ} (h0 : 0 ≤ x) (h : x ≤ hi) :
    1 - hi ^ 2 / 2 ≤ Real.cos x := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := x)
  have h2 : x ^ 2 ≤ hi ^ 2 := pow_le_pow_left₀ h0 h 2
  linarith

/-- For `0 ≤ lo ≤ x ≤ hi ≤ 1` the cosine of `x` is at most `1 - lo² / 2 + (5/96) hi⁴`. -/
private theorem cos_le_of_le {x lo hi : ℝ} (h0 : 0 ≤ lo) (h1 : lo ≤ x) (h2 : x ≤ hi)
    (h3 : hi ≤ 1) : Real.cos x ≤ 1 - lo ^ 2 / 2 + hi ^ 4 * (5 / 96) := by
  have hx : 0 ≤ x := h0.trans h1
  have h4 := (abs_le.1 (Real.cos_bound (x := x) (by rw [abs_of_nonneg hx]; linarith))).2
  rw [abs_of_nonneg hx] at h4
  have h5 : lo ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h6 : x ^ 4 ≤ hi ^ 4 := pow_le_pow_left₀ hx h2 4
  linarith

/-- At `20°` the frame point lies inside the collar of the wall. -/
theorem cos_twenty : 4753 / 5248 ≤ Real.cos (20 * Real.pi / 180) := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  norm_num at h1 h2
  have h3 := le_cos_of_le (x := 20 * Real.pi / 180) (hi := 35 / 100) (by linarith) (by linarith)
  norm_num at h3
  linarith

/-- At `34°` the frame point lies in the inner collar, inside the wall. -/
theorem cos_thirty_four :
    4177 / 5248 < Real.cos (34 * Real.pi / 180) ∧ Real.cos (34 * Real.pi / 180) ≤ 4481 / 5248 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  norm_num at h1 h2
  have h3 := le_cos_of_le (x := 34 * Real.pi / 180) (hi := 595 / 1000) (by linarith)
    (by linarith)
  have h4 := cos_le_of_le (x := 34 * Real.pi / 180) (lo := 593 / 1000) (hi := 595 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  norm_num at h3 h4
  constructor <;> linarith

/-- At `40°` the frame point lies in the inner collar, outside the wall. -/
theorem cos_forty :
    3841 / 5248 ≤ Real.cos (40 * Real.pi / 180) ∧ Real.cos (40 * Real.pi / 180) < 4177 / 5248 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  norm_num at h1 h2
  have h3 := le_cos_of_le (x := 40 * Real.pi / 180) (hi := 7 / 10) (by linarith) (by linarith)
  have h4 := cos_le_of_le (x := 40 * Real.pi / 180) (lo := 697 / 1000) (hi := 7 / 10)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  norm_num at h3 h4
  constructor <;> linarith

/-- At `50°` the frame point lies outside the collar of the wall. -/
theorem cos_fifty : Real.cos (50 * Real.pi / 180) ≤ 3473 / 5248 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  norm_num at h1 h2
  have h4 := cos_le_of_le (x := 50 * Real.pi / 180) (lo := 872 / 1000) (hi := 875 / 1000)
    (by norm_num) (by linarith) (by linarith) (by norm_num)
  norm_num at h4
  linarith

/-- Between `50°` and `310°` the frame point lies outside the collar of the wall. -/
theorem cos_le_of_mem {s : ℝ} (h1 : 50 * Real.pi / 180 ≤ s) (h2 : s ≤ 310 * Real.pi / 180) :
    Real.cos s ≤ 3473 / 5248 := by
  have hpi := Real.pi_pos
  have h3 : Real.cos (13 * Real.pi / 18) ≤ Real.cos (s - Real.pi) := by
    apply cos_le_cos_of_abs_le (by linarith)
    rw [abs_le]
    constructor <;> linarith
  have h4 : Real.cos (13 * Real.pi / 18) = -Real.cos (50 * Real.pi / 180) := by
    rw [← Real.cos_pi_sub]
    congr 1
    ring
  rw [Real.cos_sub_pi, h4] at h3
  linarith [cos_fifty]

end Clasper.TorusY
