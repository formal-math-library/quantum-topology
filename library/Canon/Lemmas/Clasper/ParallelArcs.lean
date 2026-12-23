/-
The six arcs of the parallel of the standard solid torus, seen against the cores of the flat
Y-clasper.
-/
import Canon.Lemmas.Clasper.IcosahedralCocycle

/-!
# The arcs of the standard parallel

The parallel `t ↦ stdTube (t, 1)` is cut into six arcs by the multiples of `π / 3`.  Each arc is
crossed by at most one circle of another core of the flat Y-clasper, and at a crossing the
imaginary part of the level of that core has a definite sign.  The facts are stated in the cosine
and the sine of the parameter.

## Main results

* `Clasper.cos_sin_arc_one` to `Clasper.cos_sin_arc_six`: the cosine and sine on the six arcs.
* `Clasper.re_flipLevel_pos`, `Clasper.im_flipLevel_neg`, `Clasper.im_flipLevel_pos`: the level
  of the other core of the same edge.
* `Clasper.re_levelNext_pos`, `Clasper.re_levelPrev_pos` and their companions: the levels of the
  two other cores at the node.
-/

open Set
open scoped Real

noncomputable section

namespace Clasper

/-! ### The cosine and the sine on the arcs -/

/-- The squares of cosine and sine add up to one. -/
theorem cos_mul_self_add_sin_mul_self (t : ℝ) :
    Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1 := by
  linear_combination Real.sin_sq_add_cos_sq t

/-- The cosine at `2π/3`. -/
theorem cos_two_pi_div_three' : Real.cos (2 * π / 3) = -(1 / 2) := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]

/-- The first arc, `[0, π/3]`. -/
theorem cos_sin_arc_one {t : ℝ} (h : t ∈ Icc 0 (π / 3)) :
    1 / 2 ≤ Real.cos t ∧ 0 ≤ Real.sin t := by
  have hp := Real.pi_pos
  refine ⟨?_, Real.sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2])⟩
  rw [← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi h.1 (by linarith) h.2

/-- The second arc, `[π/3, 2π/3]`. -/
theorem cos_sin_arc_two {t : ℝ} (h : t ∈ Icc (π / 3) (2 * π / 3)) :
    |Real.cos t| ≤ 1 / 2 ∧ 0 ≤ Real.sin t := by
  have hp := Real.pi_pos
  refine ⟨abs_le.2 ⟨?_, ?_⟩, Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [h.1])
    (by linarith [h.2])⟩
  · rw [← cos_two_pi_div_three']
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [h.1]) (by linarith) h.2
  · rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [h.2]) h.1

/-- The third arc, `[2π/3, π]`. -/
theorem cos_sin_arc_three {t : ℝ} (h : t ∈ Icc (2 * π / 3) π) :
    Real.cos t ≤ -(1 / 2) ∧ 0 ≤ Real.sin t := by
  have hp := Real.pi_pos
  refine ⟨?_, Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [h.1]) h.2⟩
  rw [← cos_two_pi_div_three']
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) h.2 h.1

/-- The fourth arc, `[π, 4π/3]`. -/
theorem cos_sin_arc_four {t : ℝ} (h : t ∈ Icc π (4 * π / 3)) :
    Real.cos t ≤ -(1 / 2) ∧ Real.sin t ≤ 0 := by
  obtain ⟨hc, hs⟩ := cos_sin_arc_three (t := 2 * π - t)
    ⟨by linarith [h.2], by linarith [h.1]⟩
  rw [Real.cos_two_pi_sub] at hc
  rw [Real.sin_two_pi_sub] at hs
  exact ⟨hc, by linarith⟩

/-- The fifth arc, `[4π/3, 5π/3]`. -/
theorem cos_sin_arc_five {t : ℝ} (h : t ∈ Icc (4 * π / 3) (5 * π / 3)) :
    |Real.cos t| ≤ 1 / 2 ∧ Real.sin t ≤ 0 := by
  obtain ⟨hc, hs⟩ := cos_sin_arc_two (t := 2 * π - t)
    ⟨by linarith [h.2], by linarith [h.1]⟩
  rw [Real.cos_two_pi_sub] at hc
  rw [Real.sin_two_pi_sub] at hs
  exact ⟨hc, by linarith⟩

/-- The sixth arc, `[5π/3, 2π]`. -/
theorem cos_sin_arc_six {t : ℝ} (h : t ∈ Icc (5 * π / 3) (2 * π)) :
    1 / 2 ≤ Real.cos t ∧ Real.sin t ≤ 0 := by
  obtain ⟨hc, hs⟩ := cos_sin_arc_one (t := 2 * π - t) ⟨by linarith [h.2], by linarith [h.1]⟩
  rw [Real.cos_two_pi_sub] at hc
  rw [Real.sin_two_pi_sub] at hs
  exact ⟨hc, by linarith⟩

/-! ### The parallel -/

/-- The coordinates of a point of the parallel. -/
theorem parallel_coords (t : ℝ) :
    (stdTube (t, (1 : ℂ))).1 = -(Real.sin t * (3 - 4 * (Real.sin t * Real.sin t)) / 4) ∧
      (stdTube (t, (1 : ℂ))).2.re = 1 + 41 / 20 * Real.cos t ∧
        (stdTube (t, (1 : ℂ))).2.im = 41 / 20 * Real.sin t := by
  refine ⟨?_, ?_, ?_⟩
  · show -(Real.sin (3 * t) / 4) - (1 : ℂ).im / 20 = _
    rw [Real.sin_three_mul, Complex.one_im]
    ring
  · show (1 + ((2 + (1 : ℂ).re / 20 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)).re = _
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    norm_num
  · show (1 + ((2 + (1 : ℂ).re / 20 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)).im = _
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    norm_num

/-- A signed distance to a circle of radius `2` is positive outside. -/
theorem sub_two_pos_of_sq {z : ℂ} (h : 4 < z.re * z.re + z.im * z.im) : 0 < ‖z‖ - 2 := by
  have h1 := Complex.sq_norm z
  rw [Complex.normSq_apply] at h1
  nlinarith [norm_nonneg z]

/-- A signed distance to a circle of radius `2` is negative inside. -/
theorem sub_two_neg_of_sq {z : ℂ} (h : z.re * z.re + z.im * z.im < 4) : ‖z‖ - 2 < 0 := by
  have h1 := Complex.sq_norm z
  rw [Complex.normSq_apply] at h1
  nlinarith [norm_nonneg z]

/-- A signed distance to a circle of radius `2` vanishes only on the circle. -/
theorem sq_of_sub_two_eq_zero {z : ℂ} (h : ‖z‖ - 2 = 0) : z.re * z.re + z.im * z.im = 4 := by
  have h1 := Complex.sq_norm z
  rw [show ‖z‖ = 2 by linarith, Complex.normSq_apply] at h1
  linarith

/-- The imaginary part of the cube of a complex number. -/
theorem im_pow_three (z : ℂ) : (z ^ 3).im = z.im * (3 * (z.re * z.re) - z.im * z.im) := by
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_im, Complex.mul_re]
  ring

/-- The level of the other core of the edge along the parallel, in coordinates. -/
theorem flipLevel_eq (t : ℝ) :
    ∃ z : ℂ, z.re = 16 / 5 - 41 / 20 * Real.cos t ∧ z.im = -(41 / 20 * Real.sin t) ∧
      (coreLevel (stdFlip false (stdTube (t, 1)))).re = ‖z‖ - 2 ∧
        (coreLevel (stdFlip false (stdTube (t, 1)))).im =
          -(Real.sin t * (3 - 4 * (Real.sin t * Real.sin t)) / 4) + (z ^ 3).im / 32 := by
  obtain ⟨h1, h2, h3⟩ := parallel_coords t
  refine ⟨(stdFlip false (stdTube (t, 1))).2 - 1, ?_, ?_, rfl, ?_⟩
  · show ((26 / 5 : ℂ) - (stdTube (t, (1 : ℂ))).2 - 1).re = _
    simp [h2]
    ring
  · show ((26 / 5 : ℂ) - (stdTube (t, (1 : ℂ))).2 - 1).im = _
    simp [h3]
  · show (stdFlip false (stdTube (t, (1 : ℂ)))).1 + _ = _
    rw [show (stdFlip false (stdTube (t, (1 : ℂ)))).1 = (stdTube (t, (1 : ℂ))).1 from rfl, h1]

/-- Outside the first and sixth arcs the parallel is outside the circle of the other core. -/
theorem re_flipLevel_pos {t : ℝ} (h : Real.cos t ≤ 1 / 2) :
    0 < (coreLevel (stdFlip false (stdTube (t, 1)))).re := by
  obtain ⟨z, hx, hy, hre, -⟩ := flipLevel_eq t
  rw [hre]
  refine sub_two_pos_of_sq ?_
  rw [hx, hy]
  nlinarith [cos_mul_self_add_sin_mul_self t]

/-- At `t = 0` the parallel is inside the circle of the other core. -/
theorem re_flipLevel_neg {t : ℝ} (h : Real.cos t = 1) :
    (coreLevel (stdFlip false (stdTube (t, 1)))).re < 0 := by
  obtain ⟨z, hx, hy, hre, -⟩ := flipLevel_eq t
  rw [hre]
  refine sub_two_neg_of_sq ?_
  rw [hx, hy, h]
  nlinarith [cos_mul_self_add_sin_mul_self t]

/-- On the first arc the parallel crosses the circle of the other core under it. -/
theorem im_flipLevel_neg {t : ℝ} (hc : 1 / 2 ≤ Real.cos t) (hs : 0 ≤ Real.sin t)
    (h : (coreLevel (stdFlip false (stdTube (t, 1)))).re = 0) :
    (coreLevel (stdFlip false (stdTube (t, 1)))).im < 0 := by
  obtain ⟨z, hx, hy, hre, him⟩ := flipLevel_eq t
  rw [hre] at h
  have h4 := sq_of_sub_two_eq_zero h
  have h1 := cos_mul_self_add_sin_mul_self t
  have ha : 23 / 20 ≤ z.re := by nlinarith
  have ha2 : z.re ≤ 87 / 40 := by linarith
  have hb : z.im < 0 := by
    rcases hs.lt_or_eq with hs | hs
    · linarith
    · exfalso
      rw [hy, ← hs] at h4
      nlinarith
  have hS : Real.sin t * Real.sin t ≤ 3 / 4 := by nlinarith
  rw [him, im_pow_three]
  have h5 : z.im * (3 * (z.re * z.re) - z.im * z.im) < 0 :=
    mul_neg_of_neg_of_pos hb (by nlinarith)
  nlinarith [mul_nonneg hs (by linarith : (0 : ℝ) ≤ 3 - 4 * (Real.sin t * Real.sin t))]

/-- On the sixth arc the parallel crosses the circle of the other core over it. -/
theorem im_flipLevel_pos {t : ℝ} (hc : 1 / 2 ≤ Real.cos t) (hs : Real.sin t ≤ 0)
    (h : (coreLevel (stdFlip false (stdTube (t, 1)))).re = 0) :
    0 < (coreLevel (stdFlip false (stdTube (t, 1)))).im := by
  obtain ⟨z, hx, hy, hre, him⟩ := flipLevel_eq t
  rw [hre] at h
  have h4 := sq_of_sub_two_eq_zero h
  have h1 := cos_mul_self_add_sin_mul_self t
  have ha : 23 / 20 ≤ z.re := by nlinarith
  have ha2 : z.re ≤ 87 / 40 := by linarith
  have hb : 0 < z.im := by
    rcases hs.lt_or_eq with hs | hs
    · linarith
    · exfalso
      rw [hy, hs] at h4
      nlinarith
  have hS : Real.sin t * Real.sin t ≤ 3 / 4 := by nlinarith
  rw [him, im_pow_three]
  have h5 : 0 < z.im * (3 * (z.re * z.re) - z.im * z.im) := mul_pos hb (by nlinarith)
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hs
    (by linarith : (0 : ℝ) ≤ 3 - 4 * (Real.sin t * Real.sin t))]

/-- The level of the next core at the node along the parallel, in coordinates. -/
theorem levelNext_eq (t : ℝ) :
    ∃ z : ℂ, z.re = 3 / 2 + 41 / 20 * Real.cos t ∧
      z.im = 41 / 20 * Real.sin t - Real.sqrt 3 / 2 ∧
      (wallLevel (1, false) (stdTube (t, 1))).re = ‖z‖ - 2 ∧
        (wallLevel (1, false) (stdTube (t, 1))).im =
          -(Real.sin t * (3 - 4 * (Real.sin t * Real.sin t)) / 4) + (z ^ 3).im / 32 := by
  obtain ⟨h1, h2, h3⟩ := parallel_coords t
  refine ⟨(stdTube (t, (1 : ℂ))).2 - slotDir 1, ?_, ?_, re_wallLevel_false 1 _, ?_⟩
  · simp [slotDir_eq_cases, h2]
    ring
  · simp [slotDir_eq_cases, h3]
  · show (stdTube (t, (1 : ℂ))).1 + ((slotDir (-1) * (stdTube (t, (1 : ℂ))).2 - 1) ^ 3).im / 32 = _
    have e : slotDir (-1 : Fin 3) * slotDir 1 = 1 := by rw [← slotDir_add, neg_add_cancel,
        slotDir_zero]
    have e3 : slotDir (-1 : Fin 3) ^ 3 = 1 := by
      rw [pow_succ, pow_two, ← slotDir_add, ← slotDir_add, ← slotDir_zero]
      exact congrArg slotDir (by decide)
    rw [h1, show slotDir (-1) * (stdTube (t, (1 : ℂ))).2 - 1 =
      slotDir (-1) * ((stdTube (t, (1 : ℂ))).2 - slotDir 1) by rw [mul_sub, e], mul_pow, e3,
      one_mul]

/-- The level of the previous core at the node along the parallel, in coordinates. -/
theorem levelPrev_eq (t : ℝ) :
    ∃ z : ℂ, z.re = 3 / 2 + 41 / 20 * Real.cos t ∧
      z.im = 41 / 20 * Real.sin t + Real.sqrt 3 / 2 ∧
      (wallLevel (2, false) (stdTube (t, 1))).re = ‖z‖ - 2 ∧
        (wallLevel (2, false) (stdTube (t, 1))).im =
          -(Real.sin t * (3 - 4 * (Real.sin t * Real.sin t)) / 4) + (z ^ 3).im / 32 := by
  obtain ⟨h1, h2, h3⟩ := parallel_coords t
  refine ⟨(stdTube (t, (1 : ℂ))).2 - slotDir 2, ?_, ?_, re_wallLevel_false 2 _, ?_⟩
  · simp [slotDir_eq_cases, h2]
    ring
  · simp [slotDir_eq_cases, h3]
  · show (stdTube (t, (1 : ℂ))).1 + ((slotDir (-2) * (stdTube (t, (1 : ℂ))).2 - 1) ^ 3).im / 32 = _
    have e : slotDir (-2 : Fin 3) * slotDir 2 = 1 := by rw [← slotDir_add, neg_add_cancel,
        slotDir_zero]
    have e3 : slotDir (-2 : Fin 3) ^ 3 = 1 := by
      rw [pow_succ, pow_two, ← slotDir_add, ← slotDir_add, ← slotDir_zero]
      exact congrArg slotDir (by decide)
    rw [h1, show slotDir (-2) * (stdTube (t, (1 : ℂ))).2 - 1 =
      slotDir (-2) * ((stdTube (t, (1 : ℂ))).2 - slotDir 2) by rw [mul_sub, e], mul_pow, e3,
      one_mul]

private theorem sqrt_three_bounds :
    Real.sqrt 3 * Real.sqrt 3 = 3 ∧ 1732 / 1000 < Real.sqrt 3 ∧ Real.sqrt 3 < 1733 / 1000 :=
  ⟨Real.mul_self_sqrt (by norm_num), Real.lt_sqrt_of_sq_lt (by norm_num),
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

/-- Where the cosine is at least `-1/2` and the sine at most `0`, or the cosine at least `1/2`,
the parallel is outside the next circle. -/
theorem re_levelNext_pos {t : ℝ}
    (h : (Real.sin t ≤ 0 ∧ -(1 / 2) ≤ Real.cos t) ∨ 1 / 2 ≤ Real.cos t) :
    0 < (wallLevel (1, false) (stdTube (t, 1))).re := by
  obtain ⟨z, hx, hy, hre, -⟩ := levelNext_eq t
  obtain ⟨hr, hr1, hr2⟩ := sqrt_three_bounds
  have h1 := cos_mul_self_add_sin_mul_self t
  rw [hre]
  refine sub_two_pos_of_sq ?_
  rw [hx, hy]
  rcases h with ⟨hs, hc⟩ | hc
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hs (Real.sqrt_nonneg 3)]
  · nlinarith [sq_nonneg (Real.sin t - Real.sqrt 3 / 2)]

/-- Where the cosine is at least `-1/2` and the sine at least `0`, or the cosine at least `1/2`,
the parallel is outside the previous circle. -/
theorem re_levelPrev_pos {t : ℝ}
    (h : (0 ≤ Real.sin t ∧ -(1 / 2) ≤ Real.cos t) ∨ 1 / 2 ≤ Real.cos t) :
    0 < (wallLevel (2, false) (stdTube (t, 1))).re := by
  obtain ⟨z, hx, hy, hre, -⟩ := levelPrev_eq t
  obtain ⟨hr, hr1, hr2⟩ := sqrt_three_bounds
  have h1 := cos_mul_self_add_sin_mul_self t
  rw [hre]
  refine sub_two_pos_of_sq ?_
  rw [hx, hy]
  rcases h with ⟨hs, hc⟩ | hc
  · nlinarith [mul_nonneg hs (Real.sqrt_nonneg 3)]
  · nlinarith [sq_nonneg (Real.sin t + Real.sqrt 3 / 2)]

/-- On the third arc the parallel is inside the next circle. -/
theorem re_levelNext_neg {t : ℝ} (hc : Real.cos t ≤ -(1 / 2)) (hs : 0 ≤ Real.sin t) :
    (wallLevel (1, false) (stdTube (t, 1))).re < 0 := by
  obtain ⟨z, hx, hy, hre, -⟩ := levelNext_eq t
  obtain ⟨hr, hr1, hr2⟩ := sqrt_three_bounds
  have h1 := cos_mul_self_add_sin_mul_self t
  rw [hre]
  refine sub_two_neg_of_sq ?_
  rw [hx, hy]
  rcases le_or_gt (Real.cos t) (-(87 / 100)) with h | h
  · nlinarith [mul_nonneg hs (Real.sqrt_nonneg 3)]
  · have h2 : 49 / 100 ≤ Real.sin t := by nlinarith
    nlinarith

/-- On the fourth arc the parallel is inside the previous circle. -/
theorem re_levelPrev_neg {t : ℝ} (hc : Real.cos t ≤ -(1 / 2)) (hs : Real.sin t ≤ 0) :
    (wallLevel (2, false) (stdTube (t, 1))).re < 0 := by
  obtain ⟨z, hx, hy, hre, -⟩ := levelPrev_eq t
  obtain ⟨hr, hr1, hr2⟩ := sqrt_three_bounds
  have h1 := cos_mul_self_add_sin_mul_self t
  rw [hre]
  refine sub_two_neg_of_sq ?_
  rw [hx, hy]
  rcases le_or_gt (Real.cos t) (-(87 / 100)) with h | h
  · nlinarith [mul_nonpos_of_nonpos_of_nonneg hs (Real.sqrt_nonneg 3)]
  · have h2 : Real.sin t ≤ -(49 / 100) := by nlinarith
    nlinarith

/-- On the second and fourth arcs the parallel crosses the next circle over the core. -/
theorem im_levelNext_pos {t : ℝ}
    (hts : (|Real.cos t| ≤ 1 / 2 ∧ 0 ≤ Real.sin t) ∨ (Real.cos t ≤ -(1 / 2) ∧ Real.sin t ≤ 0))
    (h : (wallLevel (1, false) (stdTube (t, 1))).re = 0) :
    0 < (wallLevel (1, false) (stdTube (t, 1))).im := by
  obtain ⟨z, hx, hy, hre, him⟩ := levelNext_eq t
  obtain ⟨hr, hr1, hr2⟩ := sqrt_three_bounds
  have h1 := cos_mul_self_add_sin_mul_self t
  rw [hre] at h
  have h4 := sq_of_sub_two_eq_zero h
  rw [him, im_pow_three]
  rcases hts with ⟨hc, hs⟩ | ⟨hc, hs⟩
  · obtain ⟨hc1, hc2⟩ := abs_le.1 hc
    have hS : 3 / 4 ≤ Real.sin t * Real.sin t := by nlinarith
    have hS1 : Real.sin t ≤ 1 := Real.sin_le_one t
    have hS2 : 866 / 1000 ≤ Real.sin t := by nlinarith
    have hb : 9 / 10 ≤ z.im := by linarith
    have hb2 : z.im ≤ 119 / 100 := by linarith
    have ha : 1 < z.re := by nlinarith
    have h5 : 0 < z.im * (3 * (z.re * z.re) - z.im * z.im) :=
      mul_pos (by linarith) (by nlinarith)
    nlinarith [mul_nonneg hs (by linarith : (0 : ℝ) ≤ 4 * (Real.sin t * Real.sin t) - 3)]
  · have hS : Real.sin t * Real.sin t ≤ 3 / 4 := by nlinarith
    have hb : z.im < 0 := by linarith
    have hc1 : -1 ≤ Real.cos t := Real.neg_one_le_cos t
    have h5 : 0 < z.im * (3 * (z.re * z.re) - z.im * z.im) :=
      mul_pos_of_neg_of_neg hb (by nlinarith)
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hs
      (by linarith : (0 : ℝ) ≤ 3 - 4 * (Real.sin t * Real.sin t))]

/-- On the third and fifth arcs the parallel crosses the previous circle under the core. -/
theorem im_levelPrev_neg {t : ℝ}
    (hts : (|Real.cos t| ≤ 1 / 2 ∧ Real.sin t ≤ 0) ∨ (Real.cos t ≤ -(1 / 2) ∧ 0 ≤ Real.sin t))
    (h : (wallLevel (2, false) (stdTube (t, 1))).re = 0) :
    (wallLevel (2, false) (stdTube (t, 1))).im < 0 := by
  obtain ⟨z, hx, hy, hre, him⟩ := levelPrev_eq t
  obtain ⟨hr, hr1, hr2⟩ := sqrt_three_bounds
  have h1 := cos_mul_self_add_sin_mul_self t
  rw [hre] at h
  have h4 := sq_of_sub_two_eq_zero h
  rw [him, im_pow_three]
  rcases hts with ⟨hc, hs⟩ | ⟨hc, hs⟩
  · obtain ⟨hc1, hc2⟩ := abs_le.1 hc
    have hS : 3 / 4 ≤ Real.sin t * Real.sin t := by nlinarith
    have hS1 : -1 ≤ Real.sin t := Real.neg_one_le_sin t
    have hS2 : Real.sin t ≤ -(866 / 1000) := by nlinarith
    have hb : z.im ≤ -(9 / 10) := by linarith
    have hb2 : -(119 / 100) ≤ z.im := by linarith
    have ha : 1 < z.re := by nlinarith
    have h5 : z.im * (3 * (z.re * z.re) - z.im * z.im) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by nlinarith)
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hs
      (by linarith : (0 : ℝ) ≤ 4 * (Real.sin t * Real.sin t) - 3)]
  · have hS : Real.sin t * Real.sin t ≤ 3 / 4 := by nlinarith
    have hb : 0 < z.im := by linarith
    have hc1 : -1 ≤ Real.cos t := Real.neg_one_le_cos t
    have h5 : z.im * (3 * (z.re * z.re) - z.im * z.im) < 0 :=
      mul_neg_of_pos_of_neg hb (by nlinarith)
    nlinarith [mul_nonneg hs (by linarith : (0 : ℝ) ≤ 3 - 4 * (Real.sin t * Real.sin t))]

/-- The parallel is outside the circle of its own core. -/
theorem re_coreLevel_parallel (t : ℝ) : (coreLevel (stdTube (t, 1))).re = 1 / 20 := by
  rw [coreLevel_stdTube_re t (by norm_num)]
  norm_num

/-- The parallel is outside the circles of the leaves of the other slots. -/
theorem re_leafLevel_pos {n : Fin 3} (hn : n ≠ 0) (t : ℝ) :
    0 < (wallLevel (n, true) (stdTube (t, 1))).re := by
  rw [re_wallLevel_true]
  refine sub_two_pos_of_sq ?_
  obtain ⟨-, h2, h3⟩ := parallel_coords t
  obtain ⟨hr, hr1, hr2⟩ := sqrt_three_bounds
  have h1 := cos_mul_self_add_sin_mul_self t
  have hre := slotDir_re_of_ne_zero hn
  have him : (slotDir n).im * (slotDir n).im = 3 / 4 := by
    rw [slotDir_eq_cases n]
    fin_cases n
    · exact absurd rfl hn
    · show Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 3 / 4
      linarith
    · show -(Real.sqrt 3 / 2) * -(Real.sqrt 3 / 2) = 3 / 4
      linarith
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, h2, h3, hre]
  norm_num
  nlinarith [sq_nonneg (Real.cos t + 1), sq_nonneg (Real.sin t - (slotDir n).im),
    sq_nonneg (Real.sin t + (slotDir n).im)]

end Clasper
