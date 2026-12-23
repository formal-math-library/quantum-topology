/-
A smooth stadium in the complex plane.
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth stadium

The curves `r e / shape (re e)`, for `e` on the unit circle, are smooth closed curves round `0`
with two straight vertical sides: where such a curve is at height at most `π / 2` its real part is
`r` or `-r`, if `r ≥ 6 / 5`.

## Main definitions

* `Export.BoxClosure.shape`: the smooth function that is the absolute value from `3 / 5` on.
* `Export.BoxClosure.stadium r e`: the point of the stadium of half-width `r` in direction `e`.

## Main results

* `Export.BoxClosure.re_stadium_eq`: the sides are straight.
* `Export.BoxClosure.stadium_div_norm`: every point of the sides is on the stadium.
-/

noncomputable section

open Complex
open scoped ContDiff

namespace Export.BoxClosure

/-- The smooth step from `1 / 2` to `3 / 5`. -/
def step (u : ℝ) : ℝ :=
  Real.smoothTransition (10 * u - 5)

/-- The absolute value where it is at least `3 / 5`, and `3 / 5` near `0`. -/
def shape (u : ℝ) : ℝ :=
  step u * u - step (-u) * u + (1 - step u - step (-u)) * (3 / 5)

theorem contDiff_shape : ContDiff ℝ ∞ shape := by
  have h : ContDiff ℝ ∞ step := Real.smoothTransition.contDiff.comp (by fun_prop)
  have h' : ContDiff ℝ ∞ fun u => step (-u) := h.comp contDiff_neg
  exact ((h.mul contDiff_id).sub (h'.mul contDiff_id)).add
    (((contDiff_const.sub h).sub h').mul contDiff_const)

theorem shape_neg (u : ℝ) : shape (-u) = shape u := by
  simp only [shape, neg_neg]
  ring

private theorem shape_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    shape u = step u * u + (1 - step u) * (3 / 5) := by
  have h : step (-u) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [shape, h]
  ring

private theorem shape_aux {u : ℝ} (hu : 0 ≤ u) :
    (3 / 5 ≤ u → shape u = u) ∧ u ≤ shape u ∧ (u ≤ 3 / 5 → shape u ≤ 3 / 5) ∧ 1 / 2 ≤ shape u := by
  have h0 : 0 ≤ step u := Real.smoothTransition.nonneg _
  have h1 : step u ≤ 1 := Real.smoothTransition.le_one _
  rw [shape_of_nonneg hu]
  rcases le_or_gt (3 / 5) u with h | h
  · have h2 : step u = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [h2]
    refine ⟨fun _ => by ring, by linarith, fun h' => by linarith, by linarith⟩
  · refine ⟨fun h' => by linarith, by nlinarith, fun _ => by nlinarith, ?_⟩
    rcases le_or_gt u (1 / 2) with h' | h'
    · have h2 : step u = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [h2]
      linarith
    · nlinarith

theorem shape_abs (u : ℝ) : shape |u| = shape u := by
  rcases abs_cases u with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  exact shape_neg u

theorem shape_of_le {u : ℝ} (h : 3 / 5 ≤ |u|) : shape u = |u| := by
  rw [← shape_abs, (shape_aux (abs_nonneg u)).1 h]

theorem abs_le_shape (u : ℝ) : |u| ≤ shape u := by
  rw [← shape_abs]
  exact (shape_aux (abs_nonneg u)).2.1

theorem shape_le {u : ℝ} (h : |u| ≤ 3 / 5) : shape u ≤ 3 / 5 := by
  rw [← shape_abs]
  exact (shape_aux (abs_nonneg u)).2.2.1 h

theorem half_le_shape (u : ℝ) : 1 / 2 ≤ shape u := by
  rw [← shape_abs]
  exact (shape_aux (abs_nonneg u)).2.2.2

theorem shape_pos (u : ℝ) : 0 < shape u :=
  lt_of_lt_of_le (by norm_num) (half_le_shape u)

/-- The point in direction `e` of the stadium whose sides have real part `r` and `-r`. -/
def stadium (r : ℝ) (e : ℂ) : ℂ :=
  ((r / shape e.re : ℝ) : ℂ) * e

theorem norm_stadium {r : ℝ} (hr : 0 ≤ r) {e : ℂ} (he : ‖e‖ = 1) :
    ‖stadium r e‖ = r / shape e.re := by
  rw [stadium, norm_mul, he, mul_one, norm_real,
    Real.norm_of_nonneg (div_nonneg hr (shape_pos _).le)]

/-- A point other than `0` is on one stadium, in one direction. -/
theorem stadium_injective {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') {e e' : ℂ} (he : ‖e‖ = 1)
    (he' : ‖e'‖ = 1) (h : stadium r e = stadium r' e') : r = r' ∧ e = e' := by
  have h1 : r / shape e.re = r' / shape e'.re := by
    rw [← norm_stadium hr.le he, h, norm_stadium hr'.le he']
  have h2 : ((r' / shape e'.re : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (div_pos hr' (shape_pos _)).ne'
  have h3 : e = e' := by
    rw [stadium, stadium, h1] at h
    exact mul_left_cancel₀ h2 h
  subst h3
  exact ⟨(div_left_inj' (shape_pos _).ne').1 h1, rfl⟩

/-- A stadium is within the circle of twice its half-width. -/
theorem norm_stadium_le {r : ℝ} (hr : 0 ≤ r) {e : ℂ} (he : ‖e‖ = 1) :
    ‖stadium r e‖ ≤ 2 * r := by
  rw [norm_stadium hr he, div_le_iff₀ (shape_pos _)]
  nlinarith [half_le_shape e.re]

theorem re_stadium (r : ℝ) (e : ℂ) : (stadium r e).re = r / shape e.re * e.re := by
  rw [stadium, re_ofReal_mul]

theorem im_stadium (r : ℝ) (e : ℂ) : (stadium r e).im = r / shape e.re * e.im := by
  rw [stadium, im_ofReal_mul]

/-- A stadium is between its sides. -/
theorem abs_re_stadium_le {r : ℝ} (hr : 0 ≤ r) (e : ℂ) : |(stadium r e).re| ≤ r := by
  rw [re_stadium, abs_mul, abs_of_nonneg (div_nonneg hr (shape_pos _).le), div_mul_eq_mul_div,
    div_le_iff₀ (shape_pos _)]
  exact mul_le_mul_of_nonneg_left (abs_le_shape _) hr

/-- Up to height `π / 2` the sides of a stadium are straight. -/
theorem re_stadium_eq {r : ℝ} (hr : 6 / 5 ≤ r) {e : ℂ} (he : ‖e‖ = 1)
    (h : |(stadium r e).im| ≤ Real.pi / 2) : |(stadium r e).re| = r := by
  have hsq : e.re ^ 2 + e.im ^ 2 = 1 := by
    have := Complex.sq_norm e
    rw [he, normSq_apply] at this
    linarith
  have hr0 : 0 ≤ r := by linarith
  rcases le_or_gt (3 / 5) |e.re| with h' | h'
  · rw [re_stadium, shape_of_le h', abs_mul, abs_of_nonneg (div_nonneg hr0 (abs_nonneg _)),
      div_mul_cancel₀ _ (by linarith)]
  · exfalso
    have him : 4 / 5 ≤ |e.im| := by
      refine le_of_sq_le_sq ?_ (abs_nonneg _)
      rw [sq_abs]
      nlinarith [sq_abs e.re, abs_nonneg e.re]
    rw [im_stadium, abs_mul, abs_of_nonneg (div_nonneg hr0 (shape_pos _).le)] at h
    have h1 : 2 ≤ r / shape e.re := by
      rw [le_div_iff₀ (shape_pos _)]
      linarith [shape_le h'.le]
    have h2 := Real.pi_lt_d2
    nlinarith

/-- The points of the sides up to height `π / 2` are on the stadium. -/
theorem stadium_div_norm {r : ℝ} (hr : 6 / 5 ≤ r) {z : ℂ} (hz : |z.re| = r)
    (h : |z.im| ≤ Real.pi / 2) : stadium r (z / ‖z‖) = z := by
  have hn : 0 < ‖z‖ := by
    have := abs_re_le_norm z
    linarith
  have hre : (z / ‖z‖).re = z.re / ‖z‖ := div_ofReal_re _ _
  have hle : 3 / 5 ≤ |z.re / ‖z‖| := by
    rw [abs_div, abs_norm, hz, le_div_iff₀ hn]
    have h1 : ‖z‖ ^ 2 = r ^ 2 + |z.im| ^ 2 := by
      rw [Complex.sq_norm, normSq_apply, ← hz, sq_abs, sq_abs]
      ring
    have h2 := Real.pi_lt_d2
    have h3 : |z.im| ≤ 8 / 5 := by linarith
    nlinarith [abs_nonneg z.im, norm_nonneg z]
  rw [stadium, hre, shape_of_le hle, abs_div, abs_norm, hz, div_div_cancel₀ (by linarith)]
  exact mul_div_cancel₀ _ (by exact_mod_cast hn.ne')

end Export.BoxClosure
