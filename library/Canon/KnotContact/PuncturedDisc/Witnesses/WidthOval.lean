/-
A plane oval given by its support function, with its two axes and their degrees.
-/
import Canon.KnotContact.Conormal
import Canon.Lemmas.KnotContact.Oval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# An oval with a polynomial support function

The tangent line of `KnotContact.RigidDiscs.widthOval` with the unit normal `(cos t, sin t, 0)` has
the distance `3 cos² t + 2 sin² t` from the origin and touches the curve at the parameter `t`.  The
curve is symmetric, so its tangent lines at `t` and `t + π` are parallel.

## Main definitions

* `KnotContact.RigidDiscs.widthOval`: the knot.
* `KnotContact.RigidDiscs.longWidth`, `KnotContact.RigidDiscs.shortWidth`: the chords along its
  axes, of the lengths six and four and the degrees two and one.
-/

noncomputable section

namespace KnotContact.RigidDiscs

open scoped RealInnerProductSpace ContDiff Manifold
open Real

/-- The curve `(cos t (3 + sin² t), sin t (2 - cos² t), 0)`. -/
def widthCurve (t : ℝ) : Space :=
  !₂[cos t * (3 + sin t ^ 2), sin t * (2 - cos t ^ 2), 0]

theorem hasDerivAt_widthCurve (t : ℝ) : HasDerivAt widthCurve
    !₂[-((1 + 3 * sin t ^ 2) * sin t), (1 + 3 * sin t ^ 2) * cos t, 0] t := by
  have hs := hasDerivAt_sin t
  have hc := hasDerivAt_cos t
  refine hasDerivAt_vec ((hc.mul ((hs.pow 2).const_add 3)).congr_deriv ?_)
    ((hs.mul ((hc.pow 2).const_sub 2)).congr_deriv ?_) (hasDerivAt_const t 0)
  · simp
    linear_combination 2 * sin t * sin_sq_add_cos_sq t
  · simp
    linear_combination (-cos t) * sin_sq_add_cos_sq t

theorem deriv_deriv_widthCurve (t : ℝ) : deriv (deriv widthCurve) t =
    !₂[-(cos t * (1 + 9 * sin t ^ 2)), sin t * (6 * cos t ^ 2 - 1 - 3 * sin t ^ 2), 0] := by
  rw [show deriv widthCurve = fun u =>
      !₂[-((1 + 3 * sin u ^ 2) * sin u), (1 + 3 * sin u ^ 2) * cos u, 0] from
    funext fun u => (hasDerivAt_widthCurve u).deriv]
  have hs := hasDerivAt_sin t
  have hc := hasDerivAt_cos t
  have h := ((hs.pow 2).const_mul 3).const_add 1
  refine (hasDerivAt_vec ((h.mul hs).neg.congr_deriv ?_) ((h.mul hc).congr_deriv ?_)
    (hasDerivAt_const t 0)).deriv
  · simp
    ring
  · simp
    ring

theorem contDiff_widthCurve : ContDiff ℝ ∞ widthCurve :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp
    (contDiff_pi.2 fun i => by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val] <;> fun_prop)

/-- The knot along this curve. -/
def widthOval : SpaceKnot :=
  Knot.Link.ofContDiff (fun _ => widthCurve) (fun _ => contDiff_widthCurve)
    (fun _ t => by simp [widthCurve, cos_add_two_pi, sin_add_two_pi])
    (fun _ t h => by
      rw [(hasDerivAt_widthCurve t).deriv] at h
      have h0 : 1 + 3 * sin t ^ 2 ≠ 0 := by positivity
      have hs : sin t = 0 := by simpa [h0] using congrArg (fun v : Space => v 0) h
      have hc : cos t = 0 := by simpa [h0] using congrArg (fun v : Space => v 1) h
      simpa [hs, hc] using sin_sq_add_cos_sq t)
    (fun i j s t h => by
      refine ⟨Subsingleton.elim i j, ?_⟩
      have hx : cos s * (3 + sin s ^ 2) = cos t * (3 + sin t ^ 2) := by
        simpa [widthCurve] using congrArg (fun v : Space => v 0) h
      have hy : sin s * (2 - cos s ^ 2) = sin t * (2 - cos t ^ 2) := by
        simpa [widthCurve] using congrArg (fun v : Space => v 1) h
      have h1 := sin_sq_add_cos_sq s
      have h2 := sin_sq_add_cos_sq t
      have hc : cos s = cos t := by
        have h3 : (cos s - cos t) * (4 - (cos s ^ 2 + cos s * cos t + cos t ^ 2)) = 0 := by
          linear_combination hx - cos s * h1 + cos t * h2
        refine sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right fun h4 => ?_)
        nlinarith [sq_nonneg (cos s - cos t), sq_nonneg (sin s), sq_nonneg (sin t)]
      rw [hc] at hy
      have hs : sin s = sin t := mul_right_cancel₀ (by nlinarith [sq_nonneg (sin t)]) hy
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
        (Real.Angle.cos_sin_inj hc hs : (s : Real.Angle) = t)
      exact ⟨k, by linarith⟩)

theorem widthOval_apply : widthOval 0 = widthCurve := rfl

/-- The chord along the long axis, from `(-3, 0, 0)`. -/
def longWidth : ReebChord widthOval where
  start := (!₂[-3, 0, 0], !₂[1, 0, 0])
  length := 6
  length_pos := by norm_num
  start_mem := ⟨π, by simp [widthOval_apply, widthCurve], norm_vec_eq_one (by ring),
    by rw [widthOval_apply, (hasDerivAt_widthCurve _).deriv, inner_vec]; simp⟩
  finish_mem := ⟨0,
    by ext i; fin_cases i <;> simp [reebFlow, widthOval_apply, widthCurve]; norm_num,
    norm_vec_eq_one (by ring),
    by rw [reebFlow, widthOval_apply, (hasDerivAt_widthCurve _).deriv, inner_vec]; simp⟩

/-- The chord along the short axis, from `(0, -2, 0)`. -/
def shortWidth : ReebChord widthOval where
  start := (!₂[0, -2, 0], !₂[0, 1, 0])
  length := 4
  length_pos := by norm_num
  start_mem := ⟨-(π / 2), by simp [widthOval_apply, widthCurve], norm_vec_eq_one (by ring),
    by rw [widthOval_apply, (hasDerivAt_widthCurve _).deriv, inner_vec]; simp⟩
  finish_mem := ⟨π / 2,
    by ext i; fin_cases i <;> simp [reebFlow, widthOval_apply, widthCurve]; norm_num,
    norm_vec_eq_one (by ring),
    by rw [reebFlow, widthOval_apply, (hasDerivAt_widthCurve _).deriv, inner_vec]; simp⟩

/-- A parameter of a point of the curve gives back the point. -/
theorem widthCurve_parameter {q : Space} (h : ∃ t, widthCurve t = q) :
    widthCurve (parameter widthOval q) = q :=
  Function.invFun_eq h

/-- The degree of the long axis is two. -/
theorem degree_longWidth : longWidth.degree = 2 := by
  have hpar : ∀ x : ℝ, x ^ 2 = 9 → (∃ t, widthCurve t = !₂[x, 0, 0]) →
      cos (parameter widthOval !₂[x, 0, 0]) = x / 3 ∧
        sin (parameter widthOval !₂[x, 0, 0]) = 0 := by
    intro x hx hex
    have h := widthCurve_parameter hex
    set t := parameter widthOval !₂[x, 0, 0]
    have a : cos t * (3 + sin t ^ 2) = x := by
      simpa [widthCurve] using congrArg (fun v : Space => v 0) h
    have b : sin t * (2 - cos t ^ 2) = 0 := by
      simpa [widthCurve] using congrArg (fun v : Space => v 1) h
    have hs : sin t = 0 := (mul_eq_zero.1 b).resolve_right
      (by nlinarith [sin_sq_add_cos_sq t, sq_nonneg (sin t)])
    exact ⟨by rw [hs] at a; linarith, hs⟩
  have e1 : longWidth.finish.1 = !₂[3, 0, 0] := by
    ext i
    fin_cases i <;> norm_num [ReebChord.finish, longWidth, reebFlow]
  obtain ⟨c1, s1⟩ := hpar (-3) (by norm_num) ⟨π, by simp [widthCurve]⟩
  obtain ⟨c2, s2⟩ := hpar 3 (by norm_num) ⟨0, by simp [widthCurve]⟩
  simp [ReebChord.degree, ReebChord.hessian, e1, show longWidth.start.1 = !₂[-3, 0, 0] from rfl,
    widthOval_apply, (hasDerivAt_widthCurve _).deriv, deriv_deriv_widthCurve, c1, s1, c2, s2,
    inner_sub_left, inner_vec, Matrix.det_fin_two_of, Matrix.trace_fin_two_of,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  norm_num

/-- The degree of the short axis is one. -/
theorem degree_shortWidth : shortWidth.degree = 1 := by
  have hpar : ∀ y : ℝ, y ^ 2 = 4 → (∃ t, widthCurve t = !₂[0, y, 0]) →
      cos (parameter widthOval !₂[0, y, 0]) = 0 ∧
        sin (parameter widthOval !₂[0, y, 0]) = y / 2 := by
    intro y hy hex
    have h := widthCurve_parameter hex
    set t := parameter widthOval !₂[0, y, 0]
    have a : cos t * (3 + sin t ^ 2) = 0 := by
      simpa [widthCurve] using congrArg (fun v : Space => v 0) h
    have b : sin t * (2 - cos t ^ 2) = y := by
      simpa [widthCurve] using congrArg (fun v : Space => v 1) h
    have hc : cos t = 0 := (mul_eq_zero.1 a).resolve_right (by positivity)
    exact ⟨hc, by rw [hc] at b; linarith⟩
  have e1 : shortWidth.finish.1 = !₂[0, 2, 0] := by
    ext i
    fin_cases i <;> norm_num [ReebChord.finish, shortWidth, reebFlow]
  obtain ⟨c1, s1⟩ := hpar (-2) (by norm_num) ⟨-(π / 2), by simp [widthCurve]⟩
  obtain ⟨c2, s2⟩ := hpar 2 (by norm_num) ⟨π / 2, by simp [widthCurve]⟩
  simp [ReebChord.degree, ReebChord.hessian, e1, show shortWidth.start.1 = !₂[0, -2, 0] from rfl,
    widthOval_apply, (hasDerivAt_widthCurve _).deriv, deriv_deriv_widthCurve, c1, s1, c2, s2,
    inner_sub_left, inner_vec, Matrix.det_fin_two_of, Matrix.trace_fin_two_of,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  norm_num

end KnotContact.RigidDiscs

end
