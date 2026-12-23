import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Analysis.EuclideanDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The angular form of a link braided about an axis

A link in three-space is braided about the third coordinate axis when the angular velocity
`x y' - y x'` of every component is positive.  Such a link is isotopic to a link whose `i`-th
component has the form `t ↦ (ρ t cos (d t), ρ t sin (d t), ζ t)` for a positive integer `d`
(the number of turns of the component about the axis) and smooth periodic functions `ρ > 0`
and `ζ`: each component is reparametrised by its polar angle.

## Main results

* `Knot.Link.AngularForm.exists_angular_reparam`: a closed plane curve with positive angular
  velocity about the origin can be reparametrised, by an orientation-preserving diffeomorphism of
  the circle, so that its polar angle at the parameter `t` is `d * t`.
* `Knot.Link.exists_reparam_angular_form`, `Knot.Link.exists_angular_form`: the angular form of
  a braided link.
-/

open Real
open scoped ContDiff Manifold

namespace Knot

namespace Link

namespace AngularForm

variable {x y : ℝ → ℝ}

/-- The derivative of a periodic function is periodic. -/
theorem periodic_deriv {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T) :
    Function.Periodic (deriv f) T := by
  intro t
  have h : (fun s => f (s + T)) = f := funext hf
  have h2 := deriv_comp_add_const (f := f) (a := T) (x := t)
  rw [h] at h2
  exact h2.symm

/-- A plane curve with positive angular velocity about the origin avoids the origin. -/
theorem sq_add_sq_pos (hW : ∀ t, 0 < x t * deriv y t - y t * deriv x t) (t : ℝ) :
    0 < x t ^ 2 + y t ^ 2 := by
  have h := hW t
  by_contra hcon
  have h0 : x t ^ 2 + y t ^ 2 = 0 := le_antisymm (not_lt.1 hcon) (by positivity)
  have hx : x t = 0 := by nlinarith [sq_nonneg (x t), sq_nonneg (y t)]
  have hy : y t = 0 := by nlinarith [sq_nonneg (x t), sq_nonneg (y t)]
  rw [hx, hy] at h
  simp at h

/-- The angular velocity `(x y' - y x') / (x² + y²)` of a plane curve about the origin. -/
noncomputable def angVel (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (x t * deriv y t - y t * deriv x t) / (x t ^ 2 + y t ^ 2)

/-- The angular velocity of a smooth curve that avoids the origin is smooth. -/
theorem contDiff_angVel (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hN : ∀ t, 0 < x t ^ 2 + y t ^ 2) : ContDiff ℝ ∞ (angVel x y) := by
  have hx' : ContDiff ℝ ∞ (deriv x) := (contDiff_infty_iff_deriv.1 hx).2
  have hy' : ContDiff ℝ ∞ (deriv y) := (contDiff_infty_iff_deriv.1 hy).2
  unfold angVel
  refine ContDiff.div ?_ ?_ (fun t => (hN t).ne')
  · exact (hx.mul hy').sub (hy.mul hx')
  · exact (hx.pow 2).add (hy.pow 2)

/-- The angular velocity of a curve that turns positively about the origin is positive. -/
theorem angVel_pos (hW : ∀ t, 0 < x t * deriv y t - y t * deriv x t) (t : ℝ) :
    0 < angVel x y t := div_pos (hW t) (sq_add_sq_pos hW t)

/-- The angular velocity of a closed curve is periodic. -/
theorem periodic_angVel (hxp : Function.Periodic x (2 * π)) (hyp : Function.Periodic y (2 * π)) :
    Function.Periodic (angVel x y) (2 * π) := by
  intro t
  unfold angVel
  rw [hxp t, hyp t, periodic_deriv hxp t, periodic_deriv hyp t]

/-- The angle function of a plane curve with the value `θ₀` at the parameter `0`: the primitive
of the angular velocity. -/
noncomputable def angle (x y : ℝ → ℝ) (θ₀ : ℝ) (t : ℝ) : ℝ :=
  θ₀ + ∫ s in (0 : ℝ)..t, angVel x y s

/-- The derivative of the angle function is the angular velocity. -/
theorem hasDerivAt_angle (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hN : ∀ t, 0 < x t ^ 2 + y t ^ 2) (θ₀ t : ℝ) :
    HasDerivAt (angle x y θ₀) (angVel x y t) t := by
  have hc : Continuous (angVel x y) := (contDiff_angVel hx hy hN).continuous
  have := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  exact this.const_add θ₀

/-- The angle function is smooth. -/
theorem contDiff_angle (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hN : ∀ t, 0 < x t ^ 2 + y t ^ 2) (θ₀ : ℝ) :
    ContDiff ℝ ∞ (angle x y θ₀) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (hasDerivAt_angle hx hy hN θ₀ t).differentiableAt, ?_⟩
  have : deriv (angle x y θ₀) = angVel x y :=
    funext fun t => (hasDerivAt_angle hx hy hN θ₀ t).deriv
  rw [this]
  exact contDiff_angVel hx hy hN

/-- The angle function starts at the prescribed value. -/
theorem angle_zero (x y : ℝ → ℝ) (θ₀ : ℝ) : angle x y θ₀ 0 = θ₀ := by
  simp [angle]

/-- Over each period the angle function of a closed curve advances by the same amount. -/
theorem angle_add_two_pi (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hN : ∀ t, 0 < x t ^ 2 + y t ^ 2)
    (hxp : Function.Periodic x (2 * π)) (hyp : Function.Periodic y (2 * π)) (θ₀ t : ℝ) :
    angle x y θ₀ (t + 2 * π) = angle x y θ₀ t + ∫ s in (0 : ℝ)..2 * π, angVel x y s := by
  have hc : Continuous (angVel x y) := (contDiff_angVel hx hy hN).continuous
  unfold angle
  have h1 : (∫ s in (0 : ℝ)..t + 2 * π, angVel x y s) =
      (∫ s in (0 : ℝ)..t, angVel x y s) + ∫ s in t..t + 2 * π, angVel x y s :=
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)).symm
  have h2 := (periodic_angVel hxp hyp).intervalIntegral_add_eq t 0
  rw [zero_add] at h2
  rw [h1, h2]
  ring

/-- The advance of the angle over a period is positive. -/
theorem integral_angVel_pos (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hW : ∀ t, 0 < x t * deriv y t - y t * deriv x t) :
    0 < ∫ s in (0 : ℝ)..2 * π, angVel x y s := by
  have hc : Continuous (angVel x y) := (contDiff_angVel hx hy (sq_add_sq_pos hW)).continuous
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _)
    (fun t _ => angVel_pos hW t) (by positivity)

/-- The coordinate of the point `(x t, y t)` along the direction of angle `Θ t`. -/
noncomputable def radial (x y Θ : ℝ → ℝ) (t : ℝ) : ℝ := x t * cos (Θ t) + y t * sin (Θ t)

/-- The coordinate of the point `(x t, y t)` across the direction of angle `Θ t`. -/
noncomputable def transverse (x y Θ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(x t * sin (Θ t)) + y t * cos (Θ t)

/-- The two coordinates in a rotated frame have the same sum of squares. -/
theorem radial_sq_add_transverse_sq (x y Θ : ℝ → ℝ) (t : ℝ) :
    radial x y Θ t ^ 2 + transverse x y Θ t ^ 2 = x t ^ 2 + y t ^ 2 := by
  unfold radial transverse
  nlinarith [sin_sq_add_cos_sq (Θ t)]

/-- The first coordinate in terms of the coordinates in the rotated frame. -/
theorem x_eq (x y Θ : ℝ → ℝ) (t : ℝ) :
    x t = radial x y Θ t * cos (Θ t) - transverse x y Θ t * sin (Θ t) := by
  unfold radial transverse
  linear_combination (-(x t)) * sin_sq_add_cos_sq (Θ t)

/-- The second coordinate in terms of the coordinates in the rotated frame. -/
theorem y_eq (x y Θ : ℝ → ℝ) (t : ℝ) :
    y t = radial x y Θ t * sin (Θ t) + transverse x y Θ t * cos (Θ t) := by
  unfold radial transverse
  linear_combination (-(y t)) * sin_sq_add_cos_sq (Θ t)

/-- If the frame turns with the angular velocity of the curve, the ratio of the squared
transverse coordinate to the squared distance from the origin has derivative zero. -/
theorem hasDerivAt_transverse_ratio {Θ : ℝ → ℝ} (hx : Differentiable ℝ x)
    (hy : Differentiable ℝ y) (hN : ∀ t, 0 < x t ^ 2 + y t ^ 2)
    (hΘ : ∀ t, HasDerivAt Θ ((x t * deriv y t - y t * deriv x t) / (x t ^ 2 + y t ^ 2)) t)
    (t : ℝ) : HasDerivAt (fun t => transverse x y Θ t ^ 2 / (x t ^ 2 + y t ^ 2)) 0 t := by
  have hx' := (hx t).hasDerivAt
  have hy' := (hy t).hasDerivAt
  have hs := (hΘ t).sin
  have hc := (hΘ t).cos
  have hv : HasDerivAt (transverse x y Θ) _ t := ((hx'.mul hs).neg).add (hy'.mul hc)
  have hNd : HasDerivAt (fun t => x t ^ 2 + y t ^ 2) _ t := (hx'.pow 2).add (hy'.pow 2)
  have h := (hv.pow 2).div hNd (hN t).ne'
  have hne := (hN t).ne'
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply]
  unfold transverse
  field_simp
  ring

/-- If the frame turns with the angular velocity of the curve and the transverse coordinate
vanishes at the parameter `0`, then it vanishes identically. -/
theorem transverse_eq_zero {Θ : ℝ → ℝ} (hx : Differentiable ℝ x) (hy : Differentiable ℝ y)
    (hN : ∀ t, 0 < x t ^ 2 + y t ^ 2)
    (hΘ : ∀ t, HasDerivAt Θ ((x t * deriv y t - y t * deriv x t) / (x t ^ 2 + y t ^ 2)) t)
    (h0 : transverse x y Θ 0 = 0) (t : ℝ) : transverse x y Θ t = 0 := by
  have hd := hasDerivAt_transverse_ratio hx hy hN hΘ
  have hconst := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) t 0
  simp only [h0] at hconst
  have h2 : transverse x y Θ t ^ 2 = 0 := by
    have h := hconst
    rw [zero_pow two_ne_zero, zero_div, div_eq_zero_iff] at h
    rcases h with h | h
    · exact h
    · exact absurd h (hN t).ne'
  exact (pow_eq_zero_iff two_ne_zero).1 h2

/-- If the transverse coordinate vanishes identically and the radial coordinate is positive at
the parameter `0`, then the radial coordinate is positive everywhere. -/
theorem radial_pos {Θ : ℝ → ℝ} (hxc : Continuous x) (hyc : Continuous y) (hΘc : Continuous Θ)
    (hN : ∀ t, 0 < x t ^ 2 + y t ^ 2) (hv : ∀ t, transverse x y Θ t = 0)
    (h0 : 0 < radial x y Θ 0) (t : ℝ) : 0 < radial x y Θ t := by
  have hcont : Continuous (radial x y Θ) := by
    unfold radial
    fun_prop
  have hne : ∀ s, radial x y Θ s ≠ 0 := by
    intro s h
    have h1 := radial_sq_add_transverse_sq x y Θ s
    rw [h, hv s] at h1
    have h2 := hN s
    rw [← h1] at h2
    simp at h2
  by_contra hcon
  have hle : radial x y Θ t ≤ 0 := not_lt.1 hcon
  have hmem : (0 : ℝ) ∈ Set.uIcc (radial x y Θ 0) (radial x y Θ t) := by
    rw [Set.mem_uIcc]
    right
    exact ⟨hle, h0.le⟩
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := 0) (b := t) hcont.continuousOn hmem
  exact hne s hs

/-- The advance of the angle function over a natural number of periods. -/
theorem angle_add_nat_mul (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hN : ∀ t, 0 < x t ^ 2 + y t ^ 2)
    (hxp : Function.Periodic x (2 * π)) (hyp : Function.Periodic y (2 * π)) (θ₀ t : ℝ) (m : ℕ) :
    angle x y θ₀ (t + m * (2 * π)) =
      angle x y θ₀ t + m * ∫ s in (0 : ℝ)..2 * π, angVel x y s := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := angle_add_two_pi hx hy hN hxp hyp θ₀ (t + m * (2 * π))
    rw [ih] at h
    push_cast
    rw [show t + ((m : ℝ) + 1) * (2 * π) = t + m * (2 * π) + 2 * π by ring, h]
    ring

/-- The angle function a natural number of periods earlier. -/
theorem angle_sub_nat_mul (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hN : ∀ t, 0 < x t ^ 2 + y t ^ 2)
    (hxp : Function.Periodic x (2 * π)) (hyp : Function.Periodic y (2 * π)) (θ₀ t : ℝ) (m : ℕ) :
    angle x y θ₀ (t - m * (2 * π)) =
      angle x y θ₀ t - m * ∫ s in (0 : ℝ)..2 * π, angVel x y s := by
  have h := angle_add_nat_mul hx hy hN hxp hyp θ₀ (t - m * (2 * π)) m
  rw [sub_add_cancel] at h
  linarith

/-- The angle function of a curve that turns positively is strictly increasing. -/
theorem strictMono_angle (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hW : ∀ t, 0 < x t * deriv y t - y t * deriv x t) (θ₀ : ℝ) : StrictMono (angle x y θ₀) :=
  strictMono_of_deriv_pos fun t => by
    rw [(hasDerivAt_angle hx hy (sq_add_sq_pos hW) θ₀ t).deriv]
    exact angVel_pos hW t

/-- The angle function of a closed curve that turns positively takes every real value. -/
theorem surjective_angle (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hW : ∀ t, 0 < x t * deriv y t - y t * deriv x t)
    (hxp : Function.Periodic x (2 * π)) (hyp : Function.Periodic y (2 * π)) (θ₀ : ℝ) :
    Function.Surjective (angle x y θ₀) := by
  have hmono := (strictMono_angle hx hy hW θ₀).monotone
  have hc := integral_angVel_pos hx hy hW
  refine (contDiff_angle hx hy (sq_add_sq_pos hW) θ₀).continuous.surjective ?_ ?_
  · refine hmono.tendsto_atTop_atTop fun b => ?_
    obtain ⟨m, hm⟩ := exists_nat_gt ((b - θ₀) / ∫ s in (0 : ℝ)..2 * π, angVel x y s)
    refine ⟨0 + m * (2 * π), ?_⟩
    rw [angle_add_nat_mul hx hy (sq_add_sq_pos hW) hxp hyp, angle_zero]
    rw [div_lt_iff₀ hc] at hm
    linarith
  · refine hmono.tendsto_atBot_atBot fun b => ?_
    obtain ⟨m, hm⟩ := exists_nat_gt ((θ₀ - b) / ∫ s in (0 : ℝ)..2 * π, angVel x y s)
    refine ⟨0 - m * (2 * π), ?_⟩
    rw [angle_sub_nat_mul hx hy (sq_add_sq_pos hW) hxp hyp, angle_zero]
    rw [div_lt_iff₀ hc] at hm
    linarith

/-- The polar angle of a closed plane curve that avoids the origin: there is a smooth function
`Θ` such that the point of parameter `t` lies at the angle `Θ t`, at the distance
`√(x t ^ 2 + y t ^ 2)` from the origin; over a period `Θ` advances by an integer number of full
turns. -/
theorem exists_polar_angle (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hxp : Function.Periodic x (2 * π)) (hyp : Function.Periodic y (2 * π))
    (hN : ∀ t, 0 < x t ^ 2 + y t ^ 2) :
    ∃ (Θ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ Θ ∧ (∀ t, Θ (t + 2 * π) = Θ t + k * (2 * π)) ∧
      ∀ t, x t = √(x t ^ 2 + y t ^ 2) * cos (Θ t) ∧ y t = √(x t ^ 2 + y t ^ 2) * sin (Θ t) := by
  have hxd : Differentiable ℝ x := hx.differentiable (by simp)
  have hyd : Differentiable ℝ y := hy.differentiable (by simp)
  -- the initial angle
  obtain ⟨θ₀, hv0', hu0'⟩ : ∃ θ₀ : ℝ, -(x 0 * sin θ₀) + y 0 * cos θ₀ = 0 ∧
      0 < x 0 * cos θ₀ + y 0 * sin θ₀ := by
    have hz₀ne : (⟨x 0, y 0⟩ : ℂ) ≠ 0 := by
      intro h
      have h1 : x 0 = 0 := congrArg Complex.re h
      have h2 : y 0 = 0 := congrArg Complex.im h
      have := hN 0
      rw [h1, h2] at this
      simp at this
    have hnorm : 0 < ‖(⟨x 0, y 0⟩ : ℂ)‖ := norm_pos_iff.2 hz₀ne
    have hcos0 : cos (Complex.arg ⟨x 0, y 0⟩) = x 0 / ‖(⟨x 0, y 0⟩ : ℂ)‖ :=
      Complex.cos_arg hz₀ne
    have hsin0 : sin (Complex.arg ⟨x 0, y 0⟩) = y 0 / ‖(⟨x 0, y 0⟩ : ℂ)‖ :=
      Complex.sin_arg _
    refine ⟨Complex.arg ⟨x 0, y 0⟩, ?_, ?_⟩
    · rw [hcos0, hsin0]
      field_simp
      ring
    · rw [hcos0, hsin0]
      have : x 0 * (x 0 / ‖(⟨x 0, y 0⟩ : ℂ)‖) + y 0 * (y 0 / ‖(⟨x 0, y 0⟩ : ℂ)‖) =
          (x 0 ^ 2 + y 0 ^ 2) / ‖(⟨x 0, y 0⟩ : ℂ)‖ := by
        field_simp
      rw [this]
      exact div_pos (hN 0) hnorm
  have hΘ0 : angle x y θ₀ 0 = θ₀ := angle_zero x y θ₀
  have hΘd : ∀ t, HasDerivAt (angle x y θ₀) (angVel x y t) t := hasDerivAt_angle hx hy hN θ₀
  have hΘs : ContDiff ℝ ∞ (angle x y θ₀) := contDiff_angle hx hy hN θ₀
  have hv0 : transverse x y (angle x y θ₀) 0 = 0 := by
    unfold transverse
    rw [hΘ0]
    exact hv0'
  have hu0 : 0 < radial x y (angle x y θ₀) 0 := by
    unfold radial
    rw [hΘ0]
    exact hu0'
  have hv : ∀ t, transverse x y (angle x y θ₀) t = 0 :=
    transverse_eq_zero hxd hyd hN hΘd hv0
  have hu : ∀ t, 0 < radial x y (angle x y θ₀) t :=
    radial_pos hx.continuous hy.continuous hΘs.continuous hN hv hu0
  have hrad : ∀ t, radial x y (angle x y θ₀) t = √(x t ^ 2 + y t ^ 2) := by
    intro t
    have h1 := radial_sq_add_transverse_sq x y (angle x y θ₀) t
    rw [hv t] at h1
    rw [← h1, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (hu t).le]
  have hxe : ∀ t, x t = √(x t ^ 2 + y t ^ 2) * cos (angle x y θ₀ t) := by
    intro t
    have h := x_eq x y (angle x y θ₀) t
    rw [hv t, hrad t, zero_mul, sub_zero] at h
    exact h
  have hye : ∀ t, y t = √(x t ^ 2 + y t ^ 2) * sin (angle x y θ₀ t) := by
    intro t
    have h := y_eq x y (angle x y θ₀) t
    rw [hv t, hrad t, zero_mul, add_zero] at h
    exact h
  -- the advance of the angle over a period is a multiple of a full turn
  have hΘper : ∀ t, angle x y θ₀ (t + 2 * π) =
      angle x y θ₀ t + ∫ s in (0 : ℝ)..2 * π, angVel x y s :=
    angle_add_two_pi hx hy hN hxp hyp θ₀
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (∫ s in (0 : ℝ)..2 * π, angVel x y s) = k * (2 * π) := by
    have hx1 := hxe (0 + 2 * π)
    have hy1 := hye (0 + 2 * π)
    have hx2 := hxe 0
    have hy2 := hye 0
    rw [hΘper, hxp 0, hyp 0] at hx1
    rw [hΘper, hxp 0, hyp 0] at hy1
    have hpos : 0 < √(x 0 ^ 2 + y 0 ^ 2) := Real.sqrt_pos.2 (hN 0)
    have hcos : cos (angle x y θ₀ 0 + ∫ s in (0 : ℝ)..2 * π, angVel x y s) =
        cos (angle x y θ₀ 0) := by
      have h := hx1.symm.trans hx2
      exact mul_left_cancel₀ hpos.ne' h
    have hsin : sin (angle x y θ₀ 0 + ∫ s in (0 : ℝ)..2 * π, angVel x y s) =
        sin (angle x y θ₀ 0) := by
      have h := hy1.symm.trans hy2
      exact mul_left_cancel₀ hpos.ne' h
    have := Real.Angle.cos_sin_inj hcos hsin
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 this
    exact ⟨k, by linarith⟩
  exact ⟨angle x y θ₀, k, hΘs, fun t => by rw [hΘper, hk], fun t => ⟨hxe t, hye t⟩⟩

/-- A smooth closed plane curve `(x, y)` whose angular velocity about the origin is positive
turns a positive number `d` of times about the origin, and it can be reparametrised by a smooth
map `ψ` with positive derivative and `ψ (t + 2π) = ψ t + 2π` so that the reparametrised curve is
`t ↦ (ρ t cos (d t), ρ t sin (d t))` for a smooth positive periodic function `ρ`. -/
theorem exists_angular_reparam (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hxp : Function.Periodic x (2 * π)) (hyp : Function.Periodic y (2 * π))
    (hW : ∀ t, 0 < x t * deriv y t - y t * deriv x t) :
    ∃ (d : ℕ) (ψ ρ : ℝ → ℝ), 0 < d ∧ ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧
      (∀ t, ψ (t + 2 * π) = ψ t + 2 * π) ∧ ContDiff ℝ ∞ ρ ∧ Function.Periodic ρ (2 * π) ∧
      (∀ t, 0 < ρ t) ∧ (∀ t, x (ψ t) = ρ t * cos (d * t)) ∧
      (∀ t, y (ψ t) = ρ t * sin (d * t)) := by
  have hN := sq_add_sq_pos hW
  have hxd : Differentiable ℝ x := hx.differentiable (by simp)
  have hyd : Differentiable ℝ y := hy.differentiable (by simp)
  -- the initial angle
  set z₀ : ℂ := ⟨x 0, y 0⟩ with hz₀
  have hz₀ne : z₀ ≠ 0 := by
    intro h
    have h1 : x 0 = 0 := by simpa [hz₀] using congrArg Complex.re h
    have h2 : y 0 = 0 := by simpa [hz₀] using congrArg Complex.im h
    have := hN 0
    rw [h1, h2] at this
    simp at this
  have hnorm : 0 < ‖z₀‖ := norm_pos_iff.2 hz₀ne
  set θ₀ : ℝ := Complex.arg z₀ with hθ₀
  have hcos0 : cos θ₀ = x 0 / ‖z₀‖ := Complex.cos_arg hz₀ne
  have hsin0 : sin θ₀ = y 0 / ‖z₀‖ := Complex.sin_arg z₀
  set Θ : ℝ → ℝ := angle x y θ₀ with hΘ
  have hΘ0 : Θ 0 = θ₀ := angle_zero x y θ₀
  have hΘd : ∀ t, HasDerivAt Θ (angVel x y t) t := hasDerivAt_angle hx hy hN θ₀
  have hΘs : ContDiff ℝ ∞ Θ := contDiff_angle hx hy hN θ₀
  have hv0 : transverse x y Θ 0 = 0 := by
    unfold transverse
    rw [hΘ0, hcos0, hsin0]
    field_simp
    ring
  have hu0 : 0 < radial x y Θ 0 := by
    unfold radial
    rw [hΘ0, hcos0, hsin0]
    have : x 0 * (x 0 / ‖z₀‖) + y 0 * (y 0 / ‖z₀‖) = (x 0 ^ 2 + y 0 ^ 2) / ‖z₀‖ := by
      field_simp
    rw [this]
    exact div_pos (hN 0) hnorm
  have hv : ∀ t, transverse x y Θ t = 0 := transverse_eq_zero hxd hyd hN hΘd hv0
  have hu : ∀ t, 0 < radial x y Θ t :=
    radial_pos hx.continuous hy.continuous hΘs.continuous hN hv hu0
  -- the advance of the angle over a period
  set c : ℝ := ∫ s in (0 : ℝ)..2 * π, angVel x y s with hc
  have hcpos : 0 < c := integral_angVel_pos hx hy hW
  have hΘper : ∀ t, Θ (t + 2 * π) = Θ t + c := angle_add_two_pi hx hy hN hxp hyp θ₀
  have huper : ∀ t, radial x y Θ (t + 2 * π) = radial x y Θ t := by
    intro t
    have h1 := radial_sq_add_transverse_sq x y Θ (t + 2 * π)
    have h2 := radial_sq_add_transverse_sq x y Θ t
    rw [hv, hxp t, hyp t] at h1
    rw [hv] at h2
    have h3 : radial x y Θ (t + 2 * π) ^ 2 = radial x y Θ t ^ 2 := by linarith
    have := hu (t + 2 * π)
    have := hu t
    nlinarith
  -- the advance is a positive multiple of `2π`
  obtain ⟨k, hk⟩ : ∃ k : ℤ, c = 2 * π * k := by
    have hx1 := x_eq x y Θ (0 + 2 * π)
    have hy1 := y_eq x y Θ (0 + 2 * π)
    have hx2 := x_eq x y Θ 0
    have hy2 := y_eq x y Θ 0
    rw [hv, huper, hΘper, hxp 0] at hx1
    rw [hv, huper, hΘper, hyp 0] at hy1
    rw [hv] at hx2 hy2
    have hpos := hu 0
    have hcos : cos (Θ 0 + c) = cos (Θ 0) := by
      have : radial x y Θ 0 * cos (Θ 0 + c) = radial x y Θ 0 * cos (Θ 0) := by linarith
      exact mul_left_cancel₀ hpos.ne' this
    have hsin : sin (Θ 0 + c) = sin (Θ 0) := by
      have : radial x y Θ 0 * sin (Θ 0 + c) = radial x y Θ 0 * sin (Θ 0) := by linarith
      exact mul_left_cancel₀ hpos.ne' this
    have := Real.Angle.cos_sin_inj hcos hsin
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 this
    exact ⟨k, by linarith⟩
  have hkpos : 0 < k := by
    by_contra hcon
    have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hcon
    have : c ≤ 0 := by
      rw [hk]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hk0
    linarith
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = d := ⟨k.toNat, (Int.toNat_of_nonneg hkpos.le).symm⟩
  have hdpos : 0 < d := by exact_mod_cast hkpos
  have hcd : c = d * (2 * π) := by
    rw [hk]
    push_cast
    ring
  -- the inverse of the angle function
  have hmono : StrictMono Θ := strictMono_angle hx hy hW θ₀
  have hsurj : Function.Surjective Θ := surjective_angle hx hy hW hxp hyp θ₀
  set e : ℝ ≃ₜ ℝ := (hmono.orderIsoOfSurjective Θ hsurj).toHomeomorph with he
  have hesymm : ContDiff ℝ ∞ (e.symm : ℝ → ℝ) :=
    e.contDiff_symm_deriv (f' := angVel x y) (fun t => (angVel_pos hW t).ne') hΘd hΘs
  set ψ : ℝ → ℝ := fun t => e.symm (d * t) with hψ
  have hψs : ContDiff ℝ ∞ ψ := hesymm.comp (contDiff_const.mul contDiff_id)
  have hΘψ : ∀ t, Θ (ψ t) = d * t := fun t => e.apply_symm_apply (d * t)
  have hψper : ∀ t, ψ (t + 2 * π) = ψ t + 2 * π := by
    intro t
    apply hmono.injective
    rw [hΘψ, hΘper, hΘψ, hcd]
    ring
  have hψd : ∀ t, 0 < deriv ψ t := by
    intro t
    have h1 : HasDerivAt ψ (deriv ψ t) t := (hψs.differentiable (by simp) t).hasDerivAt
    have h2 : HasDerivAt (fun t => Θ (ψ t)) (angVel x y (ψ t) * deriv ψ t) t :=
      (hΘd (ψ t)).comp t h1
    have h3 : HasDerivAt (fun t => Θ (ψ t)) (d : ℝ) t := by
      have : (fun t => Θ (ψ t)) = fun t => (d : ℝ) * t := funext hΘψ
      rw [this]
      simpa using (hasDerivAt_id t).const_mul (d : ℝ)
    have h4 : angVel x y (ψ t) * deriv ψ t = d := h2.unique h3
    have h5 := angVel_pos hW (ψ t)
    have h6 : (0 : ℝ) < d := by exact_mod_cast hdpos
    by_contra hcon
    have : angVel x y (ψ t) * deriv ψ t ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h5.le (not_lt.1 hcon)
    linarith
  have hrad : ContDiff ℝ ∞ (radial x y Θ) := by
    unfold radial
    exact (hx.mul (contDiff_cos.comp hΘs)).add (hy.mul (contDiff_sin.comp hΘs))
  refine ⟨d, ψ, fun t => radial x y Θ (ψ t), hdpos, hψs, hψd, hψper, hrad.comp hψs, ?_,
    fun t => hu _, ?_, ?_⟩
  · intro t
    simp only [hψper, huper]
  · intro t
    have h := x_eq x y Θ (ψ t)
    rw [hv, hΘψ] at h
    rw [h]
    ring
  · intro t
    have h := y_eq x y Θ (ψ t)
    rw [hv, hΘψ] at h
    rw [h]
    ring

end AngularForm

/-- A link in three-space that is braided about the third coordinate axis, in the sense that
the angular velocity `x y' - y x'` of every component is positive, can be reparametrised, by
orientation-preserving diffeomorphisms `ψ i` of the circles, to a link in angular form: the
`i`-th component of the reparametrised link is
`t ↦ (ρ i t * cos (d i * t), ρ i t * sin (d i * t), ζ i t)`, where `d i` is a positive integer
and `ρ i > 0` and `ζ i` are smooth functions of period `2π`. -/
theorem exists_reparam_angular_form {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : ∀ i t, 0 < (L i t) 0 * (deriv (L i) t) 1 - (L i t) 1 * (deriv (L i) t) 0) :
    ∃ (d : Fin n → ℕ) (ρ ζ ψ : Fin n → ℝ → ℝ) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
      (hpos : ∀ i t, 0 < deriv (ψ i) t) (hper : ∀ i t, ψ i (t + 2 * π) = ψ i t + 2 * π),
      (∀ i, 0 < d i) ∧ (∀ i, ContDiff ℝ ∞ (ρ i)) ∧ (∀ i, ContDiff ℝ ∞ (ζ i)) ∧
      (∀ i, Function.Periodic (ρ i) (2 * π)) ∧ (∀ i, Function.Periodic (ζ i) (2 * π)) ∧
      (∀ i t, 0 < ρ i t) ∧
      ∀ i t, (L.reparam ψ hψ hpos hper i t) 0 = ρ i t * cos (d i * t) ∧
        (L.reparam ψ hψ hpos hper i t) 1 = ρ i t * sin (d i * t) ∧
        (L.reparam ψ hψ hpos hper i t) 2 = ζ i t := by
  have hcoord : ∀ (i : Fin n) (j : Fin 3), ContDiff ℝ ∞ fun t => (L i t) j := fun i j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp (L.contDiff i)
  have hper : ∀ (i : Fin n) (j : Fin 3), Function.Periodic (fun t => (L i t) j) (2 * π) :=
    fun i j t => by
      show (L i (t + 2 * π)) j = (L i t) j
      rw [L.periodic i t]
  have hderiv : ∀ (i : Fin n) (j : Fin 3) (t : ℝ),
      deriv (fun t => (L i t) j) t = (deriv (L i) t) j := fun i j t =>
    (deriv_euclidean_apply ((L.contDiff i).differentiable (by simp) t) j).symm
  have hW : ∀ i t, 0 < (fun t => (L i t) 0) t * deriv (fun t => (L i t) 1) t -
      (fun t => (L i t) 1) t * deriv (fun t => (L i t) 0) t := by
    intro i t
    rw [hderiv, hderiv]
    exact hL i t
  have key := fun i => AngularForm.exists_angular_reparam (hcoord i 0) (hcoord i 1) (hper i 0)
    (hper i 1) (hW i)
  choose d ψ ρ hd hψs hψd hψper hρs hρper hρpos hx hy using key
  refine ⟨d, ρ, fun i t => (L i (ψ i t)) 2, ψ, hψs, hψd, hψper, hd, hρs,
    fun i => (hcoord i 2).comp (hψs i), hρper, ?_, hρpos, ?_⟩
  · intro i t
    show (L i (ψ i (t + 2 * π))) 2 = (L i (ψ i t)) 2
    rw [hψper, L.periodic i]
  · intro i t
    exact ⟨hx i t, hy i t, rfl⟩

/-- A link in three-space that is braided about the third coordinate axis, in the sense that
the angular velocity `x y' - y x'` of every component is positive, is isotopic to a link in
angular form: the `i`-th component of the new link is
`t ↦ (ρ i t * cos (d i * t), ρ i t * sin (d i * t), ζ i t)`, where `d i` is a positive integer
and `ρ i > 0` and `ζ i` are smooth functions of period `2π`. -/
theorem exists_angular_form {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hL : ∀ i t, 0 < (L i t) 0 * (deriv (L i) t) 1 - (L i t) 1 * (deriv (L i) t) 0) :
    ∃ (d : Fin n → ℕ) (ρ ζ : Fin n → ℝ → ℝ)
      (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
      (∀ i, 0 < d i) ∧ (∀ i, ContDiff ℝ ∞ (ρ i)) ∧ (∀ i, ContDiff ℝ ∞ (ζ i)) ∧
      (∀ i, Function.Periodic (ρ i) (2 * π)) ∧ (∀ i, Function.Periodic (ζ i) (2 * π)) ∧
      (∀ i t, 0 < ρ i t) ∧
      (∀ i t, (L' i t) 0 = ρ i t * cos (d i * t) ∧ (L' i t) 1 = ρ i t * sin (d i * t) ∧
        (L' i t) 2 = ζ i t) ∧
      L.IsotopicB L' := by
  obtain ⟨d, ρ, ζ, ψ, hψ, hpos, hper, hd, hρ, hζ, hρp, hζp, hρpos, hform⟩ :=
    exists_reparam_angular_form L hL
  exact ⟨d, ρ, ζ, L.reparam ψ hψ hpos hper, hd, hρ, hζ, hρp, hζp, hρpos, hform,
    isotopic_reparam L ψ hψ hpos hper⟩

end Link

end Knot
