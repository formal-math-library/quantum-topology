/-
Tests for the Lobachevsky function.
-/
import Canon.Hyperbolic.Lobachevsky
import Canon.Hyperbolic.IdealTetrahedron
import Canon.Lemmas.Hyperbolic.Lobachevsky
import Canon.Lemmas.Hyperbolic.TetrahedronVolume

/-!
# Tests for the Lobachevsky function

The integrand `log |2 sin t|` is integrable on every interval, and its integral from `a` to `b`
is `Λ(a) - Λ(b)`; the function `Λ` is continuous, has derivative `-log |2 sin θ|` and second
derivative `-cot θ` away from the multiples of `π`, is odd and `π`-periodic, and satisfies the
duplication formula `Λ(2θ) = 2 Λ(θ) + 2 Λ(θ + π/2)` and the multiplication formula
`Λ(nθ) = n ∑_{k < n} Λ(θ + kπ/n)`; it is the sum of the Fourier series
`½ ∑_{n ≥ 1} sin (2nθ) / n²`.  Its values at `0`, `π/2` and `π` are `0`;
`Λ(π/6) = (3/2) Λ(π/3)`, `Λ(2π/3) = -Λ(π/3)`, `Λ(5π/6) = -(3/2) Λ(π/3)`; and `6 Λ(π/3)`
lies between `2.02986` and `2.02992`.  The regular ideal tetrahedron of hyperbolic 3-space has
volume `3 Λ(π/3)`, and `Λ(α) + Λ(β) + Λ(γ) ≤ 3 Λ(π/3)` for positive angles of sum `π`; on
`[0, 5π/6]` the function is largest at `π/6`.
-/

namespace Hyperbolic

namespace LobachevskySanity

open Real MeasureTheory intervalIntegral

/-! ### The integral -/

/-- The integrand of the Lobachevsky function is integrable on every interval, so that `Λ` is
well defined, and its integral from `a` to `b` is `Λ(a) - Λ(b)`. -/
theorem integral_log_abs_two_mul_sin_eq_sub (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => log |2 * sin t|) volume a b ∧
      ∫ t in a..b, log |2 * sin t| = lobachevsky a - lobachevsky b :=
  ⟨_root_.Hyperbolic.intervalIntegrable_log_abs_two_mul_sin a b,
    _root_.Hyperbolic.integral_log_abs_two_mul_sin_eq_sub a b⟩

/-- The Lobachevsky function in terms of the integral of `log ∘ sin`. -/
theorem lobachevsky_eq (θ : ℝ) :
    lobachevsky θ = -(θ * log 2 + ∫ t in (0 : ℝ)..θ, log (sin t)) :=
  _root_.Hyperbolic.lobachevsky_eq θ

/-! ### Regularity -/

/-- The Lobachevsky function is continuous, although its integrand is unbounded. -/
theorem continuous_lobachevsky : Continuous lobachevsky := by
  have h : Continuous fun θ : ℝ => ∫ t in (0 : ℝ)..θ, log |2 * sin t| :=
    continuous_primitive
      (fun a b => _root_.Hyperbolic.intervalIntegrable_log_abs_two_mul_sin a b) 0
  exact h.neg

/-- Away from the multiples of `π` the Lobachevsky function is differentiable, with derivative
`-log |2 sin θ|`. -/
theorem hasDerivAt_lobachevsky {θ : ℝ} (h : sin θ ≠ 0) :
    HasDerivAt lobachevsky (-log |2 * sin θ|) θ := by
  have hmeas : Measurable fun t : ℝ => log |2 * sin t| :=
    Real.measurable_log.comp (_root_.continuous_abs.measurable.comp
      (measurable_const.mul Real.measurable_sin))
  have hcont : ContinuousAt (fun t : ℝ => log |2 * sin t|) θ := by
    refine ContinuousAt.log ?_ (by simpa using h)
    exact (continuous_const.mul Real.continuous_sin).abs.continuousAt
  exact (integral_hasDerivAt_right (_root_.Hyperbolic.intervalIntegrable_log_abs_two_mul_sin 0 θ)
    hmeas.stronglyMeasurable.stronglyMeasurableAtFilter hcont).neg

/-- Away from the multiples of `π` the derivative of the Lobachevsky function is differentiable,
and the second derivative of `Λ` is `-cot θ`. -/
theorem hasDerivAt_deriv_lobachevsky {θ : ℝ} (h : sin θ ≠ 0) :
    HasDerivAt (deriv lobachevsky) (-cot θ) θ := by
  have hev : deriv lobachevsky =ᶠ[nhds θ] fun t => -log |2 * sin t| := by
    filter_upwards [Real.continuous_sin.continuousAt.eventually_ne h] with t ht
    exact (hasDerivAt_lobachevsky ht).deriv
  have h3 : (fun t : ℝ => -log |2 * sin t|) = fun t => -log (2 * sin t) := by
    funext t
    rw [Real.log_abs]
  have h1 : HasDerivAt (fun t : ℝ => 2 * sin t) (2 * cos θ) θ :=
    (Real.hasDerivAt_sin θ).const_mul 2
  have h2 := (h1.log (mul_ne_zero two_ne_zero h)).neg
  have hd : HasDerivAt (fun t : ℝ => -log |2 * sin t|) (-cot θ) θ := by
    rw [h3, Real.cot_eq_cos_div_sin]
    exact h2.congr_deriv (by rw [mul_div_mul_left _ _ two_ne_zero])
  exact hd.congr_of_eventuallyEq hev

/-! ### Symmetries -/

/-- The Lobachevsky function is odd. -/
theorem lobachevsky_neg (θ : ℝ) : lobachevsky (-θ) = -lobachevsky θ :=
  _root_.Hyperbolic.lobachevsky_neg θ

/-- The Lobachevsky function has period `π`. -/
theorem lobachevsky_add_pi (θ : ℝ) : lobachevsky (θ + π) = lobachevsky θ :=
  _root_.Hyperbolic.lobachevsky_add_pi θ

/-- The Lobachevsky function is `π`-periodic. -/
theorem periodic_lobachevsky : Function.Periodic lobachevsky π :=
  lobachevsky_add_pi

/-- The duplication formula `Λ(2θ) = 2 Λ(θ) + 2 Λ(θ + π/2)`. -/
theorem lobachevsky_two_mul (θ : ℝ) :
    lobachevsky (2 * θ) = 2 * lobachevsky θ + 2 * lobachevsky (θ + π / 2) :=
  _root_.Hyperbolic.lobachevsky_two_mul θ

/-- The multiplication formula `Λ(nθ) = n ∑_{k < n} Λ(θ + kπ/n)`, of which the duplication
formula is the case `n = 2`. -/
theorem lobachevsky_nat_mul (n : ℕ) (θ : ℝ) :
    lobachevsky (n * θ) = n * ∑ k ∈ Finset.range n, lobachevsky (θ + k * π / n) :=
  _root_.Hyperbolic.lobachevsky_nat_mul n θ

/-- The case `n = 3` of the multiplication formula:
`Λ(3θ) = 3 Λ(θ) + 3 Λ(θ + π/3) + 3 Λ(θ + 2π/3)`. -/
theorem lobachevsky_three_mul (θ : ℝ) :
    lobachevsky (3 * θ) =
      3 * lobachevsky θ + 3 * lobachevsky (θ + π / 3) + 3 * lobachevsky (θ + 2 * π / 3) := by
  have h := lobachevsky_nat_mul 3 θ
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat, Nat.cast_zero,
    Nat.cast_one, zero_mul, zero_div, add_zero, zero_add, one_mul] at h
  rw [h]
  ring

/-- The Fourier series `Λ(θ) = ∑_{n ≥ 1} sin (2nθ) / (2n²)`, for every real `θ`; the term with
`n = 0` vanishes. -/
theorem hasSum_lobachevsky (θ : ℝ) :
    HasSum (fun n : ℕ => sin (2 * n * θ) / (2 * n ^ 2)) (lobachevsky θ) :=
  _root_.Hyperbolic.hasSum_lobachevsky θ

/-- The Fourier series in the form `Λ(θ) = ½ ∑_{n ≥ 1} sin (2nθ) / n²`. -/
theorem lobachevsky_eq_tsum (θ : ℝ) :
    lobachevsky θ = 1 / 2 * ∑' n : ℕ, sin (2 * n * θ) / (n : ℝ) ^ 2 :=
  _root_.Hyperbolic.lobachevsky_eq_tsum θ

/-! ### Values -/

/-- `Λ(0) = 0`. -/
theorem lobachevsky_zero : lobachevsky 0 = 0 :=
  _root_.Hyperbolic.lobachevsky_zero

/-- `Λ(π/2) = 0`. -/
theorem lobachevsky_pi_div_two : lobachevsky (π / 2) = 0 :=
  _root_.Hyperbolic.lobachevsky_pi_div_two

/-- `Λ(π) = 0`. -/
theorem lobachevsky_pi : lobachevsky π = 0 :=
  _root_.Hyperbolic.lobachevsky_pi

/-- `Λ(π/6) = (3/2) Λ(π/3)`. -/
theorem lobachevsky_pi_div_six : lobachevsky (π / 6) = 3 / 2 * lobachevsky (π / 3) :=
  _root_.Hyperbolic.lobachevsky_pi_div_six

/-- `Λ(2π/3) = -Λ(π/3)`. -/
theorem lobachevsky_two_pi_div_three : lobachevsky (2 * π / 3) = -lobachevsky (π / 3) := by
  rw [show 2 * π / 3 = -(π / 3) + π by ring, lobachevsky_add_pi, lobachevsky_neg]

/-- `Λ(π/3) = 2 Λ(π/6) + 2 Λ(2π/3)`, the duplication formula at `π/6`. -/
theorem lobachevsky_pi_div_three :
    lobachevsky (π / 3) = 2 * lobachevsky (π / 6) + 2 * lobachevsky (2 * π / 3) := by
  have h := lobachevsky_two_mul (π / 6)
  rw [show 2 * (π / 6) = π / 3 by ring, show π / 6 + π / 2 = 2 * π / 3 by ring] at h
  exact h

/-- `Λ(5π/6) = Λ(-π/6) = -Λ(π/6)`. -/
theorem lobachevsky_five_pi_div_six : lobachevsky (5 * π / 6) = -lobachevsky (π / 6) := by
  rw [show 5 * π / 6 = -(π / 6) + π by ring, lobachevsky_add_pi, lobachevsky_neg]

/-- `Λ(5π/6) = -(3/2) Λ(π/3)`. -/
theorem lobachevsky_five_pi_div_six_eq :
    lobachevsky (5 * π / 6) = -(3 / 2) * lobachevsky (π / 3) := by
  rw [lobachevsky_five_pi_div_six, lobachevsky_pi_div_six]
  ring

/-! ### Numerical values -/

/-- For `0 < θ ≤ 1` the Lobachevsky function is `θ - θ log (2θ) + θ³/18 + θ⁵/900` up to an error
between `-θ⁷/4200` and `θ⁷/1260`. -/
theorem lobachevsky_bounds {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    θ - θ * log (2 * θ) + θ ^ 3 / 18 + θ ^ 5 / 900 - θ ^ 7 / 4200 ≤ lobachevsky θ ∧
      lobachevsky θ ≤ θ - θ * log (2 * θ) + θ ^ 3 / 18 + θ ^ 5 / 900 + θ ^ 7 / 1260 :=
  _root_.Hyperbolic.lobachevsky_bounds h0 h1

/-- `0.33831 < Λ(π/3) < 0.33832`. -/
theorem lobachevsky_pi_div_three_bounds :
    0.33831 < lobachevsky (π / 3) ∧ lobachevsky (π / 3) < 0.33832 :=
  _root_.Hyperbolic.lobachevsky_pi_div_three_bounds

/-- The volume `6 Λ(π/3)` of the complement of the figure-eight knot lies between `2.02986` and
`2.02992`: it is `2.0299` to four decimal places. -/
theorem six_mul_lobachevsky_pi_div_three_bounds :
    2.02986 < 6 * lobachevsky (π / 3) ∧ 6 * lobachevsky (π / 3) < 2.02992 :=
  _root_.Hyperbolic.six_mul_lobachevsky_pi_div_three_bounds

/-! ### The volume of the regular ideal tetrahedron -/

/-- The regular ideal tetrahedron, the ideal tetrahedron with the three dihedral angles `π/3`,
`π/3`, `π/3`, has hyperbolic volume `Λ(π/3) + Λ(π/3) + Λ(π/3)`. -/
theorem hyperbolicVolume_regularIdealTetrahedron :
    UpperHalfSpace.hyperbolicVolume v3.regularIdealTetrahedron =
      ENNReal.ofReal (lobachevsky (π / 3) + lobachevsky (π / 3) + lobachevsky (π / 3)) := by
  have h : UpperHalfSpace.hyperbolicVolume v3.regularIdealTetrahedron =
      ENNReal.ofReal (3 * lobachevsky (π / 3)) := TetrahedronAux.volume_tetrahedron
  rw [h]
  congr 1
  ring

/-- `Λ(π/3)` is positive. -/
theorem lobachevsky_pi_div_three_pos : 0 < lobachevsky (π / 3) := by
  have h := lobachevsky_pi_div_three_bounds.1
  norm_num at h
  linarith

/-- `Λ(π/6)` is positive. -/
theorem lobachevsky_pi_div_six_pos : 0 < lobachevsky (π / 6) := by
  rw [lobachevsky_pi_div_six]
  have h := lobachevsky_pi_div_three_pos
  positivity

/-- The Lobachevsky function is not identically zero, while it vanishes at `0`, `π/2` and `π`. -/
theorem lobachevsky_ne_zero : lobachevsky ≠ 0 := fun h =>
  lobachevsky_pi_div_six_pos.ne' (congrFun h (π / 6))

/-! ### Maxima -/

/-- On `[0, 5π/6]` the Lobachevsky function takes its largest value at `π/6`, where its derivative
`-log |2 sin θ|` changes sign. -/
theorem lobachevsky_le_lobachevsky_pi_div_six {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 5 * π / 6) :
    lobachevsky θ ≤ lobachevsky (π / 6) :=
  _root_.Hyperbolic.lobachevsky_le_lobachevsky_pi_div_six h0 h1

/-- Among the ideal tetrahedra, with dihedral angles `α`, `β`, `γ` of sum `π` and volume
`Λ(α) + Λ(β) + Λ(γ)`, the regular one has the largest volume:
`Λ(α) + Λ(β) + Λ(γ) ≤ 3 Λ(π/3)`. -/
theorem lobachevsky_add_add_le {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h : α + β + γ = π) :
    lobachevsky α + lobachevsky β + lobachevsky γ ≤ 3 * lobachevsky (π / 3) :=
  _root_.Hyperbolic.lobachevsky_add_add_le hα hβ hγ h

end LobachevskySanity

end Hyperbolic
