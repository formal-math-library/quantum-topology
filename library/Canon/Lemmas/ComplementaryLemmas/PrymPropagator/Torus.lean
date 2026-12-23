/-
The propagator of a boson on a torus and its quotient for a double cover.
-/
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# The propagator on a torus that covers another one twice

Let `F(z, w) = |θ₁(z - w | τ)|² exp (-2π (Im (z - w))² / Im τ)` on the torus `ℂ / (ℤ + τ ℤ)`.  It
is a function on the torus.  The torus is the double cover of `ℂ / (ℤ + (τ/2) ℤ)`, with the sheets
interchanged by `z ↦ z + τ/2`, and the quotient `F(z, w) / F(z, w + τ/2)` is `|θ₁ / θ₄|²`.  It
turns into its inverse when one point moves to the other sheet.

## Main results

* `ComplementaryLemmas.PrymPropagator.thetaOne`, `ComplementaryLemmas.PrymPropagator.thetaFour`: Jacobi's theta
  functions, from Mathlib's `jacobiTheta₂`.
* `ComplementaryLemmas.PrymPropagator.propagator_periodic`: the propagator is a function on the torus.
* `ComplementaryLemmas.PrymPropagator.propagator_div`: the quotient for the double cover.
* `ComplementaryLemmas.PrymPropagator.propagator_div_sheet`: the quotient on the other sheet.
-/

noncomputable section

namespace ComplementaryLemmas.PrymPropagator

open Complex
open scoped Real

/-- Jacobi's odd theta function
`θ₁(z | τ) = -i ∑ₙ (-1)ⁿ exp (π i (n + 1/2)² τ) exp (2 π i (n + 1/2) z)`. -/
def thetaOne (τ z : ℂ) : ℂ :=
  -I * cexp (π * I * (z + τ / 4)) * jacobiTheta₂ (z + 1 / 2 + τ / 2) τ

/-- Jacobi's theta function `θ₄(z | τ) = ∑ₙ (-1)ⁿ exp (π i n² τ) exp (2 π i n z)`. -/
def thetaFour (τ z : ℂ) : ℂ :=
  jacobiTheta₂ (z + 1 / 2) τ

/-- `θ₁` changes its sign under `z ↦ z + 1`. -/
theorem thetaOne_add_one (τ z : ℂ) : thetaOne τ (z + 1) = -thetaOne τ z := by
  rw [thetaOne, show z + 1 + 1 / 2 + τ / 2 = z + 1 / 2 + τ / 2 + 1 by ring, jacobiTheta₂_add_left,
    show (π * I * (z + 1 + τ / 4) : ℂ) = π * I * (z + τ / 4) + π * I by ring, Complex.exp_add,
    exp_pi_mul_I, thetaOne]
  ring

/-- `θ₁(z + τ) = -exp (-π i (τ + 2 z)) θ₁(z)`. -/
theorem thetaOne_add_period (τ z : ℂ) :
    thetaOne τ (z + τ) = -cexp (-π * I * (τ + 2 * z)) * thetaOne τ z := by
  have h : (π * I * (z + τ + τ / 4) + -π * I * (τ + 2 * (z + 1 / 2 + τ / 2)) : ℂ) =
      -π * I * (τ + 2 * z) + π * I * (z + τ / 4) - π * I := by ring
  have he : cexp (π * I * (z + τ + τ / 4)) * cexp (-π * I * (τ + 2 * (z + 1 / 2 + τ / 2))) =
      -(cexp (-π * I * (τ + 2 * z)) * cexp (π * I * (z + τ / 4))) := by
    rw [← Complex.exp_add, h, Complex.exp_sub, exp_pi_mul_I, Complex.exp_add]
    ring
  rw [thetaOne, show z + τ + 1 / 2 + τ / 2 = z + 1 / 2 + τ / 2 + τ by ring, jacobiTheta₂_add_left',
    thetaOne]
  linear_combination -I * jacobiTheta₂ (z + 1 / 2 + τ / 2) τ * he

/-- `θ₁(z - τ/2) = -i exp (π i (z - τ/4)) θ₄(z)`. -/
theorem thetaOne_sub_half (τ z : ℂ) :
    thetaOne τ (z - τ / 2) = -I * cexp (π * I * (z - τ / 4)) * thetaFour τ z := by
  rw [thetaOne, thetaFour, show z - τ / 2 + 1 / 2 + τ / 2 = z + 1 / 2 by ring,
    show z - τ / 2 + τ / 4 = z - τ / 4 by ring]

/-- The length of `exp (π i u)`, squared. -/
theorem norm_exp_pi_sq (u : ℂ) : ‖cexp (π * I * u)‖ ^ 2 = Real.exp (-2 * π * u.im) := by
  rw [Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1
  simp
  ring

/-- The function `|θ₁(z | τ)|² exp (-2π (Im z)² / Im τ)`. -/
def torusPropagator (τ z : ℂ) : ℝ :=
  ‖thetaOne τ z‖ ^ 2 * Real.exp (-2 * π * (z.im ^ 2 / τ.im))

/-- It has the period `1`. -/
theorem torusPropagator_add_one (τ z : ℂ) : torusPropagator τ (z + 1) = torusPropagator τ z := by
  rw [torusPropagator, thetaOne_add_one, norm_neg, add_im, one_im, add_zero, torusPropagator]

/-- It has the period `τ`. -/
theorem torusPropagator_add_period {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    torusPropagator τ (z + τ) = torusPropagator τ z := by
  have hn := norm_exp_pi_sq (-(τ + 2 * z))
  rw [show (π * I * -(τ + 2 * z) : ℂ) = -π * I * (τ + 2 * z) by ring] at hn
  rw [torusPropagator, thetaOne_add_period, norm_mul, norm_neg, mul_pow, hn, torusPropagator,
    mul_right_comm, ← Real.exp_add, mul_comm]
  congr 2
  simp only [neg_im, add_im, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero]
  field_simp
  ring

/-- The quotient by the value at half a period is `|θ₁ / θ₄|²`. -/
theorem torusPropagator_div {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    torusPropagator τ z / torusPropagator τ (z - τ / 2) = ‖thetaOne τ z / thetaFour τ z‖ ^ 2 := by
  have him : (τ / 2).im = τ.im / 2 := by simp
  have him4 : (τ / 4).im = τ.im / 4 := by simp
  have hexp : Real.exp (-2 * π * ((z - τ / 2).im ^ 2 / τ.im)) * Real.exp (-2 * π * (z - τ / 4).im) =
      Real.exp (-2 * π * (z.im ^ 2 / τ.im)) := by
    rw [← Real.exp_add, sub_im, sub_im, him, him4]
    congr 1
    field_simp
    ring
  rw [torusPropagator, torusPropagator, thetaOne_sub_half, norm_mul, norm_mul, norm_neg, norm_I,
    one_mul, mul_pow, norm_exp_pi_sq, norm_div, div_pow, ← hexp]
  have h1 := (Real.exp_pos (-2 * π * ((z - τ / 2).im ^ 2 / τ.im))).ne'
  have h2 := (Real.exp_pos (-2 * π * (z - τ / 4).im)).ne'
  generalize Real.exp (-2 * π * ((z - τ / 2).im ^ 2 / τ.im)) = A at h1 ⊢
  generalize Real.exp (-2 * π * (z - τ / 4).im) = B at h2 ⊢
  rw [mul_comm B, mul_assoc, mul_comm B A, mul_div_mul_right _ _ (mul_ne_zero h1 h2)]

variable {τ : ℂ} {F : ℂ → ℂ → ℝ}

/-- The propagator `|θ₁(z - w | 2τ)|² exp (-2π (Im (z - w))² / Im 2τ)` is a function on the torus
`ℂ / (ℤ + 2τ ℤ)` in each variable. -/
theorem propagator_periodic (hτ : 0 < τ.im)
    (hF : ∀ z w, F z w = ‖thetaOne (2 * τ) (z - w)‖ ^ 2 *
      Real.exp (-2 * π * ((z - w).im ^ 2 / (2 * τ).im))) (z w : ℂ) :
    F (z + 1) w = F z w ∧ F (z + 2 * τ) w = F z w ∧ F z (w + 1) = F z w ∧
      F z (w + 2 * τ) = F z w := by
  have h2 : 0 < (2 * τ).im := by simpa using hτ
  have h : ∀ z w, F z w = torusPropagator (2 * τ) (z - w) := hF
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h, h, show z + 1 - w = z - w + 1 by ring, torusPropagator_add_one]
  · rw [h, h, show z + 2 * τ - w = z - w + 2 * τ by ring, torusPropagator_add_period h2]
  · rw [h, h, ← torusPropagator_add_one, show z - (w + 1) + 1 = z - w by ring]
  · rw [h, h, ← torusPropagator_add_period h2, show z - (w + 2 * τ) + 2 * τ = z - w by ring]

/-- The twisted propagator of the torus `ℂ / (ℤ + τ ℤ)`, for the double cover `ℂ / (ℤ + 2τ ℤ)` with
the interchange `w ↦ w + τ` of its sheets: `F(z, w) / F(z, w + τ) = |θ₁ / θ₄|² (z - w | 2τ)`. -/
theorem propagator_div (hτ : 0 < τ.im)
    (hF : ∀ z w, F z w = ‖thetaOne (2 * τ) (z - w)‖ ^ 2 *
      Real.exp (-2 * π * ((z - w).im ^ 2 / (2 * τ).im))) (z w : ℂ) :
    F z w / F z (w + τ) = ‖thetaOne (2 * τ) (z - w) / thetaFour (2 * τ) (z - w)‖ ^ 2 := by
  have h2 : 0 < (2 * τ).im := by simpa using hτ
  have h : ∀ z w, F z w = torusPropagator (2 * τ) (z - w) := hF
  rw [← torusPropagator_div h2, h, h, show z - (w + τ) = z - w - 2 * τ / 2 by ring]

/-- The twisted propagator turns into its inverse when a point moves to the other sheet. -/
theorem propagator_div_sheet (hτ : 0 < τ.im)
    (hF : ∀ z w, F z w = ‖thetaOne (2 * τ) (z - w)‖ ^ 2 *
      Real.exp (-2 * π * ((z - w).im ^ 2 / (2 * τ).im))) (z w : ℂ) :
    F (z + τ) w / F (z + τ) (w + τ) = (F z w / F z (w + τ))⁻¹ := by
  have h2 : 0 < (2 * τ).im := by simpa using hτ
  have h : ∀ z w, F z w = torusPropagator (2 * τ) (z - w) := hF
  rw [inv_div, h, h, h, h, show z + τ - (w + τ) = z - w by ring,
    show z + τ - w = z - (w + τ) + 2 * τ by ring, torusPropagator_add_period h2]

end ComplementaryLemmas.PrymPropagator
