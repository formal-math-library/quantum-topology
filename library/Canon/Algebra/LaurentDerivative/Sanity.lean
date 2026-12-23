import Canon.Algebra.LaurentDerivative
import Canon.Lemmas.LaurentPolynomial.Derivative

/-!
# Tests for the derivative of Laurent polynomials

* Values: the derivatives of `T ^ n` for `n = 1, 2, -1, -2` and for general `n`, of constants,
  of `T - 1 + T⁻¹`; the coefficients of a derivative.
* Properties: additivity and constant factors; the Leibniz rule, also for powers and for finite
  products; agreement with `Polynomial.derivative` on polynomials; the chain rule for
  `T ↦ T⁻¹`; over `ℤ` only the constants have derivative zero.
* Non-examples: the derivative is not multiplicative, and `T⁻¹` is not a derivative.
* Second derivative at `T = 1`: the general formula `∑ n (n - 1) aₙ`, its parity, the formula
  `2 ∑_{n > 0} n² aₙ` for symmetric Laurent polynomials, the values `2` and `-2` for the
  normalised Alexander polynomials of the trefoil and the figure-eight knot, and the dependence
  on the representative up to units.
-/

namespace LaurentPolynomial.DerivativeSanity

open scoped LaurentPolynomial

/-! ### Values -/

/-- The derivative of `T` is `1`. -/
theorem derivative_T_one : derivative (T 1 : ℤ[T;T⁻¹]) = 1 := by
  rw [derivative_TB]; simp

/-- The derivative of `T²` is `2T`. -/
theorem derivative_T_two : derivative (T 2 : ℤ[T;T⁻¹]) = 2 * T 1 := by
  rw [derivative_TB]; simp

/-- The derivative of `T⁻¹` is `-T⁻²`. -/
theorem derivative_T_neg_one : derivative (T (-1) : ℤ[T;T⁻¹]) = -T (-2) := by
  rw [derivative_TB]; simp

/-- The derivative of `T⁻²` is `-2T⁻³`. -/
theorem derivative_T_neg_two : derivative (T (-2) : ℤ[T;T⁻¹]) = -(2 * T (-3)) := by
  rw [derivative_TB]; simp

/-- The derivative of `T ^ n` is `n T ^ (n - 1)` for every integer `n`, over every ring. -/
theorem derivative_T_zpow {R : Type*} [Ring R] (n : ℤ) :
    derivative (T n : R[T;T⁻¹]) = n • T (n - 1) :=
  derivative_TB n

/-- The derivative of `a T ^ n` is `(n a) T ^ (n - 1)`. -/
theorem derivative_monomial {R : Type*} [Ring R] (a : R) (n : ℤ) :
    derivative (C a * T n : R[T;T⁻¹]) = C (n • a) * T (n - 1) :=
  derivative_C_mul_T a n

/-- Constants have derivative zero. -/
theorem derivative_constant {R : Type*} [Ring R] (a : R) : derivative (C a : R[T;T⁻¹]) = 0 :=
  derivative_C a

/-- The coefficient of `T ^ n` in `f'` is `(n + 1)` times the coefficient of `T ^ (n + 1)` in
`f`. -/
theorem coeff_derivative_eq {R : Type*} [Ring R] (f : R[T;T⁻¹]) (n : ℤ) :
    (derivative f).coeff n = (n + 1) • f.coeff (n + 1) :=
  coeff_derivative f n

/-- The derivative of `T - 1 + T⁻¹` is `1 - T⁻²`. -/
theorem derivative_trefoil :
    derivative (T 1 - 1 + T (-1) : ℤ[T;T⁻¹]) = 1 - T (-2) := by
  rw [map_add, map_sub, derivative_TB, derivative_TB, derivative_one]; simp; ring

/-! ### Properties -/

/-- The Leibniz rule. -/
theorem derivative_product {R : Type*} [Ring R] (f g : R[T;T⁻¹]) :
    derivative (f * g) = derivative f * g + f * derivative g :=
  derivative_mul f g

/-- The derivative of a sum is the sum of the derivatives. -/
theorem derivative_sum {R : Type*} [Ring R] (f g : R[T;T⁻¹]) :
    derivative (f + g) = derivative f + derivative g :=
  map_add derivative f g

/-- A constant factor comes out of the derivative. -/
theorem derivative_constant_mul {R : Type*} [Ring R] (c : R) (g : R[T;T⁻¹]) :
    derivative (C c * g) = C c * derivative g :=
  derivative_C_mul c g

/-- The derivative of a power is `n f ^ (n - 1) f'`. -/
theorem derivative_power {R : Type*} [CommRing R] (f : R[T;T⁻¹]) (n : ℕ) :
    derivative (f ^ n) = (n : R[T;T⁻¹]) * f ^ (n - 1) * derivative f :=
  derivative_pow f n

/-- The Leibniz rule for a finite product: `(∏ gᵢ)' = ∑ gᵢ' ∏_{j ≠ i} gⱼ`. -/
theorem derivative_finset_prod {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (g : ι → R[T;T⁻¹]) :
    derivative (∏ i ∈ s, g i) = ∑ i ∈ s, derivative (g i) * ∏ j ∈ s.erase i, g j :=
  derivative_prod s g

/-- On polynomials the derivative is the derivative of polynomials in Mathlib. -/
theorem derivative_polynomial {R : Type*} [Ring R] (p : Polynomial R) :
    derivative (Polynomial.toLaurent p) = Polynomial.toLaurent (Polynomial.derivative p) :=
  derivative_toLaurent p

/-- The chain rule for `T ↦ T⁻¹`: the derivative of `f (T⁻¹)` is `-T⁻² f' (T⁻¹)`. -/
theorem derivative_of_invert {R : Type*} [CommRing R] (f : R[T;T⁻¹]) :
    derivative (invert f) = -(T (-2) * invert (derivative f)) :=
  derivative_invert f

/-- Over the integers exactly the constants have derivative zero. -/
theorem derivative_eq_zero_iff_constant {f : ℤ[T;T⁻¹]} : derivative f = 0 ↔ ∃ a : ℤ, f = C a :=
  derivative_eq_zero_iff

/-! ### Non-examples -/

/-- The derivative is not multiplicative: `(T * T)' = 2T` but `T' * T' = 1`. -/
theorem derivative_mul_ne :
    derivative (T 1 * T 1 : ℤ[T;T⁻¹]) ≠ derivative (T 1) * derivative (T 1) := by
  rw [derivative_mul, derivative_TB]
  intro h
  have h1 := congrArg (eval₂ (RingHom.id ℤ) 1) h
  simp at h1

/-- No Laurent polynomial has derivative `T⁻¹`. -/
theorem derivative_ne_T_neg_one (f : ℤ[T;T⁻¹]) : derivative f ≠ T (-1) := by
  intro h
  have h1 := coeff_derivative f (-1)
  rw [h] at h1
  simp at h1

/-! ### The second derivative at `T = 1` -/

/-- The second derivative of `∑ aₙ T ^ n` at `T = 1` is `∑ n (n - 1) aₙ`. -/
theorem eval₂_one_second_derivative {R : Type*} [CommRing R] (f : R[T;T⁻¹]) :
    eval₂ (RingHom.id R) 1 (derivative (derivative f)) =
      f.coeff.sum fun n a => (n * (n - 1)) • a :=
  eval₂_one_derivative_derivative f

/-- The second derivative of an integral Laurent polynomial is even at `T = 1`, so that half of
it is an integer. -/
theorem even_eval₂_one_second_derivative (f : ℤ[T;T⁻¹]) :
    Even (eval₂ (RingHom.id ℤ) 1 (derivative (derivative f))) :=
  even_eval₂_one_derivative_derivative f

/-- For a symmetric integral Laurent polynomial `a₀ + ∑_{n > 0} aₙ (T ^ n + T ^ (-n))` the
second derivative at `T = 1` is `2 ∑_{n > 0} n² aₙ`. -/
theorem eval₂_one_second_derivative_of_symmetric {f : ℤ[T;T⁻¹]} (hf : invert f = f) :
    eval₂ (RingHom.id ℤ) 1 (derivative (derivative f)) =
      2 * f.coeff.sum fun n a => if 0 < n then n ^ 2 * a else 0 :=
  eval₂_one_derivative_derivative_of_invert_eq hf

/-- The first derivative of a symmetric integral Laurent polynomial vanishes at `T = 1`. -/
theorem eval₂_one_derivative_of_symmetric {f : ℤ[T;T⁻¹]} (hf : invert f = f) :
    eval₂ (RingHom.id ℤ) 1 (derivative f) = 0 :=
  eval₂_one_derivative_of_invert_eq hf

/-- For the normalised Alexander polynomial `T - 1 + T⁻¹` of the trefoil the second derivative at
`T = 1` is `2`. -/
theorem eval₂_one_second_derivative_trefoil :
    eval₂ (RingHom.id ℤ) 1 (derivative (derivative (T 1 - 1 + T (-1) : ℤ[T;T⁻¹]))) = 2 := by
  simp only [map_add, map_sub, derivative_TB, derivative_one, map_zsmul, map_zero]
  simp

/-- For the normalised Alexander polynomial `-T + 3 - T⁻¹` of the figure-eight knot the second
derivative at `T = 1` is `-2`. -/
theorem eval₂_one_second_derivative_figureEight :
    eval₂ (RingHom.id ℤ) 1 (derivative (derivative (-T 1 + 3 - T (-1) : ℤ[T;T⁻¹]))) = -2 := by
  have h3 : derivative (3 : ℤ[T;T⁻¹]) = 0 := by
    have h := derivative_C (3 : ℤ)
    rwa [map_ofNat] at h
  simp only [map_add, map_sub, map_neg, derivative_TB, h3, map_zsmul, map_zero]
  simp

/-- The second derivative at `T = 1` depends on the representative up to units: for `T³ - T² + T`,
which is `T²` times the normalised trefoil polynomial, it is `4`. -/
theorem eval₂_one_second_derivative_T_sq_mul_trefoil :
    eval₂ (RingHom.id ℤ) 1 (derivative (derivative (T 3 - T 2 + T 1 : ℤ[T;T⁻¹]))) = 4 := by
  simp only [map_add, map_sub, derivative_TB, map_zsmul]
  simp

end LaurentPolynomial.DerivativeSanity
