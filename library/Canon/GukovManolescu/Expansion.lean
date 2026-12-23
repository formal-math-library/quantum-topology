import Canon.Algebra.LaurentPolynomial.BalancedExpansion
import Mathlib.RingTheory.HahnSeries.Multiplication

/-!
# The two-variable series and its boundary value

A Gukov–Manolescu series `½ ∑_{m odd ≥ 1} f_m(q) (x^{m/2} - x^{-m/2})` is kept by its coefficient
at every power `x^{k/2}`.  The quantum torus acts on such series, and the values that the series
must take at `q = e^h` come from the balanced expansion.

## Main definitions

* `GukovManolescu.antisymmetrization f`: the coefficients of `½ ∑ f_m (x^{m/2} - x^{-m/2})`.
* `GukovManolescu.operatorAction α φ`: the operator `∑ α_j(x) ŷ^j` applied to a series.
* `GukovManolescu.boundaryCoeff Δ P r k`: the coefficient of `h^r x^{k/2}` in the balanced
  expansion of `(x^{1/2} - x^{-1/2}) ∑_r P_r(x) Δ(x)^{-(2r+1)} h^r`.
-/

open scoped LaurentPolynomial
open LaurentPolynomial

namespace GukovManolescu

/-- The **antisymmetrization** `½ (Ψ(x) - Ψ(x⁻¹))` of `Ψ(x) = ∑_{m ≥ 1 odd} f_m(q) x^{m/2}`,
given by its coefficient at `x^{k/2}`: half the difference of the coefficient of `Ψ` at `x^{k/2}`,
which is `f_k` for odd `k > 0`, and that at `x^{-k/2}`, which is `f_{-k}` for odd `k < 0`.  This
is the series `½ ∑_{m ≥ 1 odd} f_m(q) (x^{m/2} - x^{-m/2})`.  These are all the series in odd powers
of `x^{1/2}` that change sign under `x ↦ x⁻¹` (`GukovManolescu.range_antisymmetrization`), and they
determine the `f_m` with `m` odd and positive and depend on no other value of `f`
(`GukovManolescu.antisymmetrization_eq_iff`).

See more: gukov-manolescu-two-variable-series p.41; gukov-manolescu-two-variable-series p.5; park-large-color-r p.1
Convention: `m` runs over the odd positive integers, as `F_K` has only odd powers of `x^{1/2}`; so `Ψ` has no term of even or negative index and the values of `f` there are outside the domain and unused. -/
noncomputable def antisymmetrization (f : ℤ → HahnSeries ℚ ℚ) (k : ℤ) : HahnSeries ℚ ℚ :=
  (1 / 2 : ℚ) • ((if Odd k ∧ 0 < k then f k else 0) - (if Odd k ∧ k < 0 then f (-k) else 0))

/-- A Laurent polynomial in `T = q^{1/2}` read as a series in rational powers of `q`: `T ↦ q^{1/2}`. -/
noncomputable def halfPowerSeries : ℚ[T;T⁻¹] →+* HahnSeries ℚ ℚ :=
  eval₂ HahnSeries.C
    { val := HahnSeries.single (1 / 2 : ℚ) (1 : ℚ)
      inv := HahnSeries.single (-(1 / 2) : ℚ) (1 : ℚ)
      val_inv := by simp [HahnSeries.single_mul_single]
      inv_val := by simp [HahnSeries.single_mul_single] }

/-- The action of an operator `∑_j α_j(x̂) ŷ^j` of the quantum torus on a series in powers of
`x^{1/2}` with coefficients `φ k` at `x^{k/2}`, series in rational powers of `q`: `x̂` multiplies
by `x`, `ŷ` substitutes `q x` for `x`, so `x^{l/2}` goes to `q^{l/2} x^{l/2}`, and the
coefficients stand on the left.  The rules for scalars, `x̂` and `ŷ` determine this action:
`GukovManolescu.eq_operatorAction_iff`.  On the values at `x = q^n` of a finite series it is the
action of the quantum torus on functions of `n` (`GukovManolescu.finsum_operatorAction`).  The value
at `k` is the coefficient of `x^{k/2}` of the image; it is a finite sum.

See more: gukov-manolescu-two-variable-series p.6; park-large-color-r p.1
Convention: `α` is in the variables of `QHolonomic.polynomialOperator`, inner `x̂ = M` (multiplication of a sequence by `q^n`) and outer `ŷ = L` (shift), its coefficients Laurent polynomials in `T = q^{1/2}`; `q x` is substituted, the substitution that matches `f(n) ↦ f(n + 1)` at `x = q^n`. -/
noncomputable def operatorAction (α : Polynomial (Polynomial ℚ[T;T⁻¹]))
    (φ : ℤ → HahnSeries ℚ ℚ) (k : ℤ) : HahnSeries ℚ ℚ :=
  α.sum fun j a => a.sum fun i r =>
    halfPowerSeries r * HahnSeries.single ((j : ℚ) * (k - 2 * i) / 2) (1 : ℚ) * φ (k - 2 * i)

/-- The coefficient of `h^r x^{k/2}` in the series
`(x^{1/2} - x^{-1/2}) ∑_r P_r(x) Δ(x)^{-(2r+1)} h^r` in which each rational function of `x` is
replaced by its balanced expansion in powers of `x^{1/2}`. It is the average of the coefficients of
`s^k`, `s = x^{1/2}`, in the expansions of this function as `x → 0` and as `x → ∞` (theorem
`GukovManolescu.boundaryCoeff_eq_average`).

See more: gukov-manolescu-two-variable-series p.6; park-large-color-r p.1
Convention: `P r` is the coefficient of `h^r`, with no `r!`, as in `MelvinMorton.IsRozanskyExpansion`. -/
noncomputable def boundaryCoeff (Δ : ℤ[T;T⁻¹]) (P : ℕ → ℚ[T;T⁻¹]) (r : ℕ) (k : ℤ) : ℚ :=
  balancedExpansion ((T 1 - T (-1)) * eval₂ C (isUnit_T 2).unit (P r))
    (eval₂ ((C : ℚ →+* ℚ[T;T⁻¹]).comp (Int.castRingHom ℚ)) (isUnit_T 2).unit Δ ^ (2 * r + 1)) k

end GukovManolescu
