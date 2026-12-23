/-
Asymptotics and growth of the coloured Jones polynomials of a knot: statements.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.Algebra.LaurentBreadth
import Canon.ColoredJones.OfLink
import Canon.Knot.Complement
import Mathlib.Analysis.Complex.Exponential

/-!
# Asymptotics and growth of the coloured Jones polynomials of a knot

For a knot `K` of the 3-sphere and `n ≥ 1`, the coloured Jones polynomial `J_{K,n}(q)` of the
`n`-dimensional representation, with zero framing and value `1` on the unknot, is
`LaurentPolynomial.invert (ColoredJones.ofLink K n)`, written in `T = q^{1/4}`; the inversion
makes `q` the variable `t` of the Jones polynomial with `t⁻¹ V(L₊) - t V(L₋) =
(t^{1/2} - t^{-1/2}) V(L₀)`.  Each statement includes that only powers `T^{4k}`, the integral
powers of `q`, occur in it, so that its value at `q = e^z` is its value at `T = e^{z/4}`.

* `ColoredJones.exists_forall_norm_eval_exp_sub_sum_le`: the values `J_{K,n}(e^{α/n})` have an
  asymptotic expansion in powers of `1/n` to every order, uniformly for `α` near `0`, with
  coefficients rational in `e^α`.
* `ColoredJones.exists_tendsto_eval_exp_inv_alexander`: their limit is `1 / Δ_K(e^α)`.
* `ColoredJones.exists_forall_abs_exponent_le_pow`: the exponents of `q` in `J_{K,n}` are at
  most quadratic, so at most exponential, in `n`.
* `ColoredJones.exists_forall_abs_coeff_le_pow`: so are the coefficients.
-/

open scoped Manifold

open LaurentPolynomial

namespace ColoredJones

/-- **Strong asymptotic expansion of the coloured Jones polynomials near `q = 1`** (Garoufalidis
and Lê).  Let `K` be a knot in the 3-sphere and `J_{K,n}(q)` its coloured Jones polynomial for the
`n`-dimensional representation, with zero framing and value `1` on the unknot, a Laurent
polynomial in `q`.  There is an open set `U` of complex numbers with `0 ∈ U` such that for every
`α ∈ U` there are numbers `a 0, a 1, …` with, for every `N`, a constant `C > 0` for which
`|J_{K,n}(e^{α/n}) - ∑_{k ≤ N} a k / n^k| ≤ C / n^{N+1}` for all `n ≥ 1`.  Moreover there are
the normalised Alexander polynomial `Δ` of `K`, with no zero `e^α`, `α ∈ U`, and Laurent
polynomials `P k` with rational coefficients, `P 0 = 1`, such that for every `N` one constant `C`
gives `|J_{K,n}(e^{α/n}) - ∑_{k ≤ N} P_k(e^α) / Δ(e^α)^{2k+1} (α/n)^k| ≤ C (|α|/n)^{N+1}` for all
`α ∈ U` and `n ≥ 1`: the expansion with these coefficients is strong, that is uniform in `α`.

Catalogue: qt-thm-w-garoufalidisle-all-order-asymptotic-expansion-of
Convention: `J_{K,n}` is `invert (ColoredJones.ofLink K n)`, written in `T = q^{1/4}` and containing only powers `T^{4k}`, so `q = e^{α/n}` is `T = e^{α/(4n)}`; `K` is a smooth knot in the unit sphere of `ℝ⁴`.
First proved or stated (we believe): Garoufalidis, Lê (2005), An analytic version of the Melvin-Morton-Rozansky Conjecture [preprint]; Garoufalidis, Lê (2011), Asymptotics of the colored Jones function of a knot [also contains the result]. -/
theorem exists_forall_norm_eval_exp_sub_sum_le
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∀ n : ℕ, 1 ≤ n → ∀ j : ℤ, (invert (ofLink K n)).coeff j ≠ 0 → 4 ∣ j) ∧
    ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧
      (∀ α ∈ U, ∃ a : ℕ → ℂ, ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧
        ∀ n : ℕ, 1 ≤ n →
          ‖eval₂ (Int.castRingHom ℂ)
                (Units.mk0 (Complex.exp (α / (4 * n))) (Complex.exp_ne_zero _))
                (invert (ofLink K n)) -
              ∑ k ∈ Finset.range (N + 1), a k / (n : ℂ) ^ k‖ ≤
            C / (n : ℝ) ^ (N + 1)) ∧
      ∃ (Δ : ℤ[T;T⁻¹]) (P : ℕ → ℚ[T;T⁻¹]),
        Alexander.IsNormalizedAlexanderPolynomial K.complement Δ ∧ P 0 = 1 ∧
        (∀ α ∈ U,
          eval₂ (Int.castRingHom ℂ) (Units.mk0 (Complex.exp α) (Complex.exp_ne_zero _)) Δ ≠ 0) ∧
        ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ α ∈ U, ∀ n : ℕ, 1 ≤ n →
          ‖eval₂ (Int.castRingHom ℂ)
                (Units.mk0 (Complex.exp (α / (4 * n))) (Complex.exp_ne_zero _))
                (invert (ofLink K n)) -
              ∑ k ∈ Finset.range (N + 1),
                eval₂ (Rat.castHom ℂ) (Units.mk0 (Complex.exp α) (Complex.exp_ne_zero _)) (P k) /
                  eval₂ (Int.castRingHom ℂ) (Units.mk0 (Complex.exp α) (Complex.exp_ne_zero _)) Δ ^
                    (2 * k + 1) * (α / n) ^ k‖ ≤
            C * (‖α‖ / n) ^ (N + 1) :=
  sorry

/-- **The inverse Alexander polynomial as the limit of the coloured Jones polynomials**
(Garoufalidis and Lê).  Let `K` be a knot in the 3-sphere and `J_{K,n}(q)` its coloured Jones
polynomial for the `n`-dimensional representation, with zero framing and value `1` on the unknot,
a Laurent polynomial in `q` that is the Jones polynomial for `n = 2`.  The knot has exactly one
Alexander polynomial `Δ` with `Δ(t) = Δ(t⁻¹)` and `Δ(1) = 1`, and there is an open set `U` of
complex numbers with `0 ∈ U` such that for every `α ∈ U` the number `Δ(e^α)` is not zero and
`J_{K,n}(e^{α/n})` tends to `1 / Δ(e^α)` as `n → ∞`.

Catalogue: qt-thm-w-inverse-alexander-polynomial-as-the-limit-of-the
Convention: `J_{K,n}` is `invert (ColoredJones.ofLink K n)`, written in `T = q^{1/4}` and containing only powers `T^{4k}`, so `q = e^{α/n}` is `T = e^{α/(4n)}`; the Alexander polynomial is that of the complement of the knot.
First proved or stated (we believe): Garoufalidis, Lê (2005), An analytic version of the Melvin-Morton-Rozansky Conjecture [preprint]; Garoufalidis, Lê (2011), Asymptotics of the colored Jones function of a knot [also contains the result]. -/
theorem exists_tendsto_eval_exp_inv_alexander
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∀ n : ℕ, 1 ≤ n → ∀ j : ℤ, (invert (ofLink K n)).coeff j ≠ 0 → 4 ∣ j) ∧
    (∃! Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) ∧
    ∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ →
      ∃ U : Set ℂ, IsOpen U ∧ (0 : ℂ) ∈ U ∧ ∀ α ∈ U,
        eval₂ (Int.castRingHom ℂ) (Units.mk0 (Complex.exp α) (Complex.exp_ne_zero _)) Δ ≠ 0 ∧
        Filter.Tendsto
          (fun n : ℕ =>
            eval₂ (Int.castRingHom ℂ)
              (Units.mk0 (Complex.exp (α / (4 * n))) (Complex.exp_ne_zero _))
              (invert (ofLink K n)))
          Filter.atTop
          (nhds
            (1 / eval₂ (Int.castRingHom ℂ)
              (Units.mk0 (Complex.exp α) (Complex.exp_ne_zero _)) Δ)) :=
  sorry

/-- **Bounds on the degree of the coloured Jones polynomials** (Lê).  Let `K` be a knot in the
3-sphere and `J_{K,n}(q)` its coloured Jones polynomial for the `n`-dimensional representation,
with value `1` on the unknot.  There is a real number `C > 1` such that for every `n ≥ 1` each
exponent `j` of `T = q^{1/4}` in `J_{K,n}` is `4 * k` for an integer `k` with `|k| ≤ C^n` and with
`|k| ≤ C * n ^ 2`, and the span in `q` of `J_{K,n}`, a quarter of its breadth in `T` and `0` for
the zero polynomial, is at most `2 * C^n` and at most `2 * C * n ^ 2`: the degree and the span
grow at most quadratically in the colour, in particular at most exponentially.

Catalogue: qt-thm-w-exponential-growth-bound-on-the-degree-of-the-co
Convention: `J_{K,n}` is `invert (ColoredJones.ofLink K n)`, written in `T = q^{1/4}`; the exponent `k` of `q` is the exponent `4 * k` of `T`; the span of the zero polynomial is `0`.
First proved or stated (we believe): Lê (2004), The colored Jones polynomial and the A-polynomial of knots. -/
theorem exists_forall_abs_exponent_le_pow
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ C : ℝ, 1 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (∀ j : ℤ, (invert (ofLink K n)).coeff j ≠ 0 →
        ∃ k : ℤ, j = 4 * k ∧ |(k : ℝ)| ≤ C ^ n ∧ |(k : ℝ)| ≤ C * (n : ℝ) ^ 2) ∧
      (((invert (ofLink K n)).breadth.unbotD 0 : ℕ) : ℝ) / 4 ≤ 2 * C ^ n ∧
      (((invert (ofLink K n)).breadth.unbotD 0 : ℕ) : ℝ) / 4 ≤ 2 * C * (n : ℝ) ^ 2 :=
  sorry

/-- **Exponential bound on the coefficients of the coloured Jones polynomials** (Garoufalidis
and Lê).  Let `K` be a knot in the 3-sphere and `J_{K,n}(q)` its coloured Jones polynomial for
the `n`-dimensional representation, with zero framing and value `1` on the unknot.  It is a
Laurent polynomial in `q` with integer coefficients, and there is a real number `C > 0` such that
the sum of the absolute values of its coefficients, and with it the absolute value of the
coefficient of `q^k` for every integer `k`, is at most `C^n` for every `n ≥ 1`.

Catalogue: qt-thm-w-exponential-coefficient-bound-for-the-coloured-j
Convention: `J_{K,n}` is `invert (ColoredJones.ofLink K n)`, written in `T = q^{1/4}`, so the coefficient of `q^k` is that of `T^{4k}`; the other powers of `T` do not occur.
First proved or stated (we believe): Garoufalidis, Lê (2005), On the volume conjecture for small angles (preprint). -/
theorem exists_forall_abs_coeff_le_pow
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (∀ j : ℤ, (invert (ofLink K n)).coeff j ≠ 0 → 4 ∣ j) ∧
      (∀ k : ℤ, |((invert (ofLink K n)).coeff (4 * k) : ℝ)| ≤ C ^ n) ∧
      ∑ j ∈ (invert (ofLink K n)).coeff.support, |((invert (ofLink K n)).coeff j : ℝ)| ≤ C ^ n :=
  sorry

end ColoredJones
