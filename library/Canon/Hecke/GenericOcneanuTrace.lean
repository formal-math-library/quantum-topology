import Canon.Hecke.Tower
import Canon.Lemmas.Hecke.LimitTrace
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The Ocneanu trace on the union of the tower, with indeterminate parameters

Over the ring `ℤ[q, q⁻¹, z]` the Hecke algebras with the quadratic relation
`g ^ 2 = (q - 1) g + q` form a tower, and the Ocneanu trace is one linear functional on its
union, the inductive limit `HeckeAlgebraB.Limit`.  This file defines that functional by the three
properties which determine it.

## Main definitions

* `HeckeAlgebraB.genericOcneanuTrace`: the functional on the limit, with values in
  `ℤ[q, q⁻¹, z]`.

## Main results

* `HeckeAlgebraB.exists_genericOcneanuTrace`: there is a functional with the three properties.

## Implementation notes

The ring `ℤ[q, q⁻¹, z]` is the ring of polynomials in `z` whose coefficients are Laurent
polynomials in `q` over the integers: `z` is `Polynomial.X` and `q` is the constant
`Polynomial.C (LaurentPolynomial.T 1)`, named `HeckeAlgebraB.genericQ`.  There is a functional
with the three properties (`HeckeAlgebraB.exists_genericOcneanuTrace`, from
`HeckeAlgebraB.exists_limit_trace`), and the definition takes one by `Classical.choose`; there is
only one (`HeckeAlgebraB.limit_trace_unique`).  The family of functionals on the stages of the
tower for arbitrary parameters in an arbitrary ring is `HeckeAlgebraB.ocneanuTrace`; the tests
identify the restrictions of the functional defined here with it.
-/

namespace HeckeAlgebraB

/-- The variable `q` of the ring `ℤ[q, q⁻¹, z]`: the constant polynomial in `z` whose value is
the variable of the Laurent polynomials. -/
noncomputable def genericQ : Polynomial (LaurentPolynomial ℤ) :=
  Polynomial.C (LaurentPolynomial.T 1)

/-- Over `ℤ[q, q⁻¹, z]` there is a linear functional `tr` on the inductive limit of the tower of
Hecke algebras with the quadratic relation `g ^ 2 = (q - 1) g + q` such that `tr 1 = 1`,
`tr (x * y) = tr (y * x)` for all `x` and `y`, and `tr (x * g) = z * tr x` whenever `x` comes from
the algebra on `n + 1` strands and `g` is the last generator of the algebra on `n + 2` strands. -/
theorem exists_genericOcneanuTrace :
    ∃ tr : Limit (Polynomial (LaurentPolynomial ℤ)) (genericQ - 1) genericQ →ₗ[Polynomial
        (LaurentPolynomial ℤ)] Polynomial (LaurentPolynomial ℤ),
      tr 1 = 1 ∧ (∀ x y, tr (x * y) = tr (y * x)) ∧
        ∀ (n : ℕ) (x : HeckeAlgebraB _ (genericQ - 1) genericQ (n + 1)),
          tr (toLimit _ _ (n + 1) x * toLimit _ _ (n + 2) (T _ _ (n := n + 2) (Fin.last n))) =
            Polynomial.X * tr (toLimit _ _ (n + 1) x) :=
  exists_limit_trace (genericQ - 1) genericQ Polynomial.X

/-- The Ocneanu trace on the union of the tower of Hecke algebras of type `A` over the ring
`ℤ[q, q⁻¹, z]`, the algebras with the quadratic relation `g ^ 2 = (q - 1) g + q`: the linear
functional `tr` on the inductive limit of the tower, with values in `ℤ[q, q⁻¹, z]`, such that
`tr 1 = 1`, `tr (x * y) = tr (y * x)` for all `x` and `y`, and `tr (x * g) = z * tr x` whenever
`x` comes from the algebra on `n + 1` strands and `g` is the last generator of the algebra on
`n + 2` strands.  There is such a functional (`HeckeAlgebraB.exists_genericOcneanuTrace`), and
only one (`HeckeAlgebraB.limit_trace_unique`).

See more: birman-brendle-braids-survey p.48
See more: birman-brendle-braids-survey p.48
Convention: the ring is that of polynomials in `z` over the Laurent polynomials in `q` over `ℤ`; the union is the limit of the tower; the stage on `n` strands is `H_n` of the source, so `x` ranges over `H_{n+1}` and `g` is `g_{n+1}`, `n ≥ 0`; the functional with the three properties exists and is unique. -/
noncomputable def genericOcneanuTrace :
    Limit (Polynomial (LaurentPolynomial ℤ)) (genericQ - 1) genericQ →ₗ[Polynomial
      (LaurentPolynomial ℤ)] Polynomial (LaurentPolynomial ℤ) :=
  Classical.choose
    (p := fun tr : Limit (Polynomial (LaurentPolynomial ℤ)) (genericQ - 1) genericQ →ₗ[Polynomial
        (LaurentPolynomial ℤ)] Polynomial (LaurentPolynomial ℤ) =>
      tr 1 = 1 ∧ (∀ x y, tr (x * y) = tr (y * x)) ∧
        ∀ (n : ℕ) (x : HeckeAlgebraB _ (genericQ - 1) genericQ (n + 1)),
          tr (toLimit _ _ (n + 1) x * toLimit _ _ (n + 2) (T _ _ (n := n + 2) (Fin.last n))) =
            Polynomial.X * tr (toLimit _ _ (n + 1) x))
    exists_genericOcneanuTrace

end HeckeAlgebraB
