/-
Existence and uniqueness of the HOMFLY polynomial: statement.
-/
import Canon.Homfly.Invariant
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Existence and uniqueness of the HOMFLY polynomial

The ring `ℤ[a, a⁻¹, z, z⁻¹]` is the ring of Laurent polynomials in `z` whose coefficients are
Laurent polynomials in `a` over the integers; the variable `z` is `LaurentPolynomial.T 1` and the
variable `a` is the constant `LaurentPolynomial.C (LaurentPolynomial.T 1)`, a unit of the ring
whose inverse is the constant `LaurentPolynomial.C (LaurentPolynomial.T (-1))`.
-/

namespace Homfly

/-- There is exactly one HOMFLY polynomial with values in `ℤ[a, a⁻¹, z, z⁻¹]`: exactly one function
on the oriented links with at least one component in the 3-sphere, constant on isotopy classes,
which is `1` on the unknot and satisfies `a P(L₊) - a⁻¹ P(L₋) = z P(L₀)` on skein triples.

Catalogue: qt-thm-existence-and-well-definedness-of-the-homfly-polynomial
First proved or stated (we believe): Freyd, Yetter, Hoste, Lickorish, Millett, Ocneanu (1985), A new polynomial invariant of knots and links; Przytycki, Traczyk (1987), Invariants of links of Conway type. -/
theorem existsUnique_isHomflyPolynomial :
    ∃! P, IsHomflyPolynomial
      (Units.mkOfMulEqOne (LaurentPolynomial.C (LaurentPolynomial.T 1))
        (LaurentPolynomial.C (LaurentPolynomial.T (-1)))
        (by rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
          map_one]) : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ)
      (LaurentPolynomial.T 1) P := sorry

end Homfly
