/-
The lowest and the highest degree in the first variable of a HOMFLY polynomial.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Finset.Max

/-!
# The `v`-degrees of a polynomial in `v` and `z`

An element of `ℤ[v, v⁻¹, z, z⁻¹]` is a Laurent polynomial in `z` with coefficients in
`ℤ[v, v⁻¹]`, as the values of `Homfly.polynomial` are. The powers of `v` that occur in it with a
non-zero coefficient are its non-zero columns; this file names the lowest and the highest of them.

## Main definitions

* `Homfly.lowestVDegree p`: the least `i` such that some monomial `v^i z^j` occurs in `p`.
* `Homfly.highestVDegree p`: the greatest such `i`.
-/

namespace Homfly

/-- The exponents `i` for which some monomial `v^i z^j` has a non-zero coefficient in `p`, where
`v` is the variable of the coefficient ring and `z` the variable outside. -/
noncomputable def vExponents (p : LaurentPolynomial (LaurentPolynomial ℤ)) : Finset ℤ :=
  p.coeff.support.biUnion fun j => (p.coeff j).coeff.support

/-- The lowest `v`-degree of `p ∈ ℤ[v, v⁻¹, z, z⁻¹]`: the least integer `i` such that some
monomial `v^i z^j` has a non-zero coefficient in `p`.

See more: kalman-meridian-twisting-closed p.2
Convention: `v` is the variable of the coefficient ring, as `l` in `Homfly.polynomial`; for `p = 0`, which has no monomial, the value is the adjoined top element. -/
noncomputable def lowestVDegree (p : LaurentPolynomial (LaurentPolynomial ℤ)) : WithTop ℤ :=
  (vExponents p).min

/-- The highest `v`-degree of `p ∈ ℤ[v, v⁻¹, z, z⁻¹]`: the greatest integer `i` such that some
monomial `v^i z^j` has a non-zero coefficient in `p`.

See more: kalman-meridian-twisting-closed p.2
Convention: `v` is the variable of the coefficient ring, as `l` in `Homfly.polynomial`; for `p = 0`, which has no monomial, the value is the adjoined bottom element. -/
noncomputable def highestVDegree (p : LaurentPolynomial (LaurentPolynomial ℤ)) : WithBot ℤ :=
  (vExponents p).max

end Homfly
