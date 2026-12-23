/-
The graded Euler characteristic and the Poincaré polynomial of Khovanov homology.
-/
import Canon.Khovanov.Homology
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The graded Euler characteristic and the Khovanov polynomial

The Khovanov homology of an oriented link diagram over a field is a family of finite-dimensional
vector spaces `H^{i,j}`, indexed by the height `i` and the degree `j`, of which only finitely many
are nonzero.  Its dimensions are collected in two Laurent polynomials.

## Main definitions

* `KhovanovB.gradedEulerChar`: the graded Euler characteristic `∑ (-1) ^ i * q ^ j * dim H^{i,j}`,
  a Laurent polynomial in `q`.
* `KhovanovB.khovanovPolynomial`: the graded Poincaré polynomial `∑ t ^ i * q ^ j * dim H^{i,j}`,
  a Laurent polynomial in `t` whose coefficients are Laurent polynomials in `q`.
-/

namespace KhovanovB

open LaurentPolynomial

/-- The graded Euler characteristic of the Khovanov complex of an oriented link diagram over a
field `F`: the alternating sum, over the heights `i`, of the graded dimensions of the homology
groups, that is the Laurent polynomial `∑ (-1) ^ i * q ^ j * dim H^{i,j}` in the variable `q`, the
sum running over all pairs `(i, j)` of integers.  It is the general `Module.gradedEulerChar` of
the family of these groups.

See more: lauda-intro-diagrammatic-sl2 p.3
See more: bar-natan-khovanov-2002 p.5
Convention: the complex is the Khovanov complex of an oriented diagram over a field, in the variable `q`; all groups are finite-dimensional and finitely many are nonzero, so no default value is taken. -/
noncomputable def gradedEulerChar (F : Type*) [Field F] (D : Diagram.PD) (o : D.Orientation) :
    ℤ[T;T⁻¹] :=
  ∑ᶠ p : ℤ × ℤ,
    ((p.1.negOnePow : ℤ) * (Module.finrank F (homology F D o p.1 p.2) : ℤ)) • (T p.2 : ℤ[T;T⁻¹])

/-- The Khovanov polynomial `Kh` of an oriented link diagram over a field `F`: the graded
Poincaré polynomial `∑ t ^ i * q ^ j * dim H^{i,j}` of its Khovanov complex, the sum running over
all pairs `(i, j)` of integers.  It is a Laurent polynomial in `t`, the variable of the heights,
whose coefficients are Laurent polynomials in `q`, the variable of the degrees.

See more: bar-natan-khovanov-2002 p.9
Convention: the ground ring is a field; the outer variable is `t`, that of the coefficients `q`; all groups are finite-dimensional and finitely many pairs `(i, j)` have a nonzero group, so no default value is taken. -/
noncomputable def khovanovPolynomial (F : Type*) [Field F] (D : Diagram.PD) (o : D.Orientation) :
    (ℤ[T;T⁻¹])[T;T⁻¹] :=
  ∑ᶠ p : ℤ × ℤ,
    Module.finrank F (homology F D o p.1 p.2) • (C (T p.2 : ℤ[T;T⁻¹]) * T p.1 : (ℤ[T;T⁻¹])[T;T⁻¹])

end KhovanovB
