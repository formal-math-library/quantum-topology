/-
The Khovanov polynomial of an oriented link diagram as a sum of graded dimensions.
-/
import Canon.Khovanov.Homology
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The Khovanov polynomial as a sum of graded dimensions

Over a field `F` the Khovanov homology of an oriented link diagram in each homological degree
`r` is a graded vector space, and its graded dimension is a Laurent polynomial in `q`.  The
Khovanov polynomial is the generating function of these graded dimensions in a second variable
`t`.

## Main definitions

* `KhovanovB.qdim F W`: the graded dimension `∑ q ^ m * dim W m` of a family `W` of vector spaces
  indexed by the integers.
* `KhovanovB.poincarePolynomial F D o`: the Khovanov polynomial `∑ t ^ r * qdim H^r` of the
  oriented diagram `(D, o)` over `F`.
-/

namespace KhovanovB

open LaurentPolynomial

/-- The graded dimension `qdim W = ∑ q ^ m * dim W m` of a graded vector space over `F`, given by
its homogeneous parts `W m`, as a Laurent polynomial in `q`. -/
noncomputable def qdim (F : Type*) [Field F] (W : ℤ → Type*) [∀ m, AddCommGroup (W m)]
    [∀ m, Module F (W m)] : ℤ[T;T⁻¹] :=
  ∑ᶠ m : ℤ, Module.finrank F (W m) • (T m : ℤ[T;T⁻¹])

/-- The Khovanov polynomial `Kh_F(L) = ∑ t ^ r * qdim H^r` of an oriented link diagram
`L = (D, o)` over a field `F`, the sum running over all integers `r`.  Here `H^r` is the homology
in homological degree `r`, with coefficients in `F`, of the Khovanov complex of `L`: the bracket
of `D` with the homological degree shifted by `-n₋` and the degree of the grading by
`n₊ - 2 n₋`, so that its homogeneous parts are the spaces `KhovanovB.homology F D o r m`.  The
value is a Laurent polynomial in `t` whose coefficients are Laurent polynomials in `q`: the
coefficient of `t ^ r * q ^ j` is the dimension of the part of degree `j` of `H^r`.

See more: standard textbooks
See more: bar-natan-khovanov-2002 p.9
Convention: the outer variable is `t`, that of the coefficients `q`; a diagram is a code `Diagram.PD` with an orientation; all spaces are finite-dimensional and finitely many are nonzero, so no default value of a sum is taken. -/
noncomputable def poincarePolynomial (F : Type*) [Field F] (D : Diagram.PD) (o : D.Orientation) :
    (ℤ[T;T⁻¹])[T;T⁻¹] :=
  ∑ᶠ r : ℤ, C (qdim F fun m : ℤ => homology F D o r m) * (T r : (ℤ[T;T⁻¹])[T;T⁻¹])

end KhovanovB
