/-
The Alexander polynomial of a Seifert matrix.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The Alexander polynomial read off a Seifert matrix

For a Seifert matrix `V` of an oriented link the Laurent polynomial `det (V - t Vᵀ)` is an
Alexander polynomial of the link.  The formula makes sense for every square integer matrix.

## Main definition

* `Matrix.seifertAlexander V`: the Laurent polynomial `det (V - t Vᵀ)`.
-/

open scoped LaurentPolynomial

namespace Matrix

/-- The **Alexander polynomial** read off a Seifert matrix `V`: the determinant of `V - t Vᵀ` in
`ℤ[t, t⁻¹]`, where `t` is the variable `T 1`.  For a Seifert matrix of a link it is an Alexander
polynomial of the link, and another Seifert matrix of the same link changes it by a unit
`± t ^ k`.

See more: kindred-simple-proof-crowell p.3
Convention: the formula is taken for every square integer matrix, with value `1` for the empty matrix; it is one representative, not normalised. -/
noncomputable def seifertAlexander {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℤ) :
    ℤ[T;T⁻¹] :=
  (V.map LaurentPolynomial.C -
    (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • V.transpose.map LaurentPolynomial.C).det

end Matrix
