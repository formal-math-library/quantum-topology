/-
The Alexander module of a group with rational coefficients, and the Laurent polynomials in a
square root of the variable.
-/
import Canon.Alexander.Module
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The rational Alexander module

The Alexander module of a group `G` with a surjective homomorphism `φ` onto the infinite cyclic
group is a module over the integral Laurent polynomials `ℤ[T;T⁻¹]`.  Tensoring it with the
rational Laurent polynomials gives the Alexander module with rational coefficients, a module
over `ℚ[T;T⁻¹]`; for the group of a space it is the first rational homology of the infinite
cyclic covering that belongs to the kernel of `φ`.

Symmetric generators of ideals of `ℚ[T;T⁻¹]` may need half-integral powers of the variable.
The Laurent polynomials in a square root `t^{1/2}` of the variable `t` are again written
`ℚ[T;T⁻¹]`, with `T` standing for `t^{1/2}`, and the Laurent polynomials in `t` are included in
them by the substitution `T ↦ T ^ 2`.

## Main definitions

* `Alexander.rationalModule φ hφ`: the Alexander module of `(G, φ)` with rational coefficients.
* `Alexander.squareVariable`: the substitution `T ↦ T ^ 2` of rational Laurent polynomials.

Both are used by `Knot.Link.IsRationalAlexanderPolynomial`, the Alexander polynomial of a knot
in a rational homology sphere.
-/

open LaurentPolynomial TensorProduct

namespace Alexander

variable {G : Type*} [Group G]

/-- The Alexander module of a group `G` with a surjective homomorphism `φ` onto the infinite
cyclic group, taken with rational coefficients: the Alexander module `Alexander.Module φ hφ`,
which is the abelianised kernel of `φ` with `T` acting as conjugation by an element that `φ`
sends to the generator, tensored with the rational Laurent polynomials over the integral ones.
Its underlying rational vector space is the abelianised kernel tensored with `ℚ`; for the group
of a space this is the first rational homology of the infinite cyclic covering that belongs to
the kernel of `φ`, with `T` acting as a generating deck transformation. -/
noncomputable def rationalModule (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ) :
    ModuleCat ℚ[T;T⁻¹] :=
  letI : Algebra ℤ[T;T⁻¹] ℚ[T;T⁻¹] :=
    (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)).toAlgebra
  ModuleCat.of ℚ[T;T⁻¹] (ℚ[T;T⁻¹] ⊗[ℤ[T;T⁻¹]] (Alexander.Module φ hφ))

/-- The substitution `T ↦ T ^ 2` of rational Laurent polynomials: every exponent is doubled.
When the variable of the target is read as `t^{1/2}`, this is the inclusion of the Laurent
polynomials in `t` into the Laurent polynomials in `t^{1/2}`. -/
noncomputable def squareVariable : ℚ[T;T⁻¹] →+* ℚ[T;T⁻¹] :=
  AddMonoidAlgebra.mapDomainRingHom ℚ (zmultiplesHom ℤ (2 : ℤ))

end Alexander
