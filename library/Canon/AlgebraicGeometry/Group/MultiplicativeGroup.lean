import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The multiplicative group

The multiplicative group `𝔾ₘ` is the affine group scheme over the integers whose ring of
functions is the ring `ℤ[T, T⁻¹]` of Laurent polynomials in one variable. Its group law is dual
to the Hopf algebra structure of `ℤ[T, T⁻¹]`, the group algebra of the group `ℤ`, in which the
coordinate `T` is group-like; Mathlib's functor `AlgebraicGeometry.hopfSpec` turns a commutative
Hopf algebra into a group scheme.

## Main definitions

* `AlgebraicGeometry.multiplicativeGroupScheme`: the group scheme `𝔾ₘ` over `Spec ℤ`.
-/

open CategoryTheory Opposite

open scoped LaurentPolynomial

namespace AlgebraicGeometry

/-- The multiplicative group `𝔾ₘ`, as an affine group scheme over the integers: the group object
in schemes over `Spec ℤ` given by the spectrum of the ring `ℤ[T, T⁻¹]` of Laurent polynomials in
one variable, its ring of regular functions, with the group law dual to the Hopf algebra
structure of `ℤ[T, T⁻¹]`, in which the comultiplication, the counit and the antipode send `T`
to `T ⊗ T`, to `1` and to `T⁻¹`. Its points with values in a field `F`, and in any commutative
ring, are the invertible elements under multiplication.

See more: fock-goncharov-cluster-ensembles p.3 -/
noncomputable def multiplicativeGroupScheme : Grp (Over (Spec (CommRingCat.of ℤ))) :=
  (hopfSpec (CommRingCat.of ℤ)).obj (op (CommHopfAlgCat.of ℤ ℤ[T;T⁻¹]))

end AlgebraicGeometry
