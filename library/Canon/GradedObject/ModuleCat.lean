/-
Graded vector spaces: the graded tensor product and finite dimensionality.
-/
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.GradedObject.Monoidal
import Mathlib.RingTheory.Finiteness.Defs

/-!
# Graded vector spaces

For a commutative ring `k` and a type `I`, the `I`-graded `k`-modules with the linear maps of
degree `0` form Mathlib's category `GradedObject I (ModuleCat k)`: an object is a family of
`k`-modules `X i`, for `i : I`, and a morphism is a family of linear maps `X i → Y i`.

When `I` is an additive monoid this category has the graded tensor product, in which degrees add:
`(X ⊗ Y) j` is the direct sum of the modules `X i₁ ⊗ Y i₂` over the pairs with `i₁ + i₂ = j`, and
the unit is `k` in degree `0`.  Mathlib constructs it (`GradedObject.monoidalCategory`) for every
monoidal category in which the relevant coproducts exist and are preserved by the tensor product
in each variable.  This file proves these hypotheses for modules, so that Mathlib's instance
applies to `GradedObject I (ModuleCat k)`.

## Main definitions

* `CategoryTheory.GradedObject.isFiniteDimensional I k`: the property of a graded vector space of
  being finite dimensional.
-/

open CategoryTheory Limits MonoidalCategory

open scoped DirectSum

universe u w w'

/-- Tensoring on the right with a module preserves colimits: it is isomorphic, by the symmetry, to
tensoring on the left, which is a left adjoint. -/
instance ModuleCat.preservesColimitsOfSize_curriedTensor_flip_objB (k : Type u) [CommRing k]
    (X : ModuleCat.{u} k) :
    PreservesColimitsOfSize.{w, w'} ((curriedTensor (ModuleCat.{u} k)).flip.obj X) :=
  preservesColimits_of_natIso (F := (curriedTensor (ModuleCat.{u} k)).obj X)
    (NatIso.ofComponents (fun Y => β_ X Y) (by intros; simp))

namespace CategoryTheory.GradedObject

section Tensor

variable {I : Type} [AddMonoid I] {k : Type u} [CommRing k]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Two graded modules have a graded tensor product. -/
instance hasTensor_moduleCat (X₁ X₂ : GradedObject I (ModuleCat.{u} k)) : HasTensor X₁ X₂ :=
  inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The triple graded tensor product of graded modules is computed by `(X₁ ⊗ X₂) ⊗ X₃`. -/
instance hasGoodTensor₁₂Tensor_moduleCat (X₁ X₂ X₃ : GradedObject I (ModuleCat.{u} k)) :
    HasGoodTensor₁₂Tensor X₁ X₂ X₃ :=
  inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The triple graded tensor product of graded modules is computed by `X₁ ⊗ (X₂ ⊗ X₃)`. -/
instance hasGoodTensorTensor₂₃_moduleCat (X₁ X₂ X₃ : GradedObject I (ModuleCat.{u} k)) :
    HasGoodTensorTensor₂₃ X₁ X₂ X₃ :=
  inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Maps out of a fourfold graded tensor product of graded modules are determined by their
restrictions to the tensor products of four homogeneous parts. -/
instance hasTensor₄ObjExt_moduleCat (X₁ X₂ X₃ X₄ : GradedObject I (ModuleCat.{u} k)) :
    HasTensor₄ObjExt X₁ X₂ X₃ X₄ :=
  inferInstance

end Tensor

/-- An `I`-graded vector space `X` over a field `k` is **finite dimensional** when its total
space, the direct sum `⨁ i, X i` of its homogeneous parts, is a finite dimensional vector space:
every homogeneous part is finite dimensional and all but finitely many of them are zero.  The
finite dimensional graded vector spaces, with the linear maps of degree `0`, are the category
`GrVect` of the source.

See more: bcgp-non-semisimple-tqft p.36 -/
def isFiniteDimensional (I : Type) [DecidableEq I] (k : Type u) [Field k] :
    ObjectProperty (GradedObject I (ModuleCat.{u} k)) :=
  fun X => Module.Finite k (⨁ i, X i)

end CategoryTheory.GradedObject
