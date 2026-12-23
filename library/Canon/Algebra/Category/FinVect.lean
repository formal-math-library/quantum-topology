/-
The tensor category of finite-dimensional vector spaces over a field.
-/
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# The tensor category `Vect(F)` of finite-dimensional vector spaces

For a field `F`, the finite-dimensional vector spaces over `F` and the `F`-linear maps between
them form a category, and the tensor product over `F` with the unit `F` makes it a tensor
category.  Mathlib has this category as `FGModuleCat F`, with its monoidal structure; this file
gives it the name used in the literature on topological quantum field theories.

## Main definitions

* `FinVect F`: the tensor category of finite-dimensional vector spaces over the field `F`.
-/

universe u

/-- The tensor category `Vect(F)` of finite-dimensional vector spaces over a field `F`.  An object
is a finite-dimensional vector space over `F`, a morphism from `V` to `W` is an `F`-linear map
`V → W`, composition is composition of maps and the identity of `V` is the identity map.  The
tensor product of objects is the tensor product `V ⊗_F W` of vector spaces, the tensor product of
morphisms is the tensor product `f ⊗ g` of linear maps, and the unit object is `F` itself.

See more: sawin-direct-sum-indecomposable-tqft p.2
See more: sawin-direct-sum-indecomposable-tqft p.3
Convention: this is Mathlib's category `FGModuleCat F` of finitely generated modules over `F` with its monoidal structure; the vector spaces lie in the universe of `F`. -/
abbrev FinVect (F : Type u) [Field F] : Type (u + 1) :=
  FGModuleCat.{u} F
