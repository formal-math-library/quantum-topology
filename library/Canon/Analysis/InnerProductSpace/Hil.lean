import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.CategoryTheory.Category.Basic

/-!
# The category of Hilbert spaces

The category `Hil` has the complex Hilbert spaces as objects and the bounded linear maps as
morphisms.

## Main definitions

* `Hil`: a complex Hilbert space, bundled; the type of objects.
* `Hil.category`: the category structure, with the bounded linear maps as morphisms.

## Implementation notes

The adjoint of a morphism is Mathlib's `ContinuousLinearMap.adjoint`. It is determined by the
inner products of the two spaces, so it is not a field of the structure.
-/

universe u

open CategoryTheory

/-- A complex Hilbert space, bundled: a type with the structure of a complete inner product space
over `ℂ`. There is no condition on the dimension, and none of separability. -/
structure Hil : Type (u + 1) where
  /-- The underlying type of the Hilbert space. -/
  carrier : Type u
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [innerProductSpace : InnerProductSpace ℂ carrier]
  [completeSpace : CompleteSpace carrier]

namespace Hil

instance : CoeSort Hil.{u} (Type u) := ⟨carrier⟩

instance instNormedAddCommGroup (X : Hil.{u}) : NormedAddCommGroup X := X.normedAddCommGroup

instance instInnerProductSpace (X : Hil.{u}) : InnerProductSpace ℂ X := X.innerProductSpace

instance instCompleteSpace (X : Hil.{u}) : CompleteSpace X := X.completeSpace

/-- The category `Hil` of Hilbert spaces: the objects are the complex Hilbert spaces, a morphism
from `X` to `Y` is a bounded linear map from `X` to `Y`, the identity of `X` is the identity map,
and the composite of `f : X ⟶ Y` with `g : Y ⟶ Z` is the map `x ↦ g (f x)`.

Convention: a bounded linear map is Mathlib's continuous linear map `X →L[ℂ] Y`. The adjoint `f*` of a morphism `f` is not further data: it is the only morphism with `⟪f x, y⟫ = ⟪x, f* y⟫`, Mathlib's `ContinuousLinearMap.adjoint f`.

See more: sawin-direct-sum-indecomposable-tqft p.3
See more: sawin-direct-sum-indecomposable-tqft p.3 -/
instance category : Category Hil.{u} where
  Hom X Y := X →L[ℂ] Y
  id X := ContinuousLinearMap.id ℂ X
  comp f g := g.comp f

/-- A morphism of `Hil` is applied to vectors as the bounded linear map that it is. -/
instance instFunLike (X Y : Hil.{u}) : FunLike (X ⟶ Y) X Y :=
  inferInstanceAs (FunLike (X →L[ℂ] Y) X Y)

end Hil
