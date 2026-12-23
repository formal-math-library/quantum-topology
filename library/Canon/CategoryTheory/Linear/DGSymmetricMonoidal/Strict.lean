/-
Strictly monoidal dg symmetric monoidal categories.
-/
import Canon.CategoryTheory.Linear.DGSymmetricMonoidal

/-!
# Strict dg symmetric monoidal categories

A dg symmetric monoidal category is strictly monoidal when its two bracketings of three objects
are one object and the associator is the identity of that object.  The exchange is not asked to be
strict, and no unit object is asked for.  A unit object, where there is one, is strict when
tensoring with it is the identity on objects and morphisms.

## Main definitions

* `CategoryTheory.StrictDGSymmetricMonoidalCategory`: strictly monoidal structures.
* `CategoryTheory.StrictUnitalDGSymmetricMonoidalCategory`: those with a strict unit object.
-/

universe w v u

namespace CategoryTheory

open DGSymmetricMonoidalCategory

/-- A differential graded symmetric monoidal category that is strictly monoidal: the objects
`(X ⊗ Y) ⊗ Z` and `X ⊗ (Y ⊗ Z)` are equal and the associator is the identity of that object, so
that the two ways of tensoring three morphisms agree.  Nothing is asked of the exchange, and the
category is not required to have a unit object for the tensor product.

See more: costello-tcft-calabi-yau p.20
See more: costello-tcft-calabi-yau p.21
Convention: as in the source a unit object is neither given nor required; agreement of the two products of three morphisms is the naturality of the associator, here an identity. -/
class StrictDGSymmetricMonoidalCategory (R : outParam (Type w)) [CommRing R] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear R C] [ChainDGCategory R C]
    extends DGSymmetricMonoidalCategory R C where
  tensor_assoc : ∀ X Y Z : C, tensorObj (tensorObj X Y) Z = tensorObj X (tensorObj Y Z)
  associator_eq : ∀ X Y Z : C, (associator X Y Z).hom = eqToHom (tensor_assoc X Y Z)

/-- A strictly monoidal differential graded symmetric monoidal category with a strict unit object
`1`: the objects `1 ⊗ X` and `X ⊗ 1` are `X`, tensoring any morphism with the identity of `1`
gives that morphism, and the exchange of `X` with `1` is the identity of `X`.

See more: costello-tcft-calabi-yau p.18
See more: costello-tcft-calabi-yau p.21
Convention: this is a strict monoidal category in Mac Lane's sense, as disjoint union with the empty object is: the unit isomorphisms are identities, so compatibility of the exchange with them says that its value at the unit is an identity. -/
class StrictUnitalDGSymmetricMonoidalCategory (R : outParam (Type w)) [CommRing R] (C : Type u)
    [Category.{v} C] [Preadditive C] [Linear R C] [ChainDGCategory R C]
    extends StrictDGSymmetricMonoidalCategory R C where
  unit : C
  unit_tensor : ∀ X : C, tensorObj unit X = X
  tensor_unit : ∀ X : C, tensorObj X unit = X
  unit_tensorHom : ∀ {X Y : C} (f : X ⟶ Y),
    tensorHom (𝟙 unit) f ≫ eqToHom (unit_tensor Y) = eqToHom (unit_tensor X) ≫ f
  tensorHom_unit : ∀ {X Y : C} (f : X ⟶ Y),
    tensorHom f (𝟙 unit) ≫ eqToHom (tensor_unit Y) = eqToHom (tensor_unit X) ≫ f
  braiding_unit : ∀ X : C,
    (braiding X unit).hom = eqToHom ((tensor_unit X).trans (unit_tensor X).symm)

end CategoryTheory
