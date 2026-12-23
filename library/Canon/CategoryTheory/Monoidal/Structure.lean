import Mathlib.CategoryTheory.Products.Associator

/-!
# Monoidal structures on a category, as a quintuple of data with two axioms

A monoidal category is a category `C` with a tensor product bifunctor `⊗ : C × C ⥤ C`, an
associativity constraint `a`, a unit object `1` and unit constraints `l`, `r`, subject to the
pentagon and triangle axioms. `MonoidalStructure C` is the quintuple `(⊗, a, 1, l, r)` on a
given category `C`, with the constraints as natural isomorphisms of functors.
-/

namespace CategoryTheory

universe v u

/-- The data `(⊗, a, 1, l, r)` making a category `C` a monoidal category:

* `tensor` is the tensor product bifunctor `C × C ⥤ C`, written `(X, Y) ↦ X ⊗ Y`;
* `associator` is the associativity constraint, a natural isomorphism with components
  `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)`, between the two functors `C × (C × C) ⥤ C`;
* `unit` is the unit object `1`;
* `leftUnitor` and `rightUnitor` are the unit constraints, natural isomorphisms with
  components `1 ⊗ X ≅ X` and `X ⊗ 1 ≅ X`;
* `pentagon` and `triangle` are the two axioms, in diagrammatic order of composition.

See more: egno-tensor-categories p.42
See more: egno-tensor-categories p.38
See more: schommer-pries-thesis-2d-extended-tqft p.283 -/
structure MonoidalStructure (C : Type u) [Category.{v} C] where
  /-- The tensor product bifunctor. -/
  tensor : C × C ⥤ C
  /-- The associativity constraint, natural in the three objects. -/
  associator : (prod.associativity C C C).inverse ⋙ tensor.prod (𝟭 C) ⋙ tensor ≅
    (𝟭 C).prod tensor ⋙ tensor
  /-- The unit object. -/
  unit : C
  /-- The left unit constraint, natural in the object. -/
  leftUnitor : Prod.sectR unit C ⋙ tensor ≅ 𝟭 C
  /-- The right unit constraint, natural in the object. -/
  rightUnitor : Prod.sectL C unit ⋙ tensor ≅ 𝟭 C
  /-- The pentagon axiom: the two morphisms `((W ⊗ X) ⊗ Y) ⊗ Z ⟶ W ⊗ (X ⊗ (Y ⊗ Z))` agree. -/
  pentagon : ∀ W X Y Z : C,
    associator.hom.app (tensor.obj (W, X), Y, Z) ≫ associator.hom.app (W, X, tensor.obj (Y, Z)) =
      tensor.map (Prod.mkHom (associator.hom.app (W, X, Y)) (𝟙 Z)) ≫
        associator.hom.app (W, tensor.obj (X, Y), Z) ≫
          tensor.map (Prod.mkHom (𝟙 W) (associator.hom.app (X, Y, Z)))
  /-- The triangle axiom: the two morphisms `(X ⊗ 1) ⊗ Y ⟶ X ⊗ Y` agree. -/
  triangle : ∀ X Y : C,
    associator.hom.app (X, unit, Y) ≫ tensor.map (Prod.mkHom (𝟙 X) (leftUnitor.hom.app Y)) =
      tensor.map (Prod.mkHom (rightUnitor.hom.app X) (𝟙 Y))

end CategoryTheory
