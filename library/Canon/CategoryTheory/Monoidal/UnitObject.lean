/-
Unit objects of a tensor product with an associativity constraint.
-/
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Products.Associator

/-!
# Unit objects

A monoidal category may be given by a category `C`, a tensor product bifunctor `C × C ⥤ C`, an
associativity constraint, an object `1` and an isomorphism `ι : 1 ⊗ 1 ≅ 1`, subject to the pentagon
axiom and to the axiom that tensoring with `1` on either side is an equivalence of `C` with itself.
No unit constraints are part of the data.  The pair `(1, ι)` is the unit object.

## Main definitions

* `CategoryTheory.UnitObject tensor a`: the unit objects `(1, ι)` which make the category `C`, the
  bifunctor `tensor` and the associativity constraint `a` a monoidal category in this sense.
-/

open CategoryTheory
open scoped CategoryTheory.Prod

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]

/-- A unit object for a bifunctor `tensor : C × C ⥤ C`, written `⊗`, and a natural isomorphism `a`
with components `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)`: an object `obj`, written `1`, and an isomorphism
`ι : 1 ⊗ 1 ≅ 1` such that `(C, ⊗, a, 1, ι)` is a monoidal category.  This means that `a` satisfies
the pentagon axiom and that the two functors `X ↦ 1 ⊗ X` and `X ↦ X ⊗ 1` are equivalences from `C`
to `C`.  Nothing is asked of `ι` beyond being an isomorphism.

See more: egno-tensor-categories p.38
See more: egno-tensor-categories p.39 -/
structure UnitObject (tensor : C × C ⥤ C)
    (a : tensor.prod (𝟭 C) ⋙ tensor ≅ prod.associator C C C ⋙ (𝟭 C).prod tensor ⋙ tensor) where
  /-- The distinguished object `1`. -/
  obj : C
  /-- The chosen isomorphism from `1 ⊗ 1` to `1`. -/
  ι : tensor.obj (obj, obj) ≅ obj
  /-- The pentagon axiom for the associativity constraint. -/
  pentagon : ∀ W X Y Z : C,
    tensor.map (a.hom.app ((W, X), Y) ×ₘ 𝟙 Z) ≫ a.hom.app ((W, tensor.obj (X, Y)), Z) ≫
        tensor.map (𝟙 W ×ₘ a.hom.app ((X, Y), Z)) =
      a.hom.app ((tensor.obj (W, X), Y), Z) ≫ a.hom.app ((W, X), tensor.obj (Y, Z))
  /-- Tensoring with `1` on the left is an equivalence. -/
  isEquivalence_tensorLeft : (Prod.sectR obj C ⋙ tensor).IsEquivalence
  /-- Tensoring with `1` on the right is an equivalence. -/
  isEquivalence_tensorRight : (Prod.sectL C obj ⋙ tensor).IsEquivalence

end CategoryTheory
