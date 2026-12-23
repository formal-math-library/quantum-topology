import Canon.CategoryTheory.Coherence.Basic
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Logic.Small.Defs
import Mathlib.Order.Fin.Basic

open CategoryTheory

namespace CategoryTheory.prod.WideningProbe

/-- The arrow `0 ⟶ 1` of the poset `Fin 2` seen as a category.


See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §3, p. 10.
Catalogue: qt-con-product-category. -/
def arrow01 : (0 : Fin 2) ⟶ 1 :=
  homOfLE (by decide)

/-- The negation of booleans, a morphism `Bool ⟶ Bool` of the category of types.


See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §3, p. 10.
Catalogue: qt-con-product-category. -/
def negBool : (Bool : Type 0) ⟶ Bool :=
  TypeCat.ofHom fun b => !b

/-- Mathlib's product category on a pair of categories of different sizes.
(1) In `CategoryTheory.prod (Type 0) (Fin 2)` a morphism `(Bool, 0) ⟶ (Bool, 1)` is a pair of a map
`Bool ⟶ Bool` and an arrow `0 ⟶ 1`; for `f = not` and `g = 0 ⟶ 1` the square (2) of the source
commutes, `(x × g)(f × y') = (f × y)(x' × g)`, both sides are the diagonal `f ×ₘ g`, and its first
component sends `true` to `false`.
(2) The two factors are not of one size: the objects of `Type 0` do not form a `0`-small type,
while those of `Fin 2` do.

See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §3, p. 10.
Catalogue: qt-con-product-category. -/
theorem prod_types_fin_two_not_one_size :
    (CategoryTheory.prod (Type 0) (Fin 2)).Hom (Bool, 0) (Bool, 1) =
        ((Bool ⟶ Bool) × ((0 : Fin 2) ⟶ 1)) ∧
      (Prod.mkHom (𝟙 Bool) arrow01 ≫ Prod.mkHom negBool (𝟙 (1 : Fin 2)) :
          ((Bool : Type 0), (0 : Fin 2)) ⟶ (Bool, 1)) =
        Prod.mkHom negBool (𝟙 (0 : Fin 2)) ≫ Prod.mkHom (𝟙 Bool) arrow01 ∧
      Prod.mkHom negBool (𝟙 (0 : Fin 2)) ≫ Prod.mkHom (𝟙 Bool) arrow01 =
        Prod.mkHom negBool arrow01 ∧
      (Prod.mkHom negBool arrow01).1 true = false ∧
      ¬ Small.{0} (Type 0) ∧ Small.{0} (Fin 2) := by
  refine ⟨rfl, Prod.hom_ext ?_ ?_, Prod.hom_ext ?_ ?_, ?_, not_small_type.{0, 0}, inferInstance⟩
  all_goals simp [negBool]

end CategoryTheory.prod.WideningProbe
