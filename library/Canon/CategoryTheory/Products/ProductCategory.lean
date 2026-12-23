/-
The product of two categories.
-/
import Mathlib.CategoryTheory.Products.Basic

/-!
# The product category

For categories `C` and `D`, the product category has the ordered pairs of an object of `C` and
an object of `D` as objects.  It can be presented by the morphisms `f × y` and `x × g` that move
one coordinate only, subject to functoriality in each coordinate and to the commutation of the
squares formed by a morphism of `C` and a morphism of `D`; equivalently, a morphism is a pair of
morphisms, composed coordinatewise.  Mathlib has this category as the instance on `C × D`; this
file names it.

## Main definitions

* `CategoryTheory.productCategory`: the category structure of the product of two categories.
-/

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

/-- The product category `C × D` of two categories: the category structure on the type of
ordered pairs `(x, y)` of an object `x` of `C` and an object `y` of `D`, in which a morphism from
`(x, y)` to `(x', y')` is a pair of a morphism `x ⟶ x'` of `C` and a morphism `y ⟶ y'` of `D`,
with coordinatewise composition and identities.

See more: baez-dolan-higher-dimensional-algebra-tqft p.10
Convention: this is Mathlib's category structure `CategoryTheory.prod'` on `C × D`; the generators `f × y` and `x × g` of the source's presentation are the pairs `f ×ₘ 𝟙 y` and `𝟙 x ×ₘ g`, and `f ≫ g` is `f` followed by `g`. -/
abbrev productCategory (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    Category.{max v₁ v₂} (C × D) :=
  prod' C D

end CategoryTheory
