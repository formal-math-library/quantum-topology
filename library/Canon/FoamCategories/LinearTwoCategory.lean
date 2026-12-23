/-
The structure of a linear 2-category on a type of objects.
-/
import Canon.CategoryTheory.Bicategory.Linear.BicategoryLinear

/-!
# Linear 2-category structures

* `FoamCat.LinearTwoCategoryStr k C`: a bicategory on `C` with `k`-linear categories of
  1-morphisms and `k`-linear whiskering, as one value, so that a 2-category of foams or diagrams
  is a type of objects bundled with it.
-/

universe w w₁ v₁ u₁

open CategoryTheory

namespace FoamCat

/-- The structure of a `k`-linear 2-category on a type `C` of objects: a bicategory on `C`, the
additive groups and `k`-modules of 2-morphisms that make each category of 1-morphisms
`k`-linear, and the `k`-linearity of whiskering, which makes horizontal composition bilinear.

See more: rouquier-2-kac-moody p.10
See more: standard textbooks
Convention: 2-categories are bicategories, as for `CategoryTheory.BicategoryLinear`; over any commutative ring. -/
structure LinearTwoCategoryStr (k : Type w) [CommRing k] (C : Type u₁) where
  /-- The bicategory on the objects. -/
  bicategory : Bicategory.{w₁, v₁} C
  /-- The additive groups of 2-morphisms. -/
  preadditive : ∀ a b : C, Preadditive (a ⟶ b)
  /-- The scalars on the 2-morphisms, for which vertical composition is bilinear. -/
  linear : ∀ a b : C, Linear k (a ⟶ b)
  /-- Whiskering is linear. -/
  bicategoryLinear : BicategoryLinear k C

end FoamCat
