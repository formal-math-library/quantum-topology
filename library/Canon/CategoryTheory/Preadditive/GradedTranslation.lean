/-
Graded additive categories with translation: graded additive categories in which every object
has a translate by every integer.
-/
import Canon.CategoryTheory.Preadditive.Graded

/-!
# Graded additive categories with translation

A preadditive category whose hom groups are graded by the integers is graded additive when it has
a zero object and any two objects have a direct sum whose injections and projections are
homogeneous (`CategoryTheory.GradedPreadditive.HasHomogeneousBiproducts`). It admits translation
when every object `X` has, for every integer `m`, a translate `X{m}`: an object together with an
isomorphism `X ⟶ X{m}` that is homogeneous of degree `m`.

## Main definition

* `CategoryTheory.IsGradedAdditiveWithTranslation C`: the graded preadditive category `C` is a
  graded additive category with translation.
-/

universe v u

namespace CategoryTheory

open Limits GradedPreadditive

/-- A graded preadditive category `C` is a graded additive category with translation if it is
graded additive and every object has a translate by every integer.

Graded additive is `GradedPreadditive.HasHomogeneousBiproducts`: there is a zero object, and any
two objects have a direct sum whose injections and projections are homogeneous, of degrees that
need not be `0`.

Translation: for every object `X` and every integer `m` there are an object `Y`, a translate
`X{m}` of `X` by `m`, and an isomorphism from `X` to `Y` that is homogeneous of degree `m`. The
translate is not part of the structure; any two translates of `X` by `m` are isomorphic by an
isomorphism of degree `0`.

See more: lauda-categorification-quantum-sl2 p.25
See more: lauda-categorification-quantum-sl2 p.25 -/
class IsGradedAdditiveWithTranslation (C : Type u) [Category.{v} C] [Preadditive C]
    [GradedPreadditive C] : Prop where
  /-- The category is graded additive. -/
  hasHomogeneousBiproducts : HasHomogeneousBiproducts C
  /-- Every object has a translate by every integer. -/
  exists_translate (X : C) (m : ℤ) : ∃ (Y : C) (e : X ≅ Y), e.hom ∈ homDeg X Y m

end CategoryTheory
