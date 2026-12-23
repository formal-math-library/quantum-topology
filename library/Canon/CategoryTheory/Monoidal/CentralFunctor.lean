import Mathlib.CategoryTheory.Monoidal.Center

/-!
# Central functors

A central functor from a braided monoidal category `B` to a monoidal category `C` is a braided
monoidal functor from `B` to the Drinfeld centre of `C`, Mathlib's `CategoryTheory.Center C`
with its braiding.  Forgetting the half-braidings gives a monoidal functor from `B` to `C`
whose values commute with all objects of `C`, by the half-braidings.

## Main definition

* `CategoryTheory.BraidedCategory.CentralFunctor B C`: the central functors from `B` to `C`.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.BraidedCategory

/-- A *central functor* from a braided monoidal category `B` to a monoidal category `C`: a
braided monoidal functor `toCenter` from `B` to the Drinfeld centre of `C`.

The Drinfeld centre is Mathlib's `Center C`: its objects are the objects `Z` of `C` with a
half-braiding, isomorphisms `Z ⊗ Y ≅ Y ⊗ Z` natural in `Y` and compatible with the tensor
product of `C`, and it is braided by these half-braidings.  Following `toCenter` by the functor
`Center.forget C` that forgets the half-braidings gives a monoidal functor from `B` to `C`, and
the half-braiding of the image of an object `X` of `B` gives isomorphisms from `F X ⊗ Y` to
`Y ⊗ F X`, natural in `X` and in `Y`: the central structure of this functor.

Tensor categories and tensor functors are read here as monoidal categories and monoidal
functors, with invertible structure morphisms; when `B` and `C` are linear, linearity of the
functor is the separate condition `Functor.Linear`.

Convention: a half-braiding moves its central object from the left to the right, `Z ⊗ Y ≅ Y ⊗ Z`, and the braiding of `Z` and `Z'` in the centre is the half-braiding of `Z` at the object underlying `Z'`, as in Mathlib; so the braiding of `X` and `X'` in `B` goes to the central structure of `X` at the image of `X'`.

See more: dgno-braided-fusion-i p.38
See more: brochier-jordan-snyder-dualizability p.35 -/
structure CentralFunctor (B : Type u₁) [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
    (C : Type u₂) [Category.{v₂} C] [MonoidalCategory C] where
  /-- The functor to the Drinfeld centre of `C`. -/
  toCenter : B ⥤ Center C
  /-- The functor to the centre is braided monoidal. -/
  [braided : toCenter.Braided]

end CategoryTheory.BraidedCategory
