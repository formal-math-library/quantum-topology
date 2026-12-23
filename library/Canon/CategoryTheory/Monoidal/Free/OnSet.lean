/-
Free symmetric monoidal categories on a set, through families of objects.
-/
import Canon.CategoryTheory.Monoidal.Free.StrongBraidedFunctor
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Free symmetric monoidal categories on a set

A functor out of a set, seen as a category with identity morphisms only, is a family of objects,
and a transformation of such functors is a family of morphisms.  In this form a free symmetric
monoidal category on a set `G₀` is a symmetric monoidal category `F` with a family `I : G₀ → F`
of objects such that strong symmetric monoidal functors out of `F` are the same thing as
families of objects indexed by `G₀`, and their monoidal transformations the same thing as
families of morphisms.

## Main definitions

* `CategoryTheory.StrongBraidedFunctor.restrictFamily I`: `Φ ↦ (g ↦ Φ (I g))`, from strong
  braided functors `F ⥤ C` to families `G₀ → C`.
* `CategoryTheory.IsFreeSymmetricMonoidalOnSet I`: `(F, I)` is a free symmetric monoidal
  category on the set `G₀`.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory

universe w₀ v₀ u₀ v' u'

/-- Precomposition with a family `I : G₀ → F` of objects: a strong braided functor `Φ : F ⥤ C`
goes to the family `g ↦ Φ (I g)` of objects of `C`, and a monoidal transformation `θ` to the
family of its components at the objects `I g`.  The target is the category of families
`G₀ → C`, whose morphisms are the families of morphisms of `C`. -/
def StrongBraidedFunctor.restrictFamily {G₀ : Type w₀} {F : Type u₀} [Category.{v₀} F]
    [MonoidalCategory F] [BraidedCategory F] {C : Type u'} [Category.{v'} C] [MonoidalCategory C]
    [BraidedCategory C] (I : G₀ → F) : StrongBraidedFunctor F C ⥤ (G₀ → C) where
  obj Φ g := Φ.obj.obj (I g)
  map θ g := θ.hom.hom.hom.app (I g)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A symmetric monoidal category `F` with a family `I : G₀ → F` of objects is a *free symmetric
monoidal category on the set* `G₀` when, for every symmetric monoidal category `C`, precomposition
with `I` is an equivalence of categories: from the strong symmetric monoidal functors `F ⥤ C`
(functors compatible with the symmetries whose comparison maps `𝟙 ⟶ Φ 𝟙` and
`Φ X ⊗ Φ Y ⟶ Φ (X ⊗ Y)` are invertible) with the monoidal natural transformations between them,
to the families `G₀ → C` of objects of `C` with the families of morphisms between them.

The families `G₀ → C` are the functors to `C` from `G₀` seen as a category whose only morphisms
are identities; `IsFreeSymmetricMonoidal` states the same condition through such functors.

See more: carqueville-runkel-introductory-lectures-tqft p.22
See more: carqueville-runkel-introductory-lectures-tqft p.23
See more: carqueville-runkel-introductory-lectures-tqft p.22
Convention: the functor `I` out of the set `G₀` is given as a function to the objects of `F`, a functor from a category with identities only being no more than that; the symmetric monoidal categories `C` of the condition are those of two fixed universe levels, which are parameters of the notion. -/
structure IsFreeSymmetricMonoidalOnSet {G₀ : Type w₀} {F : Type u₀} [Category.{v₀} F]
    [MonoidalCategory F] [SymmetricCategory F] (I : G₀ → F) : Prop where
  /-- Precomposition with `I` is an equivalence of categories, for every symmetric monoidal
  category `C`. -/
  isEquivalence_restrictFamily (C : Type u') [Category.{v'} C] [MonoidalCategory C]
      [SymmetricCategory C] : (StrongBraidedFunctor.restrictFamily (C := C) I).IsEquivalence

end CategoryTheory
