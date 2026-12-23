import Canon.Lemmas.ComplementaryLemmas.DiagramSheaf.Stalk
import Canon.Lemmas.LanglandsSatake.DerivedCategory.ExactBifunctor

/-!
# Complexes of sheaves on a diagram of spaces

A space `Y` with a map to one of the spaces of a diagram has an exact inverse image functor from the
sheaves on the diagram to the sheaves on `Y`.

## Main results

* `ComplementaryLemmas.DiagramSheaf.derivedStalkIso`: the stalks of the cohomology of inverse images.
-/

universe w w' u

open CategoryTheory Limits Opposite TopologicalSpace TopCat.Sheaf.Microlocal

noncomputable section

namespace ComplementaryLemmas.DiagramSheaf

variable {D : Type u} [SmallCategory D] {X : D ⥤ TopCat.{u}} {k : Type u} [Ring k]
  [HasDerivedCategory.{w} (DiagramSheaf X k)] {Y : TopCat.{u}}
  [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} k) Y)] {d : D} (g : Y ⟶ X.obj d)

/-- The stalks of the cohomology sheaves of an inverse image. -/
def derivedStalkIso (K : DerivedCategory (DiagramSheaf X k)) (n : ℤ) (y : Y) :
    (moduleStalk k y).obj ((DerivedCategory.homologyFunctor _ n).obj
      ((restrict X k d ⋙ TopCat.Sheaf.pullback (ModuleCat.{u} k) g).mapDerivedCategory.obj K)) ≅
    (moduleStalk k (g y)).obj ((restrict X k d).obj
      ((DerivedCategory.homologyFunctor _ n).obj K)) :=
  (moduleStalk k y).mapIso (((restrict X k d ⋙
    TopCat.Sheaf.pullback (ModuleCat.{u} k) g).mapDerivedHomologyIso n).app K) ≪≫
    (pullbackStalkIso g y).app _

/-- The inverse image of a zero object is zero. -/
theorem isZero_inverseImage {K : DerivedCategory (DiagramSheaf X k)} (hK : IsZero K) :
    IsZero ((restrict X k d ⋙
      TopCat.Sheaf.pullback (ModuleCat.{u} k) g).mapDerivedCategory.obj K) :=
  Functor.map_isZero _ hK

end ComplementaryLemmas.DiagramSheaf
