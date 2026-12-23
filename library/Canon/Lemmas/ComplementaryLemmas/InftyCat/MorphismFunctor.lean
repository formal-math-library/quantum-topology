import Canon.CategoryTheory.Omega.Basic.InftyCat
import Canon.Lemmas.ComplementaryLemmas.InftyCat.LocalizationMap
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# The ∞-categories of morphisms as a functor of localizations

A levelwise weak equivalence of towers induces levelwise weak equivalences of the ∞-categories of
morphisms. So taking the ∞-category of morphisms between two chosen objects extends to the
localizations at the levelwise weak equivalences.

## Main results

* `ComplementaryLemmas.Bipointed.weakEquivalences_mor_map`
* `ComplementaryLemmas.exists_localizations_mor`: the localizations and the extension.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace ComplementaryLemmas

/-- **Weak equivalences induce weak equivalences of the ∞-categories of morphisms.** -/
theorem Bipointed.weakEquivalences_mor_map {A B : Bipointed.{u}} {F : A ⟶ B}
    (hF : Bipointed.weakEquivalences F) :
    InftyCat.weakEquivalences (Bipointed.mor.map F) := fun n K =>
  isWeakEquivalence_homSpaceMapOfEq_app (F.functor.app (n + 1))
    (F.functor.objMap_app_pt F.obj_left (n + 1)) (F.functor.objMap_app_pt F.obj_right (n + 1))
    (A.cat.kanComplex_stage_obj _) (B.cat.kanComplex_stage_obj _) (hF (n + 1)) K

/-- **The localizations of towers and of towers with two chosen objects**, the first with the towers
as objects, and the functor between them that takes the ∞-category of morphisms. -/
theorem exists_localizations_mor :
    ∃ (L M : SSet.{u + 1}) (i : nerve InftyCat.{u} ⟶ L) (j : nerve Bipointed.{u} ⟶ M) (g : M ⟶ L),
      InfinityCat.IsLocalization i {e | InftyCat.weakEquivalences e.hom} ∧
        Function.Bijective (i.app (op ⦋0⦌)) ∧
          InfinityCat.IsLocalization j {e | Bipointed.weakEquivalences e.hom} ∧
            Function.Bijective (j.app (op ⦋0⦌)) ∧ j ≫ g = nerveMap Bipointed.mor ≫ i :=
  exists_isLocalization_map _ _ _ fun _ he => Bipointed.weakEquivalences_mor_map he

end ComplementaryLemmas
