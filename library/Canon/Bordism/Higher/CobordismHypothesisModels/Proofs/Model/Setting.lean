import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Diagrams.SaturatedLocalization
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.FirstVertex.Localization
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Localisation.DiagramIndex
import Canon.HigherCat.ModelObject
import Canon.Lemmas.InfinityCat.LocalizationEquivalence

/-!
# The models of (∞,n)-categories

A quasicategory equivalent to a localisation of the nerve of complete n-fold Segal spaces at the
levelwise weak equivalences is such a localisation itself, and its diagrams on a small category
are presented by the diagrams of complete n-fold Segal spaces.

## Main results

* `CobordismGeneral.Models.isLocalizationAt_loc_comp`.
* `CobordismGeneral.Models.quasicategory_of_isModel`,
  `CobordismGeneral.Models.isLocalizationAt_of_isModel`: a model in the sense of `IsModel`.
* `CobordismGeneral.Models.isLocalizationAt_diagramMap_inftyNCat`.
* `CobordismGeneral.Models.isLocalization_diagramFunctor_inftyNCat`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat CobordismGeneral.Localisation

namespace CobordismGeneral.Models

variable {n : ℕ}

/-- A model: the localisation followed by an equivalence is a localisation. -/
theorem isLocalizationAt_loc_comp
    (CSS : SSet.NerveLocalization (InftyNCat.{u} n) (levelwiseWeakEquivalences n))
    {C : SSet.{u + 1}} {e : CSS.obj ⟶ C} (he : InfinityCat.IsEquivalence e) :
    SSet.IsLocalizationAt
      (fun t => levelwiseWeakEquivalences n (t : ComposableArrows (InftyNCat.{u} n) 1).hom)
      (CSS.loc ≫ e) :=
  InfinityCat.isLocalizationAt_comp_of_isEquivalence CSS.isLocalization he

/-- A model of (∞,n)-categories is a quasicategory, being equivalent to one. -/
theorem quasicategory_of_isModel {C : SSet.{u + 1}} {L : nerve (InftyNCat.{u} n) ⟶ C}
    (hM : InftyNCat.IsModel L) : SSet.Quasicategory C :=
  let ⟨_, _, he, _⟩ := hM
  he.2.1

/-- A model of (∞,n)-categories is itself a localisation of complete n-fold Segal spaces at the
levelwise weak equivalences, so every choice of the localisation and equivalence gives the same
universal property. -/
theorem isLocalizationAt_of_isModel {C : SSet.{u + 1}} {L : nerve (InftyNCat.{u} n) ⟶ C}
    (hM : InftyNCat.IsModel L) :
    SSet.IsLocalizationAt
      (fun t => levelwiseWeakEquivalences n (t : ComposableArrows (InftyNCat.{u} n) 1).hom) L := by
  obtain ⟨CSS, e, he, rfl⟩ := hM
  exact isLocalizationAt_loc_comp CSS he

variable {C : SSet.{u + 1}} [SSet.Quasicategory C] {L : nerve (InftyNCat.{u} n) ⟶ C}
  (hL : SSet.IsLocalizationAt
    (fun t => levelwiseWeakEquivalences n (t : ComposableArrows (InftyNCat.{u} n) 1).hom) L)

include hL

/-- Diagrams of complete n-fold Segal spaces present the diagrams in a model. -/
theorem isLocalizationAt_diagramMap_inftyNCat (J : Type) [SmallCategory J] :
    SSet.IsLocalizationAt
      (fun t => (levelwiseWeakEquivalences n).functorCategory J
        (t : ComposableArrows (J ⥤ InftyNCat.{u} n) 1).hom)
      (diagramMap J L) := by
  rw [← diagramEquivalences_inftyNCat n] at hL ⊢
  exact isLocalizationAt_diagramMap_of_isKanSaturated J (isKanSaturated_inftyNCat n)
    (fun Y => FirstVertex.isLocalizationAt_firstVertex Y) hL

/-- The diagrams of complete n-fold Segal spaces, localised at the levelwise weak equivalences,
are the homotopy category of the diagrams in a model. -/
theorem isLocalization_diagramFunctor_inftyNCat (J : Type) [SmallCategory J] :
    (diagramFunctor J L).IsLocalization ((levelwiseWeakEquivalences n).functorCategory J) :=
  isLocalization_diagramFunctor (isLocalizationAt_diagramMap_inftyNCat hL J)

end CobordismGeneral.Models
