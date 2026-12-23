import Canon.Lemmas.FurtherTheory.RelativeLocalization.Vertices
import Canon.Lemmas.InfinityCat.LocalizationBridge

/-!
# Localizations with the same objects

Every simplicial set has a localization at a given class of edges that adds no objects and
identifies none: the relative localization over the point, which glues a coherent isomorphism to
each edge of the class and then adds inner horns.

## Main results

* `ComplementaryLemmas.isLocalization_unit`: the unit of the relative localization over the point is a
  localization.
* `ComplementaryLemmas.exists_isLocalization_bijective`: a localization that is bijective on objects.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite

namespace ComplementaryLemmas

open InfinityCat

/-- The point is a quasicategory. -/
theorem quasicategory_point : Quasicategory (⊤_ SSet.{u}) := by
  rw [quasicategory_iff_innerFibration, innerFibration_iff,
    Subsingleton.elim (terminal.from (⊤_ SSet.{u})) (𝟙 _)]
  exact innerFibrations.id_mem _

variable {X : SSet.{u}} (W : Set (X _⦋1⦌))

/-- Over the point the unit of the relative localization is a localization at the whole class. -/
theorem isLocalization_unit :
    IsLocalization (relativeLocalization.unit (terminal.from X) W) W := by
  have := quasicategory_point.{u}
  have : InnerFibration (relativeLocalization.toBase (terminal.from X) W) :=
    ⟨(relativeLocalizationData (terminal.from X) W).hp⟩
  have := quasicategory_of_innerFibration (relativeLocalization.toBase (terminal.from X) W)
  refine isLocalization_of_isLocalizationAt_mem ?_
  have h : (· ∈ W) = verticalClass (terminal.from X) W := funext fun e =>
    propext ⟨fun he => ⟨he, SSet.yonedaEquiv.symm.injective (terminal.hom_ext _ _)⟩, And.left⟩
  rw [h]
  exact isLocalizationAt_relativeLocalization_unit (terminal.from X) W

/-- **Every class of edges has a localization that is bijective on objects.** -/
theorem exists_isLocalization_bijective :
    ∃ (L : SSet.{u}) (i : X ⟶ L), IsLocalization i W ∧
      Function.Bijective (i.app (op ⦋0⦌)) :=
  ⟨_, _, isLocalization_unit W,
    FurtherTheory.RelativeLocalization.bijective_unit_app_zero (terminal.from X) W⟩

end ComplementaryLemmas
