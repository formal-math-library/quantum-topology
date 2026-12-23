/-
The actions on the standard components of the model of an input.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Position
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Action.Standard
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardAction
import Canon.Lemmas.BordismPresentation.Presentation.SecondHexagon

/-!
# The setting of the values of diffeomorphisms

For a model `φ` which identifies only what the model of an input of the circle
identifies and has every cell between closed values as a value, the mapping classes of the
standard components act through the twists of the rows of tori, one planar model of the pants
serving every genus.

## Main results

* `BordismPresentation.StandardAction.exists_isComponentAction`: the actions.
-/

universe w v u₁

open CategoryTheory Bicategory BordismB
open Lyubashenko.MappingClass

noncomputable section

namespace BordismPresentation.StandardAction

open Generation MappingClass
open BordismPresentation.Model

variable {N : SymMonBicat.{w, v, u₁}} {φ : anomalyFreeModularPresentation.{0}.Model N}
  {I : BuildInput}

/-- The loop twist of the data of a model. -/
abbrev modelLoopTwist (φ : anomalyFreeModularPresentation.{0}.Model N) :
    Aut (torus (dataOfModel φ)) :=
  Position.loopTwist (isAnomalyFree_dataOfModel φ).1

/-- **The actions on the standard components**, with the twists about the curves of the handles
going to the twists of the row. -/
theorem exists_isComponentAction (hI : I.IsCircleInput) (hA : I.data.IsAnomalyFree)
    (hle : ∀ {f g : BinarySentence RibbonGen₁.{0} .unit .unit}
      (p p' : Paragraph anomalyFreeModularPresentation.{0}.gen₂ f g),
      φ.paragraph p = φ.paragraph p' →
        (modelOfData.{1, 1, 1, 0} I.data hA).paragraph p =
          (modelOfData.{1, 1, 1, 0} I.data hA).paragraph p')
    (hsurj : ∀ k : BinarySentence RibbonGen₁.{0} .unit .unit, Function.Surjective
      fun p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ k k => φ.paragraph p) :
    ∃ (ι : I.mul.carrier → ℂ) (_ : IsStandardPants I.mul ι)
      (ρ : ∀ h, componentMod (modelOfData.{1, 1, 1, 0} I.data hA) h →*
        Aut (φ.sentence (closedComponentSentence h))),
      IsComponentAction (modelOfData.{1, 1, 1, 0} I.data hA) φ ρ ∧
      ∀ g, 1 ≤ g → ∃ V : ℕ → Set (valueBordism (modelOfData.{1, 1, 1, 0} I.data hA).obj
          (modelOfData.{1, 1, 1, 0} I.data hA).hom (closedComponentSentence g)).carrier,
        IsJunctionCurves ι g V ∧
          IsHandleCurves g (componentMeridian (I := I) (collarWidth / 2) g)
              (componentLongitude (I := I) ι g) V ∧
          (∀ i ∈ Surface.humphriesIndices g, ∃ q,
            Surface.IsDehnTwist (valueBordism (modelOfData.{1, 1, 1, 0} I.data hA).obj
                (modelOfData.{1, 1, 1, 0} I.data hA).hom
                (closedComponentSentence g)).orientation ∅
              (humphriesChain (componentMeridian (I := I) (collarWidth / 2) g)
                (componentLongitude (I := I) ι g) V i)
              (if Action.twistSign then QuotientGroup.mk (toMember q)
                else (QuotientGroup.mk (toMember q))⁻¹)) ∧
          ∀ i ∈ Surface.humphriesIndices g, ∀ q,
            Surface.IsDehnTwist (valueBordism (modelOfData.{1, 1, 1, 0} I.data hA).obj
                (modelOfData.{1, 1, 1, 0} I.data hA).hom
                (closedComponentSentence g)).orientation ∅
              (humphriesChain (componentMeridian (I := I) (collarWidth / 2) g)
                (componentLongitude (I := I) ι g) V i)
              (if Action.twistSign then QuotientGroup.mk (toMember q)
                else (QuotientGroup.mk (toMember q))⁻¹) →
            HEq (ρ g (QuotientGroup.mk (toMember q))).hom
              ((torusRow (dataOfModel φ) (isAnomalyFree_dataOfModel φ).1.1 (modelLoopTwist φ)
                (middleTwist (isAnomalyFree_dataOfModel φ).1.1 (modelLoopTwist φ))
                  g).toHandleData.chainTwist i).hom := by
  obtain ⟨ι, hι, h⟩ := exists_standardActions hI hle hsurj (b := modelLoopTwist φ) rfl
    (middle := middleTwist (isAnomalyFree_dataOfModel φ).1.1 (modelLoopTwist φ))
    fun g hg => torusRow_isClosedHandleTwists (h := (isAnomalyFree_dataOfModel φ).1.1)
      (isAnomalyFree_dataOfModel φ) (hexagonLaw'_dataOfModel φ) rfl hg
  choose V ρ hρ hV using h
  exact ⟨ι, hι, ρ, ⟨hle, hsurj, hρ, fun g => isOfType_closedComponentValue hI g⟩,
    fun g hg => ⟨V g, hV g hg⟩⟩

end BordismPresentation.StandardAction
