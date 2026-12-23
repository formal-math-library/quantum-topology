import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.CircleStates
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Equivalence
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.Injective
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.OverCircleModel

/-!
# Evaluation in the framed model on cells from the unit to closed states

For the free pair, given the laws of full rotation and of handles, if the cells from circles to
the unit are values of forests, evaluation in the framed model is bijective on cells from the
identity of the unit to products of closed states, hence an equivalence of symmetric monoidal
bicategories.

## Main results

* `CobordismLow.FramedModel.bijective_map₂_listHom_of_forests`: bijectivity.
* `CobordismLow.FramedModel.isEquivalence_evalHomomorphism_of_forests`: the equivalence.
-/

open CategoryTheory MonoidalCategory
open Canon Canon.SymmetricMonoidalBicategoryData Canon.SymmetricMonoidalPresentation.Free

noncomputable section

namespace CobordismLow.FramedModel

open FreeFramed (universalData)

/-- If the cells from circles to the unit are values of forests, evaluation in the model is
bijective on cells from the identity of the unit to products of closed states. -/
theorem bijective_map₂_listHom_of_forests
    (full : ∀ q : ℤ, universalData.circlePowers.rotate universalData.adjLeft (q - 1) q = 𝟙 _)
    (turn) (hforest : ∀ (qs : List ℤ) f, ∃ T : FramedFrobenius.Forest qs,
      T.value (universalData.frobeniusOfTurns full turn) = f) (l : List ℤ) :
    Function.Bijective ((evalPseudofunctor model).map₂ :
      (𝟙 (unit : FreeFramed.presentation.Free) ⟶ Generation.listHom
        (fun n ↦ universalData.state n ≫ universalData.ev) l) → _) := by
  obtain ⟨e, H⟩ := exists_overCircle full turn
  exact (universalData.frobeniusOfTurns full turn).bijective_map_listHom
    universalData.nonempty_state_comp_ev_iso_circle closedEval H surjective_map₂_listHom hforest l

/-- If the cells from circles to the unit are values of forests, evaluation in the model is an
equivalence. -/
theorem isEquivalence_evalHomomorphism_of_forests
    (full : ∀ q : ℤ, universalData.circlePowers.rotate universalData.adjLeft (q - 1) q = 𝟙 _)
    (turn) (hforest : ∀ (qs : List ℤ) f, ∃ T : FramedFrobenius.Forest qs,
      T.value (universalData.frobeniusOfTurns full turn) = f) :
    (evalHomomorphism model).IsEquivalence :=
  isEquivalence_evalHomomorphism_of_injective fun l ↦
    (bijective_map₂_listHom_of_forests full turn hforest l).1

end CobordismLow.FramedModel
