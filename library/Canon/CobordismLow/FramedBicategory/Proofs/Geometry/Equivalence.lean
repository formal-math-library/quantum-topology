import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.PresentationReduction
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ModelStructure
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ObjectsReached
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Surjectivity

/-!
# Evaluation in the model is an equivalence once it is injective on closed cells

Evaluation in the model reaches every framed 0-manifold and every framed bordism out of the empty
one, and is surjective on the cells from the identity of the unit into products of circles of
states, to one of which every closed 1-morphism is isomorphic.

## Main results

* `CobordismLow.FramedModel.isEquivalence_evalHomomorphism_of_injective`.
-/

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
open Canon.SymmetricMonoidalPresentation.Free

noncomputable section

namespace CobordismLow.FramedModel

/-- Every framed 0-manifold is equivalent to a value. -/
theorem exists_areEquivalentObjects_eval (X : FramedPoints) :
    ∃ a, AreEquivalentObjects ((evalHomomorphism model).obj a) X := by
  obtain ⟨w, hw⟩ := FramedPoints.exists_word_areEquivalentObjects X
  refine ⟨SymmetricMonoidalPresentation.Free.mk w, ?_⟩
  change AreEquivalentObjects (model.evalObj w) X
  rw [evalObj_model]
  exact hw

/-- Evaluation reaches every 1-morphism out of the unit. -/
theorem exists_map_iso (a : FreeFramed.presentation.Free) (k : (evalHomomorphism model).obj unit ⟶
    (evalHomomorphism model).obj a) : ∃ g, Nonempty ((evalHomomorphism model).map g ≅ k) :=
  exists_evalHom_iso model.toInterpretation obj_model ⟨evArrow, HEq.rfl, ⟨Iso.refl _⟩⟩
    (fun n ↦ ⟨FreeFramed.universalData.state n, model.evalHom (FreeFramed.universalData.state n),
      HEq.rfl, nonempty_map_state_iso n⟩) k

/-- Evaluation in the model is an equivalence if it is injective on the cells from the identity
of the unit into products of circles of states. -/
theorem isEquivalence_evalHomomorphism_of_injective
    (hinj : ∀ l : List ℤ, Function.Injective ((evalPseudofunctor model).map₂ :
      (𝟙 (unit : FreeFramed.presentation.Free) ⟶ Generation.listHom
        (fun n ↦ FreeFramed.universalData.state n ≫ FreeFramed.universalData.ev) l) → _)) :
    (evalHomomorphism model).IsEquivalence := by
  refine FreeFramed.isEquivalence_of_unit_representatives _ exists_areEquivalentObjects_eval
    id (fun a ↦ ⟨a, 𝟙 a, 𝟙 a, ⟨(Bicategory.leftUnitor _).symm⟩, ⟨Bicategory.leftUnitor _⟩⟩)
    exists_map_iso
    (Generation.listHom fun n ↦ FreeFramed.universalData.state n ≫ FreeFramed.universalData.ev)
    (fun y ↦ ?_) fun l ↦ ⟨hinj l, surjective_map₂_listHom l⟩
  obtain ⟨l, ⟨i⟩⟩ := FreeFramed.exists_iso_circles y
  refine ⟨l, ⟨i ≪≫ eqToIso ?_⟩⟩
  clear i
  induction l with
  | nil => rfl
  | cons n l ih => exact congrArg (_ ≫ ·) (ih)

end CobordismLow.FramedModel
