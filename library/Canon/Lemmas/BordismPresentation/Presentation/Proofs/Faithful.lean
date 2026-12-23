/-
Paragraphs identified by the model of an input of the circle are identified by every model.
-/
import Canon.Lemmas.BordismPresentation.Model.Proofs.Assembly
import Canon.Lemmas.BordismPresentation.Model.SecondHexagonInput
import Canon.Lemmas.BordismPresentation.Presentation.CommonModel
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Position
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Action.Standard
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Cancel
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Built
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardAction
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Motions
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardPiece.Pieces
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.SurgeryExtension
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged.Steps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.TrackedInputs
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.NormalForms
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.StandardSteps

/-!
# Faithfulness of the model of an input of the circle

Paragraphs with one value in the model of an input of the circle have one value in every model:
by bending it is enough to treat closed paragraphs in a model which
identifies only what that one identifies, where pushes bring them to composites of standard cells
and rules of surgery, extended to all bordism classes, evaluate these.

## Main results

* `BordismPresentation.paragraph_eq_of_isCircleInput`: faithfulness.
-/

universe w v u₁

open CategoryTheory Bicategory BordismB
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation

open Generation
open BordismPresentation.Model

variable {I : BuildInput}

/-- **Faithfulness.** -/
theorem paragraph_eq_of_isCircleInput (hI : I.IsCircleInput) {N : SymMonBicat.{w, v, u₁}}
    (φ : anomalyFreeModularPresentation.{0}.Model N)
    {a b : FreeMonoidalCategory anomalyFreeModularPresentation.{0}.gen₀}
    {f g : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ a b}
    (p q : Paragraph anomalyFreeModularPresentation.{0}.gen₂ f g)
    (hpq : (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph p =
      (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph q) :
    φ.paragraph p = φ.paragraph q := by
  refine paragraph_eq_of_exhausting _ φ
    (fun M κ hs hp hle {k l} p q hpq => ?_) p q hpq
  set φ₀ := modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data with hφ₀
  have hD := isAnomalyFree_dataOfModel κ
  have hκ := hexagonLaw'_dataOfModel κ
  have hsurj : ∀ s : BinarySentence RibbonGen₁.{0} .unit .unit, Function.Surjective
      fun r : Paragraph anomalyFreeModularPresentation.{0}.gen₂ s s => κ.paragraph r :=
    fun s => hp s s
  have hb := MappingClass.Position.loopTwist_hom hD.1
  obtain ⟨ι, hι, hρ⟩ := exists_standardActions (φ := κ) hI (fun r r' => hle r r') hsurj hb
    fun g hg => MappingClass.torusRow_isClosedHandleTwists hD hκ hb hg
  choose V ρ hlift hchain using hρ
  have H : StandardAction.IsComponentAction φ₀ κ ρ :=
    ⟨fun r r' => hle r r', hsurj, hlift, fun g => isOfType_closedComponentValue hI g⟩
  let piece := StandardPiece.pieceOf hI hI.isAnomalyFree_data hι
  let S := StandardPiece.standardPieces φ₀ κ (fun x hx => StandardAction.map H x hx)
    (StandardAction.map_id H) (fun hx hy => StandardAction.map_comp H hx hy) piece
    (fun L => by
      obtain ⟨hs, f, hf⟩ :=
        StandardPiece.exists_diffeomorph_standardSurface hI hI.isAnomalyFree_data L
      exact ⟨hs, f.symm, preserves_symm f hf⟩)
    (fun r => StandardPiece.exists_translate_pieceOf hI hI.isAnomalyFree_data hι r)
    (fun f hf g hg ht => StandardPiece.natural hI hb
      (fun g hg => MappingClass.torusRow_isClosedHandleTwists hD hκ hb hg) hι V H
      (fun g hg => (hchain g hg).2.1) (fun g hg => (hchain g hg).2.2.1)
      (fun g hg => (hchain g hg).2.2.2) (fun g hg => (hchain g hg).1) f hf g hg ht)
  have hrow : ∀ g, 1 ≤ g → ∀ i ∈ Surface.humphriesIndices g, ∃ x, HEq (ρ g x).hom
      ((MappingClass.torusRow (dataOfModel κ) hD.1.1 (MappingClass.Position.loopTwist hD.1)
        (MappingClass.middleTwist hD.1.1 (MappingClass.Position.loopTwist hD.1))
        g).toHandleData.chainTwist i).hom := fun g hg i hi => by
    obtain ⟨q, hq⟩ := (hchain g hg).2.2.1 i hi
    exact ⟨_, (hchain g hg).2.2.2 i hi q hq⟩
  have hT := fun g hg => MappingClass.torusRow_isClosedHandleTwists (h := hD.1.1) hD hκ hb
    (g := g) hg
  have hP := fun {hs hs' : List ℕ} (r : Paragraph anomalyFreeModularPresentation.{0}.gen₂
      (closedStandard hs) (closedStandard hs')) (hr : StandardPiece.IsMotion κ hs hs' r) =>
    StandardPiece.map_eq_of_isMotion H hb hT hrow r hr
  have hQ : Push.HasRibbonMoves (Push.Tracked (Push.Step.{0, 0, 0, 0} (dataOfModel κ)))
      (rigidityLaw_of_isRibbon hD.1.1) :=
    Push.hasRibbonMoves_tracked_of_isRibbon _ hD.1.1 hκ
  have hstep : ∀ {hs hs' : List ℕ} (z : (Push.bouquet.{0} hs).value (dataOfModel κ) ⟶
      (Push.bouquet.{0} hs').value (dataOfModel κ)), Push.Step (dataOfModel κ) _ _ z →
        Push.IsComposite (dataOfModel κ) (Push.IsStandardCell (dataOfModel κ) hD.1.1)
          ((Push.bouquetIso (dataOfModel κ) (rigidityLaw_of_isRibbon hD.1.1) hs).inv ≫ z ≫
            (Push.bouquetIso (dataOfModel κ) (rigidityLaw_of_isRibbon hD.1.1) hs').hom) :=
    fun z hz => Push.isComposite_of_step_of_isAnomalyFree hκ hD _ hz
  obtain ⟨hs, n, m, hnm, hpush⟩ := Push.exists_pushes hQ _ hstep
    (StandardPiece.IsStandardCell (StandardPiece.IsMotion κ))
    (StandardPiece.exists_isStandardComposite κ fun hs hs2 => hp _ _)
  obtain ⟨G, hG⟩ := Surgery.Rules.exists_isExtension (S.toRules
    (fun p q q' p' heq hi hj c₁ c₂ c₃ c₄ a₁ a₂ a₃ a₄ =>
      StandardPiece.exchange_builtPieces V hT (fun g hg => (hchain g hg).2.1)
        (fun g hg => (hchain g hg).2.2.1) (fun g hg => (hchain g hg).2.2.2) hb
        p q q' p' heq hi hj c₁ c₂ c₃ c₄ a₁ a₂ a₃ a₄)
    (fun p q hxy h h' => StandardPiece.el_comp_el_of_cancel hI hι V H
      (fun g hg => (hchain g hg).2.1) (fun g hg => (hchain g hg).2.2.1)
      (fun g hg => (hchain g hg).2.2.2) p q hxy h h'))
  exact paragraph_eq_of_rules _ (S.modelIso _ _ fun _ => Iso.refl _) (fun r r' => hle r r')
    (StandardPiece.IsStandardCell (StandardPiece.IsMotion κ)) hs n m hnm hpush @G hG
    (fun c hc => StandardPiece.givesCell_of_isStandardCell _ _ hP hc) p q hpq

end BordismPresentation
