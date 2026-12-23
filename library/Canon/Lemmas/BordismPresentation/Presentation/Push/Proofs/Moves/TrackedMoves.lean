/-
All ribbon moves are tracked.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.FrameDefect
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.TriangleHead
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.Assembly
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.BirthSteps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.CellSteps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.ExchangeSteps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.HeadSteps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.LoopCells
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.MuSteps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.PairInterchange
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.PassagePair
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# All ribbon moves are tracked

For ribbon data the cells tracked by the steps are closed under all ribbon moves, given that the
steps are stable under scanning, that effects and transpositions are natural, and the interchange
of caps, their passages, those of pants and cups, and the law of the braiding at a unit.

## Main results

* `Push.hasStructuralMoves_tracked`: the structural moves.
* `Push.hasHeadMoves_tracked`, `Push.hasRibbonMoves_tracked`: the cells at the head, all moves.
-/

universe w v u₁ u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} (hD : D.IsRibbon)
  (hS : IsScanStable (Step.{w, v, u₁, u} D)) (hN : IsHeadNatural D) (hY : IsPassSlide D)
  (hcap : HasInterchanges D
    (fun {_ _ _ _} m => IsInvertible (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) m)
    (capReading D))
  (kpants : HasPassage D
    (fun {_ _ _ _} m => IsInvertible (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) m)
    (pantsReading D))
  (kcup : HasPassage D
    (fun {_ _ _ _} m => IsInvertible (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) m)
    (cupReading D))
  (kcap : HasPassage D
    (fun {_ _ _ _} m => IsInvertible (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) m)
    (capReading D))
include hD hS hN hY hcap kpants kcup kcap

/-- The structural moves are tracked. -/
theorem hasStructuralMoves_tracked :
    HasStructuralMoves (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D))
      (rigidityLaw_of_isRibbon hD) :=
  hasStructuralMoves_of_frame (isCellCongruence_tracked hS)
    (fun f => isInvertible_slide f fun _ a b => hN.pass _ a b)
    (isInvertible_involution (balanceLaw_of_isRibbon hD)) (isInvertible_braid hY)
    (hasInterchanges_pants hN) (hasInterchanges_cup hN) hcap (hasInterchanges_pair hN)
    kpants kcup kcap hasPassage_pair

variable
  (ht : ∀ q, (Forest.ColourMap.transpose (m := D.mul) q).IsNatural D.assoc D.leftUnit)
  (hb : Forest.BraidUnit D.assoc D.leftUnit D.braid)
include ht hb

/-- The cells at the head are tracked. -/
theorem hasHeadMoves_tracked :
    HasHeadMoves (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) (rigidityLaw_of_isRibbon hD) := by
  have hQ := hasStructuralMoves_tracked hD hS hN hY hcap kpants kcup kcap
  have hP := fun q =>
    headPentagon_slots D (rigidityLaw_of_isRibbon hD) (pentagonLaw_of_isRibbon hD) q
  have hT := fun q =>
    headTriangle_slots D (rigidityLaw_of_isRibbon hD) (triangleLaw_of_isRibbon hD) q
  have hu := unitsAgree_of_isRibbon D hD
  have hα := tracked_assocHead hS hQ hP ht
  have hρ := tracked_rightUnitHead hS hQ hP ht hT
  have mα := isMatchedParagraph_alpha (h := (rigidityLaw_of_isRibbon hD)) fun L => (hα L).1
  have mαi := isMatchedParagraph_alphaInv (h := (rigidityLaw_of_isRibbon hD)) fun L => (hα L).2
  have mρ := isMatchedParagraph_rho (h := (rigidityLaw_of_isRibbon hD)) fun L => (hρ L).1
  have mρi := isMatchedParagraph_rhoInv (h := (rigidityLaw_of_isRibbon hD)) fun L => (hρ L).2
  exact {
    twist := fun L => ⟨tracked_twistHead D hS hQ L, tracked_twistHeadInv D hS hQ L⟩
    mu := tracked_muHead D hb ht hD hS hQ
    muDagger := tracked_muDaggerHead D hb ht hD hS hQ
    nu := tracked_nuHead hS hQ hu
    nuDagger := tracked_nuDaggerHead hS hQ hu
    assoc := hα
    leftUnit := tracked_leftUnitHead hS hQ hP ht hT
    braiding := tracked_braidHead hS hQ
    rho := mρ
    rhoInv := mρi
    loop := isMatchedParagraph_loopClose _ hS hQ hD mρ mα
    loopDagger := isMatchedParagraph_loopOpen _ hS hQ hD mρi mαi }

/-- **All ribbon moves are tracked.** -/
theorem hasRibbonMoves_tracked :
    HasRibbonMoves (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) (rigidityLaw_of_isRibbon hD) :=
  (hasHeadMoves_tracked hD hS hN hY hcap kpants kcup kcap ht hb).hasRibbonMoves hD
    (hasStructuralMoves_tracked hD hS hN hY hcap kpants kcup kcap)
    (hasInterchanges_pants hN) (hasInterchanges_pair hN) (MappingClass.frameDefect_eq_refl D hD)

end BordismPresentation.Push
