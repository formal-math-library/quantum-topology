/-
All moves from the cells at the head.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Proofs.FrameSlideLinear
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.LayerPassages
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.AssocCell
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.BraidCell
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.Frame
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.LeftUnitCell
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.Loops
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.Reduce

/-!
# All moves from the cells at the head

The structural moves come from the moves of exchanges, the interchanges and the passages of
pants, cups, caps and pairs.  A class with the structural moves has all ribbon moves once it
contains the cells at the head of the twist, the units and counits of cups and caps, the
associator, the left unit and the braiding, and matches the right unitor and the loop at a cup.

## Main definitions

* `Push.HasHeadMoves`: the cells at the head, the right unitor and the loop at a cup.

## Main results

* `Push.hasStructuralMoves_of_frame`: the structural moves from those of the frame.
* `Push.HasHeadMoves.hasRibbonMoves`: all ribbon moves.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (SymmetricMonoidalBicategoryData)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers Move IsLayerCongruence)

noncomputable section

namespace BordismPresentation.Push

open RibbonGen₁ RibbonGen₂ ParagraphCalculus

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}
  {Q : CellClass.{w, v, u₁, u} D} {h : D.RigidityLaw}

/-- The structural moves from those of exchanges and the interchanges and passages of pants,
cups, caps and pairs. -/
theorem hasStructuralMoves_of_frame (hc : IsCellCongruence D Q)
    (hslide : ∀ {L L' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L'),
      IsInvertible Q ((Move.slide letter letter f).eval (letterValue D) fun g => layerValue D g))
    (hinv : ∀ L : List PUnit.{u + 1},
      IsInvertible Q ((Move.involution (G := RibbonLayer) letter letter L).eval (letterValue D)
        fun g => layerValue D g))
    (hbraid : ∀ L : List PUnit.{u + 1},
      IsInvertible Q ((Move.braid (G := RibbonLayer) letter letter letter L).eval (letterValue D)
        fun g => layerValue D g))
    (hpants : HasInterchanges D (fun {_ _ _ _} m => IsInvertible Q m) (pantsReading D))
    (hcup : HasInterchanges D (fun {_ _ _ _} m => IsInvertible Q m) (cupReading D))
    (hcap : HasInterchanges D (fun {_ _ _ _} m => IsInvertible Q m) (capReading D))
    (hpair : HasInterchanges D (fun {_ _ _ _} m => IsInvertible Q m) (pairReading D))
    (kpants : HasPassage D (fun {_ _ _ _} m => IsInvertible Q m) (pantsReading D))
    (kcup : HasPassage D (fun {_ _ _ _} m => IsInvertible Q m) (cupReading D))
    (kcap : HasPassage D (fun {_ _ _ _} m => IsInvertible Q m) (capReading D))
    (kpair : HasPassage D (fun {_ _ _ _} m => IsInvertible Q m) (pairReading D)) :
    HasStructuralMoves Q h where
  congruence := hc
  slide := hslide
  involution := hinv
  braid := hbraid
  slides g := slides_generator D h hc.isLayerCongruence hpants hcup hcap hpair g
  braidGenerator g := isMatched_braidGenerator D h hc.isLayerCongruence hslide hinv hpants hpair
    kpants kcup kcap kpair g

variable (Q h) in
/-- The cells at the head, with the right unitor and the loop at a cup. -/
structure HasHeadMoves : Prop where
  /-- The twist. -/
  twist (L : List PUnit.{u + 1}) : IsInvertible Q (twistHead D L)
  /-- The cap followed by a cup, closed. -/
  mu (L : List PUnit.{u + 1}) : Q (muHead D L)
  /-- The cap followed by a cup, opened. -/
  muDagger (L : List PUnit.{u + 1}) : Q (muDaggerHead D L)
  /-- The birth. -/
  nu (L : List PUnit.{u + 1}) : Q (nuHead D L)
  /-- The death. -/
  nuDagger (L : List PUnit.{u + 1}) : Q (nuDaggerHead D L)
  /-- The associator. -/
  assoc (L : List PUnit.{u + 1}) : IsInvertible Q (assocHead D L)
  /-- The left unit. -/
  leftUnit (L : List PUnit.{u + 1}) : IsInvertible Q (leftUnitHead D L)
  /-- The braiding. -/
  braiding (L : List PUnit.{u + 1}) : IsInvertible Q (braidHead D L)
  /-- The right unitor. -/
  rho : IsMatchedParagraph Q h (.ofGen RibbonGen₂.rho.{u})
  /-- The inverse right unitor. -/
  rhoInv : IsMatchedParagraph Q h (.ofGen RibbonGen₂.rhoInv.{u})
  /-- The loop at a cup, closed. -/
  loop : IsMatchedParagraph Q h
    (Paragraph.whiskerRight (.ofGen RibbonGen₂.epsilon.{u}) RibbonGen₁.u)
  /-- The loop at a cup, opened. -/
  loopDagger : IsMatchedParagraph Q h
    (Paragraph.whiskerRight (.ofGen RibbonGen₂.epsilonDagger.{u}) RibbonGen₁.u)

/-- **All ribbon moves.**  The structural moves, the interchanges of pants and pairs and the cells
at the head give all ribbon moves, when the slide of a unit at the second input is carried
without defect. -/
theorem HasHeadMoves.hasRibbonMoves (hH : HasHeadMoves Q h) (hD : D.IsRibbon)
    (hQ : HasStructuralMoves Q h)
    (hpants : HasInterchanges D (fun {_ _ _ _} m => IsInvertible Q m) (pantsReading D))
    (hpair : HasInterchanges D (fun {_ _ _ _} m => IsInvertible Q m) (pairReading D))
    (hd : Planar.carryDefect (MappingClass.unitSecondSlide D)
      (Planar.leftAssoc D).symm (MappingClass.unitSecondMul D) = Iso.refl _) :
    HasRibbonMoves Q h := by
  have hα := isMatchedParagraph_alpha (h := h) fun L => (hH.assoc L).1
  have hαi := isMatchedParagraph_alphaInv (h := h) fun L => (hH.assoc L).2
  obtain ⟨hφ, hφ'⟩ := isMatchedParagraph_frobeniusatorLeft_of_slide hQ hpants hpair hα hαi
    (MappingClass.frobeniusatorLeftIso_eq_frameSlide D hD hd)
  refine HasBasicMoves.hasRibbonMoves ⟨hQ, fun {_ _ _ _} e he => ?_⟩ hD
    (hQ.isMatchedParagraph_epsilon hD hα hH.rho hH.rhoInv hφ' hH.loop)
    (hQ.isMatchedParagraph_epsilonDagger hD hαi hH.rho hH.rhoInv hφ hH.loopDagger) hφ hφ'
  cases e with
  | alpha => exact hα
  | alphaInv => exact hαi
  | lam => exact isMatchedParagraph_lam fun L => (hH.leftUnit L).1
  | lamInv => exact isMatchedParagraph_lamInv fun L => (hH.leftUnit L).2
  | rho => exact hH.rho
  | rhoInv => exact hH.rhoInv
  | beta => exact isMatchedParagraph_beta fun L => (hH.braiding L).1
  | betaInv => exact isMatchedParagraph_betaInv fun L => (hH.braiding L).2
  | theta => exact isMatchedParagraph_theta fun L => (hH.twist L).1
  | thetaInv => exact isMatchedParagraph_thetaInv fun L => (hH.twist L).2
  | nu => exact isMatchedParagraph_nu hH.nu
  | nuDagger => exact isMatchedParagraph_nuDagger hH.nuDagger
  | mu => exact isMatchedParagraph_mu hH.mu
  | muDagger => exact isMatchedParagraph_muDagger hH.muDagger
  | eta => exact he.elim
  | etaDagger => exact he.elim
  | epsilon => exact he.elim
  | epsilonDagger => exact he.elim

end BordismPresentation.Push
