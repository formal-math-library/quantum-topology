/-
All ribbon moves of ribbon data with both hexagons are tracked.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.AddNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HexagonHead
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PairAbsorb
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PairMerge
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.TransposeNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.CapInterchange
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.EffectsNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.ScanStableInputs
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.PassageCap
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.PassageCup
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.PassagePantsSteps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.TrackedMoves
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# Tracked moves of ribbon data

For ribbon data with the second hexagon both hexagons hold at the head, and transpositions of
colours are natural.  So the laws of the braiding at a unit, the naturality of joins and of new
colours, the naturality of effects at the head, the stability of steps under scanning and all
interchanges and passages follow.  Hence all ribbon moves are tracked.

## Main results

* `Push.isHeadNatural_of_isRibbon`: effects are natural at the head.
* `Push.hasRibbonMoves_tracked_of_isRibbon`: all ribbon moves are tracked.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) (hD : D.IsRibbon)
  (h' : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)
include hD h'

/-- Effects are natural at the head. -/
theorem isHeadNatural_of_isRibbon : IsHeadNatural D := by
  have hx' := headHexagon_reverseBraid D (rigidityLaw_of_isRibbon hD) h' 0
  have ht : ∀ k, (Forest.ColourMap.transpose (m := D.mul) k).IsNatural D.assoc D.leftUnit :=
    fun k => Forest.ColourMap.isNatural_transpose k
  have hj := isNatural_join_of_transpose D hD hx' ht
  exact isHeadNatural_of_pair (isPassSlide_of_transpose D hD hx' ht)
    (fun x y c => Forest.isCompatible_pairMerge ht hj _ x y c)
    fun x y c => Forest.isCompatible_pairAbsorb ht hj _ x y c

/-- All ribbon moves are tracked. -/
theorem hasRibbonMoves_tracked_of_isRibbon :
    HasRibbonMoves (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D))
      (rigidityLaw_of_isRibbon hD) := by
  have hx := fun q =>
    headHexagon_slots D (rigidityLaw_of_isRibbon hD) D.braid (hexagonLaw_of_isRibbon hD) q
  have hx' := headHexagon_reverseBraid D (rigidityLaw_of_isRibbon hD) h' 0
  have ht : ∀ k, (Forest.ColourMap.transpose (m := D.mul) k).IsNatural D.assoc D.leftUnit :=
    fun k => Forest.ColourMap.isNatural_transpose k
  have hb : Forest.BraidUnit D.assoc D.leftUnit D.braid :=
    Forest.braidUnit_of_headHexagon
      (fun q => headPentagon_slots D (rigidityLaw_of_isRibbon hD) (pentagonLaw_of_isRibbon hD) q)
      (fun q => headTriangle_slots D (rigidityLaw_of_isRibbon hD) (triangleLaw_of_isRibbon hD) q)
      ht hx
  have hj := isNatural_join_of_transpose D hD hx' ht
  have hY := isPassSlide_of_transpose D hD hx' ht
  have hN : IsHeadNatural D := isHeadNatural_of_isRibbon D hD h'
  have ha := fun q => Forest.ColourMap.isNatural_add D.unit D.assoc D.leftUnit q
  exact hasRibbonMoves_tracked hD (isScanStable_step_of_transpose D hD (hx 0) hx' ht ha) hN hY
    (hasInterchanges_cap hN (balanceLaw_of_isRibbon hD) ha)
    (hasPassage_pants_of_transpose hD (hx 0) ht) (hasPassage_cup D hb ht hj) (hasPassage_cap D)
    ht hb

end BordismPresentation.Push
