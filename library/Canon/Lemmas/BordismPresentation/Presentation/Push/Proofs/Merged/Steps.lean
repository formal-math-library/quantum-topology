/-
Steps between bouquets of anomaly-free data are composites of standard cells.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Merged.Laws
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.TrackedInputs
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.ComponentLoops
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.LayerLaws
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.ScannedEnds
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Reorder
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Transpose

/-!
# Steps of anomaly-free data

For anomaly-free data with the second hexagon transpositions, joins and effects are natural, the
laws of layers and ends hold, the joining words of a component are the images of its tubes and its
planar loops are products of standard twists.  So every step between bouquets is a composite of
standard cells.

## Main results

* `Push.isComposite_of_step_of_isAnomalyFree`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Push

open MappingClass

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}
  (hH : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)
include hH

/-- **A step between bouquets of anomaly-free data with the second hexagon is a composite of
standard cells.** -/
theorem isComposite_of_step_of_isAnomalyFree (hA : D.IsAnomalyFree) (h : D.RigidityLaw)
    {hs hs' : List ℕ} {z : (bouquet.{u} hs).value D ⟶ (bouquet.{u} hs').value D}
    (hz : Step D (bouquet.{u} hs) (bouquet hs') z) :
    IsComposite D (IsStandardCell D hA.1.1)
      ((bouquetIso D h hs).inv ≫ z ≫ (bouquetIso D h hs').hom) := by
  have hR := hA.1.1
  have h₀ := rigidityLaw_of_isRibbon hR
  have ht : ∀ k, (Forest.ColourMap.transpose (m := D.mul) k).IsNatural D.assoc D.leftUnit :=
    fun k => Forest.ColourMap.isNatural_transpose k
  have hP := fun q => headPentagon_slots D h₀ (pentagonLaw_of_isRibbon hR) q
  have hT := fun q => headTriangle_slots D h₀ (triangleLaw_of_isRibbon hR) q
  have hx := fun q => headHexagon_slots D h₀ D.braid (hexagonLaw_of_isRibbon hR) q
  have hx' := headHexagon_reverseBraid D h₀ hH 0
  have hj := isNatural_join_of_transpose D hR hx' ht
  have hN := isHeadNatural_of_isRibbon D hR hH
  have hnat : ∀ {k : ℕ} (x : Fin k), (ColourMap.pair D x x).IsNatural D.assoc D.leftUnit :=
    fun x => hN.isNatural_pair x x
  have hl : HasLayerLaws.{w, v, u₁, u} D := hasLayerLaws hR hH
  have he := hasEndsLaws.{w, v, u₁, u} D
  have hsame : HasLoopSwapCells.{w, v, u₁, u} D hR h :=
    hasLoopSwapCells h hA.1 hl he hnat hP ht hT
      (fun q x c => Forest.respects_absorb_pass (Forest.braidUnit_of_headHexagon hP hT ht hx)
        ht hj c x)
      (fun q x c => Forest.respects_of_isCompatible (isCompatible_pass_merge_of_ribbon hR ht x c))
      (segments_map_componentFront_le_componentTwists hH hA h)
      fun q g ps _ hij => componentFront_joinElement hH hR h ps g hij
  exact isComposite_of_step_of_laws hR hH hA.1.2 hl hN hsame
    (segments_map_componentFront_le_componentTwists hH hA h)
    (isMergedPush_transpose_bouquet h ht
      (isBraidNatural_join_of_transpose D hR (hx 0) hx' ht)
      (fun q => Forest.ColourMap.isNatural_add D.unit D.assoc D.leftUnit q) hnat
      (exchange_cancel hnat) hsame) hz

end BordismPresentation.Push
