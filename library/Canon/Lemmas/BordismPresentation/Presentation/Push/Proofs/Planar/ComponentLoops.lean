/-
The planar loops and joining tubes of the components of modular data.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HexagonHead
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.TransposeNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.TrackedInputs
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.JoinTube
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.ScannedEnds
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Span

/-!
# Loops of components of modular data

For ribbon data with both hexagons the word joining two neighbouring pairs of a component is the
twist of the tube between their tori.  If moreover the data is anomaly free, the planar loops of a
component are then products of its standard twists.

## Main results

* `Push.componentFront_joinElement`: the joining word on the surface.
* `Push.segments_map_componentFront_le_componentTwists`: the planar loops of a component.
-/

universe w v u₁ u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

open MappingClass Planar

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}
  (hH : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)
include hH

/-- **The word joining two pairs is the tube between their tori**, for ribbon data with both
hexagons. -/
theorem componentFront_joinElement (hR : D.IsRibbon) (h : D.RigidityLaw) {q : ℕ}
    (ps : List (Fin q × Fin q)) (g : ℕ) {j : ℕ} (hg : j + 1 < g) :
    componentFront.{w, v, u₁, u} h q g ps
        (joinElement (newestInterval D (newestEnds q g ([] : List PUnit.{u + 1}))) j) =
      afterHom (surface D g) _ (surfaceHom D g (joinAt D g (g - 1 - j) (joinTube D hR))) := by
  have ht : ∀ k, (Forest.ColourMap.transpose (m := D.mul) k).IsNatural D.assoc D.leftUnit :=
    fun k => Forest.ColourMap.isNatural_transpose k
  have hN := isHeadNatural_of_isRibbon D hR hH
  have hl := hasPlanarColourLaws hR hH (q + 1)
  have hc := isCompatible_pass_merge_of_ribbon (q := q + 1) hR ht 0 0
  exact componentFront_joinTube (hasEndsLaws D) hR hN ht hH hl
    (fun L => isMergeAssociative_merge hR ht 0 _) (fun L => isExchangeAbsorbed_merge 0 _)
    (hasFlipAbsorbed hl)
    (fun L => pull_flip_skip hR hH hl L (isMergeAssociative_merge hR ht 0 _)
      (isExchangeAbsorbed_merge 0 _) (Move.pull_merge_pass _ _ hc _))
    ps g hg

/-- **The twists of segments of the ends of a component are products of its standard twists**,
for anomaly free data with both hexagons. -/
theorem segments_map_componentFront_le_componentTwists (hD : D.IsAnomalyFree)
    (h : D.RigidityLaw) (q g : ℕ) (ps : List (Fin q × Fin q)) :
    (segments D (constNest (0 : Fin (q + 1)) (newestEnds q g ([] : List PUnit.{u + 1})))).map
        (componentFront h q g ps) ≤
      (componentTwists D hD.1.1 g).map
        (afterHom (surface D g) ((⟨q, PUnit.unit, ps⟩ : State.{u} []).value D)) := by
  have hR := hD.1.1
  have ht : ∀ k, (Forest.ColourMap.transpose (m := D.mul) k).IsNatural D.assoc D.leftUnit :=
    fun k => Forest.ColourMap.isNatural_transpose k
  have hj := isNatural_join_of_transpose D hR
    (headHexagon_reverseBraid D (rigidityLaw_of_isRibbon hR) hH 0) ht
  exact segments_map_componentFront_le_of_anomalyFree hD hH ht hj (hasLayerLaws hR hH) h
    (Position.loopTwist_hom hD.1) q (hasEndsLaws D) g ps
    fun _ => componentFront_joinElement hH hR h ps g

end BordismPresentation.Push
