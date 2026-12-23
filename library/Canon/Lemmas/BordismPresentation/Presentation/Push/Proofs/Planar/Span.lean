/-
The planar loops of the components of anomaly free data are standard twists.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Position
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.ComponentSpan
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.LayerLaws
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.SegmentLaws
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.TorusRowFrame
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.TorusScanFrame

/-!
# The planar loops of components

For anomaly free data with both hexagons the torus is read in front of letters by its frame, so
the relations at a pair and at two neighbours hold and the planar loops of each component are
products of its standard twists.

## Main results

* `Push.isHandle_front_of_anomalyFree`, `Push.isLinked_two_of_anomalyFree`: the relations.
* `Push.segments_map_componentFront_le_of_anomalyFree`: the planar loops of a component.
-/

universe w v u₁ u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

open MappingClass Planar

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} (hD : D.IsAnomalyFree)
  (hH : BalancedPseudomonoid.HexagonLaw' N.symmetric.hexagonators D.mul D.assoc D.braid)
  (ht : ∀ n, (Forest.ColourMap.transpose (m := D.mul) n).IsNatural D.assoc D.leftUnit)
  (hj : ∀ n, (Forest.ColourMap.join D.assoc D.braid n).IsNatural D.assoc D.leftUnit)
  (hl : HasLayerLaws.{w, v, u₁, u} D) (h : D.RigidityLaw) {b : Aut (torus D)}
  (hb : b.hom = D.dehnTwistA) (q : ℕ)
include hD hH ht hl h hb

/-- A torus is read in front of letters. -/
theorem exists_isTorusFrame (L : List PUnit.{u + 1}) : ∃ φ, IsTorusFrame D q b L φ := by
  have hR := hD.1.1
  have hc := isCompatible_pass_merge_of_ribbon (q := q + 1) hR ht 0 0
  exact ⟨_, isTorusFrame_torusFrame h hR hb (Forest.respects_of_isCompatible hc) L
    (isMergeAssociative_merge hR ht 0 _) hH (hl.colours (q + 1)) (isExchangeAbsorbed_merge 0 _)
    (Move.pull_merge_pass _ _ hc _)⟩

/-- The relations at a pair. -/
theorem isHandle_front_of_anomalyFree (L : List PUnit.{u + 1}) :
    IsHandle (frontInterval D q L) (loopBehind D q b L) 0 (2 + L.length) :=
  isHandle_front (hl.colours (q + 1)) hD hH hb (exists_isTorusFrame hD hH ht hl h hb q)
    (hl.units (q + 1)) hD.1.1 L

include hj in
/-- The relations of two neighbours. -/
theorem isLinked_two_of_anomalyFree (L : List PUnit.{u + 1}) :
    IsLinked (twoInterval D q L) (loopTwo D q b L) 0 (4 + L.length) := by
  have hR := hD.1.1
  have hc := isCompatible_pass_merge_of_ribbon (q := q + 1) hR ht 0 0
  exact isLinked_two (hl.colours (q + 1)) hD hH hb (exists_isTorusFrame hD hH ht hl h hb q)
    (Forest.respects_of_isCompatible hc) (isPassSlide_of_isNatural ht hj) hR
    (fun L => isMergeAssociative_merge hR ht 0 _) (fun L => isExchangeAbsorbed_merge 0 _)
    (fun L => Move.pull_merge_pass _ _ hc _) L

include hj in
/-- **The twists of segments of the ends of a component are products of its standard twists.** -/
theorem segments_map_componentFront_le_of_anomalyFree (he : HasEndsLaws.{w, v, u₁, u} D)
    (g : ℕ) (ps : List (Fin q × Fin q))
    (hjoin : ∀ j, j + 1 < g →
      componentFront.{w, v, u₁, u} h q g ps
          (joinElement (newestInterval D (newestEnds q g ([] : List PUnit.{u + 1}))) j) =
        afterHom (surface D g) _ (surfaceHom D g (joinAt D g (g - 1 - j) (joinTube D hD.1.1)))) :
    (segments D (constNest (0 : Fin (q + 1)) (newestEnds q g ([] : List PUnit.{u + 1})))).map
        (componentFront h q g ps) ≤
      (componentTwists D hD.1.1 g).map
        (afterHom (surface D g) ((⟨q, PUnit.unit, ps⟩ : State.{u} []).value D)) := by
  have hR := hD.1.1
  obtain ⟨z, hy, hz⟩ := exists_torusScan_loop h hR (q := q) hb
    (Forest.respects_of_isCompatible (isCompatible_pass_merge_of_ribbon hR ht 0 0))
    (isMergeAssociative_merge hR ht 0 _)
  exact segments_map_componentFront_le hR he (hl.colours (q + 1)) hb
    (isHandle_front_of_anomalyFree hD hH ht hl h hb q)
    (isLinked_two_of_anomalyFree hD hH ht hj hl h hb q) hy hz g ps hjoin

end BordismPresentation.Push
