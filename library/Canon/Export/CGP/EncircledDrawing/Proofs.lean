import Canon.Bridge.Proofs.CGP.SlicedValue
import Canon.Bridge.Proofs.Export.CGP.EncircledTranslation
import Canon.Bridge.Proofs.Export.CGP.SpaceUnion
import Canon.Export.CGP.EncircledDrawing.Statements

/-!
# The drawing of a circle round a bundle: proof

Proof of the statement in `Statements`.
-/

open Set
open scoped Manifold ContDiff
open QuantumGroup UnrolledSl2

namespace Export

attribute [local instance 0] ContMDiffAdd.toIsManifold CompletePartialOrder.toPartialOrder
  CompletePartialOrder.toOrderBot TopCat.of.chartedSpace

/-- **Encircled drawing.**

Route: the union exists by `Export.SpaceUnion.exists_isUnionWithLink`; the bundle is pictured by a
closed graph with unit band there (`Export.SpaceBand.exists_graph_bundle`), the union by that graph
with the flat circle (`Export.EncircledLoop.exists_isPictureOf_circle`), which is isotopic to a
graph showing the encircling word in the cube by the other part of the library's cylinder moves
(`Export.Encircled.exists_shown`); that word deforms to the tangle of the circle
(`Export.Encircled.exists_isDeformableTo_encirclingTangle`) and quarter turns carry the picture
back (`Export.EncircledTranslation.exists_isEncirclingPicture`). The straight rows follow from
what the picture shows outside the cube. -/
theorem exists_encircled_drawing_proved {r : ℕ} [NeZero r] (o : Bool) (U : WeightModuleB r)
    (R : RibbonGraphB.InManifold (WeightModuleB r) (Manifold.Orientation.euclidean 3))
    (s : List (WeightModuleB r × Bool))
    (hR : IsStraightBundle R s {p | p.1 ^ 2 + p.2 ^ 2 ≤ 2 ^ 2} 1 (-2) 2)
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (hcurve : ∀ t, L.toFun 0 t =
      !₂[Real.cos t, (if o then (1 : ℝ) else -1) * Real.sin t, 0])
    (hframing : ∀ t, L.framing 0 t = L.toFun 0 t)
    (hdisj : ∀ t, L.toFun 0 t ∉ R.support) :
    (∃ RC, IsUnionWithLink R L (fun _ => U) RC) ∧
      ∀ RC, IsUnionWithLink R L (fun _ => U) RC →
        ∃ S, RibbonSkein.EmbeddedRibbonGraph.Isotopic RC S ∧ IsEncirclingPicture o U s R S ∧
          ∀ a b : ℝ, -(4 / 3) ≤ a → b ≤ 4 / 3 → b ≤ -1 ∨ 1 ≤ a →
            IsStraightBundle S s (Icc (-1) 1 ×ˢ Icc (-1) 1) (3 / 4) a b := by
  let _ : Canon.RibbonCategory (WeightModuleB r) :=
    TensorCat.toOtherRibbonCategory (WeightModuleB.twist r) (CGP.exists_isModifiedTrace r).choose_spec.1.1
  refine ⟨SpaceUnion.exists_isUnionWithLink R L (fun i t => ?_) _, fun RC hRC => ?_⟩
  · rw [Subsingleton.elim i 0]
    exact hdisj t
  · obtain ⟨S, hiso, hS⟩ :=
      EncircledTranslation.exists_isEncirclingPicture o U hR hcurve hframing hRC
    exact ⟨S, hiso, hS, fun a b ha hb hab =>
      EncircledTranslation.isStraightBundle_of_isEncirclingPicture hR hS ha hb hab⟩

end Export
