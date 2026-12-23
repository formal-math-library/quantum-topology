/-
The orientation of the parametrised boundary of a bordered manifold at all points.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.BoundarySign

/-!
# Orientation preserving parametrisations

The parametrisation of the boundary of a bordered three-manifold preserves orientation at the
centre of the polygon exactly when it does so at all its interior points.

## Main results

* `BorderedFloer.isBorderedManifold_iff_exists_homeomorph`.
-/

open scoped Manifold ContDiff
open Set Metric Manifold.BoundaryStatement

namespace BorderedFloer

/-- **A bordered three-manifold is a compact connected oriented three-manifold with an orientation
preserving homeomorphism from `F(Z)` onto its boundary**: for the boundary oriented by the outward
normal first, the homeomorphism preserves orientation at every interior point of the polygon. -/
theorem isBorderedManifold_iff_exists_homeomorph {k : ℕ} {Z : PointedMatchedCircle k} {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
    [IsManifold (𝓡∂ 3) ∞ Y] {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y}
    [cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary Y)]
    [IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary Y)] (hcs : @ChartsRestrict 3 _ Y _ _ cs)
    {oB : Manifold.Orientation (𝓡 2) ((𝓡∂ 3).boundary Y)} (hoB : oB.IsBoundary Subtype.val o) :
    IsBorderedManifold Z o φ ↔ CompactSpace Y ∧ ConnectedSpace Y ∧
      ∃ ψ : Z.Surface ≃ₜ (𝓡∂ 3).boundary Y, (∀ x, (ψ x : Y) = φ x) ∧
        ∀ z ∈ ball (0 : ℂ) 1,
          _root_.Surface.PreservesOrientationAt oB (fun w => ψ (Z.planePoint w)) z := by
  constructor
  · rintro ⟨hY, hY', ⟨hφ, hr⟩, ho⟩
    refine ⟨hY, hY', hφ.toHomeomorph.trans (Homeomorph.setCongr hr), fun _ => rfl, fun z hz => ?_⟩
    set ψ := hφ.toHomeomorph.trans (Homeomorph.setCongr hr)
    exact BordismPresentation.preservesOrientationAt_of_isPreconnected finrank_euclideanSpace_fin
      isOpen_ball (ψ.continuous.comp_continuousOn
        (Z.continuousOn_planePoint.mono ball_subset_closedBall))
      (fun a ha b hb e => Z.eq_of_planePoint_eq (mem_ball_zero_iff.1 ha)
        (mem_ball_zero_iff.1 hb).le (ψ.injective e))
      (convex_ball 0 1).isPreconnected subset_rfl (mem_ball_self one_pos)
      ((preservesBoundaryOrientation_iff hcs hoB ψ).1 ho) hz
  · rintro ⟨hY, hY', ψ, hψ, ho⟩
    obtain rfl : (fun x => (ψ x : Y)) = φ := funext hψ
    refine ⟨hY, hY', ⟨Topology.IsEmbedding.subtypeVal.comp ψ.isEmbedding, ?_⟩,
      (preservesBoundaryOrientation_iff hcs hoB ψ).2 (ho 0 (mem_ball_self one_pos))⟩
    exact (ψ.surjective.range_comp Subtype.val).trans Subtype.range_coe

end BorderedFloer
