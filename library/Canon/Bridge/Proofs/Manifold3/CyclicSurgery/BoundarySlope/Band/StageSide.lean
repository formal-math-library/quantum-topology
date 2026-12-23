/-
A stage as the side of a punctured closed surface.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.ComponentSide
import Canon.Lemmas.FundamentalGroup.BasePoint

/-!
# A stage as a level side

With the bands over some of the unfilled arcs taken out, a stage is the side of the surface of the
stage with these arcs filled, punctured at the centres of their discs.

## Main results

* `CyclicSurgery.TubedPosition.SolidParam.exists_stage_side`
-/

open Set Function Metric Topology
open Canon
open scoped Manifold ContDiff

noncomputable section

namespace CyclicSurgery.TubedPosition.SolidParam

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [SecondCountableTopology W] {P : TubedPosition W} (E : P.SolidParam) {A B : Set Circle}
  (hA : IsArcs P.num A) (hB : IsArcs P.num B) (hAB : Disjoint A B)
  (hW : Canon.manifoldInterior 3 W = univ) (hor : Canon.IsOrientableManifold 3 W)
  (hflat : ∀ x ∈ P.surface, x ∉ range P.chart →
    ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0))
  (hone : IsPathConnected P.pieceOne) (hsurf : IsPathConnected P.surface)

include hA hB hAB hW hor hflat hone hsurf in
/-- **The side of a stage.** -/
theorem exists_stage_side :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SigmaCompactSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N) (ν : N → W)
      (T : ClosedOrientedManifold 2) (Φ : T.carrier ≃ₜ E.stageSurface (A ∪ B))
      (Q : Set T.carrier) (L : LevelSide T Q N) (ι : C(L.side, E.stage A)),
      (∀ p, p ∈ Q ↔ (Φ p : W) ∈ E.centres B) ∧ (∀ y, (ι y : W) = ν y) ∧
      (∀ y, Bijective (FundamentalGroup.map ι y)) ∧
      (∀ p ∉ Q, (Φ p : W) ∉ E.hat '' (closedBall 0 2 ×ˢ caps P B) → ν (L.incl p) = Φ p) ∧
      ∀ p ∉ Q, ν (L.incl p) ∈ E.stageSurface A := by
  have hU := hA.union hB
  obtain ⟨cs, hmf, T, Φ, Q, L, ι, -, hQ, hι, hbij, hfix, hmem, -⟩ :=
    E.exists_component_side hA hB hAB hW hor hflat hone subset_rfl
      (E.isPathConnected_stageSurface hU hsurf) (E.isCompact_stageSurface hU hflat).isClosed
      (by simp)
  exact ⟨W, inferInstance, inferInstance, inferInstance, cs, hmf, id, T, Φ, Q, L, ι, hQ, hι,
    hbij, hfix, fun p hp => (hmem p hp).1⟩

end CyclicSurgery.TubedPosition.SolidParam

end
