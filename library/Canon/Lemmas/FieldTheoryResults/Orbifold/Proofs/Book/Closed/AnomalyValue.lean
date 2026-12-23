/-
Closed values of a theory from invariants in another model of the manifold.
-/
import Canon.DefectTQFT.Proofs.RT.SphereValue
import Canon.DefectTQFT.Proofs.RT.Surgery.Transport

/-!
# Closed values from invariants

A theory gives a connected closed bordism the anomaly factor of its weight times the invariant
of its graph, and the invariant may be read in any manifold onto which an orientation-preserving
diffeomorphism carries the graph.  The category may live in any universe.

## Main results

* `FieldTheoryResults.Orbifold.closedValue_eq_anomalyFactor_mul`: the closed value.
-/

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB DefectTQFT
open ReshetikhinTuraev (IsGraphInvariant anomalyFactor)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}

/-- **The closed value from an invariant elsewhere.**  When an orientation-preserving
diffeomorphism carries the figure of a connected closed bordism to that of a graph with invariant
`z` at weight `0`, a theory gives the bordism the anomaly factor of its weight times `z`. -/
theorem closedValue_eq_anomalyFactor_mul (Z : RTTheory k θ r)
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty)
    (hX : ConnectedSpace X.toBordismB.carrier) {B₀ B₁ : BordismB.ClosedOrientedManifold 2}
    {V : BordismB B₀ B₁}
    (Φ : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ V.carrier)
    (hΦ : X.toBordismB.orientation.Preserves V.orientation Φ)
    {T : InManifold C V.orientation} (hfig : T.figure = X.graph.figure.map Φ) {z : k}
    (hz : IsGraphInvariant k θ r T 0 z) :
    closedValue Z.map Z.unit X = anomalyFactor k θ r X.weight * z := by
  obtain ⟨T₀, hT₀, -, hval⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT X hX
  have e : T₀.mapDiffeomorph Φ hΦ = T := by
    refine InManifold.ext_figure (Eq.trans ?_ hfig.symm)
    show BordismFigure.map Φ T₀.figure = _
    rw [hT₀]
  have h := hval z ((RT.isGraphInvariant_mapDiffeomorph_iff T₀ Φ hΦ z).1 (e ▸ hz))
  show ((Z.unit.hom ≫ Z.map X) ≫ Z.unit.inv).hom (1 : k) = _
  rw [Category.assoc, h]
  simp

end FieldTheoryResults.Orbifold

end
