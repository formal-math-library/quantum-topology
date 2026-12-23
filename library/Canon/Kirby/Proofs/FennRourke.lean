import Canon.Bridge.Proofs.Kirby.Equivalence
import Canon.Bridge.Proofs.Kirby.FennRourke
import Canon.Kirby.Statements

/-!
# The theorem of Fenn and Rourke: proof
-/

open scoped Manifold ContDiff
open Metric

namespace Kirby

/-- The theorem of Fenn and Rourke.

Route: surgery on a framed link exists by gluing solid tori along tubes
(`Kirby.exists_isSurgery_halfSpace`). Fenn–Rourke moves keep the manifold up to an oriented
homeomorphism (`Canon.SpatialFramedLink.IsFennRourkeEquivalent.areOrientedHomeomorphic`).
Conversely Kirby's theorem gives a chain of Kirby moves
(`Canon.SpatialFramedLink.IsSurgeryPresentation.areOrientedHomeomorphic_iff_isKirbyEquivalent`),
and each of these is a chain of Fenn–Rourke moves, a blow-up being one and a band slide an
exchange of arcs in a tube (`Canon.SpatialFramedLink.IsKirbyEquivalent.isFennRourkeEquivalent`).
Links of the sphere are translated to framed links of period one in space by
`Kirby.IsFennRourkeMove.isFennRourkeEquivalent_ofPeriodOne` and
`Kirby.eqvGen_of_spatial_isFennRourkeMove`. Departures: smooth manifolds, and Kirby's theorem is
proved by cut systems and words of twists instead of four-manifolds. -/
theorem exists_homeomorphPreserves_iff_fennRourkeEquivalent_proved :
    (∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
        (_ : SecondCountableTopology M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
        (_ : IsManifold (𝓡∂ 3) ∞ M) (_ : CompactSpace M) (_ : BoundarylessManifold (𝓡∂ 3) M)
        (_ : ConnectedSpace M) (o : Manifold.Orientation (𝓡∂ 3) M), IsSurgery L M o) ∧
    ∀ (m n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
      [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M)
      (M' : Type) [TopologicalSpace M'] [T2Space M'] [SecondCountableTopology M']
      [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M']
      [BoundarylessManifold (𝓡∂ 3) M'] [ConnectedSpace M'] (o' : Manifold.Orientation (𝓡∂ 3) M'),
      IsSurgery L M o → IsSurgery L' M' o' →
        ((∃ h : M ≃ₜ M', o.HomeomorphPreserves o' h) ↔ FennRourkeEquivalent L L') :=
  ⟨fun _ L => exists_isSurgery_halfSpace L,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hM hM' =>
      homeomorphPreserves_iff_fennRourkeEquivalent_of_bridge
        (fun a b h hF hG => h.isFennRourkeEquivalent_ofPeriodOne a b hF hG)
        (fun a b h => eqvGen_of_spatial_isFennRourkeMove a b h) hM hM'⟩

end Kirby
