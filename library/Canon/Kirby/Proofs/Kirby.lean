import Canon.Bridge.Proofs.Kirby.Equivalence
import Canon.Bridge.Proofs.Kirby.HandleSlide
import Canon.Bridge.Proofs.Kirby.MoveTranslation
import Canon.Kirby.Statements

/-!
# The theorem of Kirby: proof
-/

open scoped Manifold ContDiff
open Metric

namespace Kirby

/-- The theorem of Kirby.

Route: surgery on a framed link exists by gluing solid tori along tubes
(`Kirby.exists_isSurgery_halfSpace`). Results of surgery are compared with manifolds presented by
framed links of period one in space, of which two are homeomorphic with their orientations exactly
when their links are joined by Kirby moves
(`Canon.SpatialFramedLink.IsSurgeryPresentation.areOrientedHomeomorphic_iff_isKirbyEquivalent`):
moves keep the manifold, being moves of Fenn and Rourke
(`Canon.SpatialFramedLink.IsKirbyEquivalent.isFennRourkeEquivalent`); homeomorphic manifolds are
diffeomorphic (`Canon.exists_diffeomorph_of_homeomorph`), and then the links are Kirby equivalent
(`Canon.SpatialFramedLink.IsSurgeryPresentation.isKirbyEquivalent`, assembled by
`Canon.isKirbyEquivalent_of_diffeomorph` from layered links, the moves and stabilisations between
splittings `Canon.SplittingNode.eqvGen_isEdge`, and the comparison of two words
`Canon.LayeredSetting.isKirbyEquivalent_of_presents`). Moves are carried across by
`Kirby.IsMove.isKirbyEquivalent`, where a handle slide is read off the pole and its band sum is
straightened to a band slide, and by `Canon.SpatialFramedLink.IsKirbyMove.eqvGen_isMove`.
Departures: smooth manifolds; and Kirby's own proof, to which the sources refer, is not followed. It
closes the traces of the two links to a four-manifold, and uses the cobordism group of oriented
four-manifolds and Cerf's theory of families of functions; here the moves are found in dimension
three, by cut systems and words of twists. -/
theorem exists_homeomorphPreserves_iff_equivalent_proved :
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
        ((∃ h : M ≃ₜ M', o.HomeomorphPreserves o' h) ↔ Equivalent L L') :=
  ⟨fun _ L => exists_isSurgery_halfSpace L,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hM hM' =>
      homeomorphPreserves_iff_equivalent_of_bridge
        (fun _ _ h hF hG => h.isKirbyEquivalent hF hG)
        (fun a b h => h.eqvGen_isMove a b) hM hM'⟩

end Kirby
