import Canon.Bridge.Proofs.Kirby.Transport
import Canon.Kirby.Statements
import Canon.Other.Proofs.Manifold.Surgery.Presentation.Proofs.LickorishWallace

/-!
# The Lickorish–Wallace theorem: proof
-/

open scoped Manifold ContDiff
open Metric

namespace Kirby

/-- The theorem of Lickorish and Wallace.

Route: Lickorish's proof, as carried out in `Canon.lickorish_wallace_proved`, gives an
integral surgery whose result is orientation-preservingly homeomorphic to the manifold: cut
systems of a splitting surface differ by twists (`Canon.exists_isTwistGenerated_image_eq`, for
Dehn's and Lickorish's theorem on twists), regluing along a twist is surgery
(`Canon.IsGluedAlong.isSurgeryEquivalent_of_isTwistGenerated`), so that every manifold is surgery
on the sphere (`Canon.exists_isSurgeryEquivalent_orientedSphereThree`) and hence surgery on a
framed link (`Canon.IsSurgeryEquivalent.exists_isSurgeryPresentation`). A homeomorphism of closed
oriented 3-manifolds gives a diffeomorphism (`Canon.exists_diffeomorph_of_homeomorph`), and
integral surgery by open gluing is surgery on a framed link
(`Kirby.isSurgery_of_areOrientedHomeomorphic`). Departures: the splitting comes from a flow with
one source and one sink (`Canon.exists_heegaardFlow`) and not from a triangulation or a Heegaard
splitting, and comparisons are homeomorphisms smooth off finitely many points. -/
theorem exists_isSurgery_proved (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡∂ 3) M) :
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      IsSurgery L M o := by
  have : ConnectedSpace (Manifold.OverEuclidean 3 M) := inferInstance
  obtain ⟨F, N, ⟨F', -, hF'⟩, hMN⟩ := Canon.lickorish_wallace_proved
    ⟨Manifold.OverEuclidean 3 M, (Manifold.OverEuclidean.orientation 3 o).toOther⟩
  exact ⟨_, _, isSurgery_of_areOrientedHomeomorphic hF' (Equiv.refl _) M o hMN⟩

end Kirby
