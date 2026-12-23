import Canon.Bridge.Proofs.Surgery.SphereFrames
import Canon.Lemmas.Kirby.SurgeryExamples
import Canon.Manifold.Orientation.ModelChange

/-!
# Results of surgery over space and over the half-space

The frames of the sphere side of a surgery gluing are in `Canon.Bridge.Proofs.Surgery.SphereFrames`.
The theorem below passes from `ℝ³` to the half-space model for results of surgery.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Kirby

variable {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [BoundarylessManifold (𝓡∂ 3) N] [IsManifold (𝓡∂ 3) ∞ N] {p : Manifold.Orientation (𝓡∂ 3) N}

/-- A result of surgery over `ℝ³` of a manifold without boundary is one over the half-space. -/
theorem IsSurgery.of_overEuclidean
    (h : IsSurgery L (Manifold.OverEuclidean 3 N) (Manifold.OverEuclidean.orientation 3 p)) :
    IsSurgery L N p :=
  h.of_diffeomorphic ⟨(Manifold.OverEuclidean.diffeomorph 3 N ∞).symm,
    Manifold.ModelChange.preserves_equiv_symm (Manifold.contMDiffOn_halfSpaceInterior 3 1)
      (Manifold.contMDiffOn_halfSpaceInterior_symm 3 1) p⟩

end Kirby
