/-
Every closed connected orientable 3-manifold is a three-fold model over a knot.
-/
import Canon.Bridge.Proofs.BranchedCover.ThreeFold.DiagramIsotopy
import Canon.Bridge.Proofs.BranchedCover.ThreeFold.ModelOfLift
import Canon.Bridge.Proofs.BranchedCover.ThreeFold.NormalForm
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Manifold.Orientation

/-!
# Three-fold models of all closed orientable 3-manifolds

The normal form of a surgery presentation, its isotopy to symmetric position and the replaced
covering together.

## Main results

* `BranchedCover.exists_threeFoldModel`.
-/

open Metric Set Function Canon
open scoped Manifold ContDiff

noncomputable section

namespace BranchedCover

/-- Every closed connected orientable smooth 3-manifold is a three-fold model over a knot. -/
theorem exists_threeFoldModel (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hM : Manifold.IsOrientableB (𝓡 3) M) :
    ∃ (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
      IsThreeFoldModel p K.carrier := by
  obtain ⟨o⟩ := hM
  set M₀ : ClosedOrientedManifold 3 := ⟨M, o.toOther⟩ with hM₀
  have : ConnectedSpace M₀.carrier := ‹ConnectedSpace M›
  obtain ⟨D, hD⟩ := exists_descendingDiagram M₀
  obtain ⟨ε, ⟨G, N, hG, ⟨g, -⟩, idx, hidx⟩, L, Lb, eb, hlb, hiso⟩ :=
    (hD.and D.eventually_exists_liftedLink).exists
  exact L.exists_threeFoldModel_of_presentation g hG eb hlb
    (Link.IsIsotopic.isIsotopicUnoriented (hiso G.toLink idx hidx))

end BranchedCover
