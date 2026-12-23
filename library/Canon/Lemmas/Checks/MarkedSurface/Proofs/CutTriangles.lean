import Canon.Lemmas.MarkedSurface.TaggedArc.RealisationUnique
import Canon.MarkedSurface.TaggedArc.Proofs.PositiveLift

/-!
# The arcs of an ideal triangulation cut the surface into triangles

For Fomin, Shapiro and Thurston an ideal triangulation is a maximal collection of distinct pairwise
compatible arcs, and its arcs cut the surface into ideal triangles.

## Main results

* `Checks.nonempty_realisation_iff`: the arcs that cut out triangles are the ideal triangulations.
-/

open Set MarkedSurface
open scoped Manifold ContDiff

namespace Checks

universe u

/-- **Arcs cut the surface into ideal triangles** exactly when they are distinct, pairwise
compatible and not part of a larger such collection. -/
theorem nonempty_realisation_iff {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} (h : IsBordered o M) {ι : Type*}
    (T : ι → Arc (𝓡∂ 2) M) :
    Nonempty (Realisation o T) ↔ Function.Injective T ∧ IsIdealTriangulation (range T) := by
  refine ⟨fun ⟨R⟩ => R.isIdealTriangulation, fun ⟨hT, hA⟩ => ?_⟩
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, κ, L, hL⟩ := h.exists_isPositiveLift
  exact hL.exists_realisation hT hA

end Checks
