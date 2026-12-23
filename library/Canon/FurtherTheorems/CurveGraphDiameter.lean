/-
The curve graph of the tori and of the sphere with four punctures.
-/
import Canon.Surface.CurveGraph
import Mathlib.Data.Set.Card

/-!
# The curve graph of the sporadic surfaces

On a torus with at most one puncture and on a sphere with four punctures two essential simple closed
curves that are not isotopic always meet, so that the curve graph `Surface.curveGraph` has no edges.
For these surfaces Masur and Minsky join the curves that meet as little as possible.

* `FurtherTheorems.CurveGraphDiameter.sporadicCurveGraph S`: the graph.
-/

open Surface

namespace FurtherTheorems.CurveGraphDiameter

/-- The **curve graph of a sporadic surface** `S`: its vertices are the free isotopy classes of
essential simple closed curves of `S`, and two distinct classes are joined when they have
representatives with the smallest number of common points that is possible for curves of two
distinct classes.  This number is `1` on a torus with at most one puncture and `2` on a sphere with
four punctures.

See more: masur-minsky-geometry-complex-curves p.6
Convention: the definition makes sense for every surface; where curves of distinct classes can be disjoint, it gives the usual curve graph. -/
def sporadicCurveGraph (S : Type*) [TopologicalSpace S] : SimpleGraph (EssentialCurveClass S) where
  Adj a b := a ≠ b ∧ ∃ C ∈ a, ∃ D ∈ b, ∀ a' b' : EssentialCurveClass S, a' ≠ b' →
    ∀ C' ∈ a', ∀ D' ∈ b', (C ∩ D).encard ≤ (C' ∩ D').encard
  symm := ⟨fun _ _ ⟨hne, C, hC, D, hD, h⟩ => ⟨hne.symm, D, hD, C, hC, fun a' b' h' C' hC' D' hD' =>
    Set.inter_comm C D ▸ h a' b' h' C' hC' D' hD'⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end FurtherTheorems.CurveGraphDiameter
