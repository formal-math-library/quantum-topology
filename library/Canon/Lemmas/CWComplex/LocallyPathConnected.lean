/-
CW complexes are locally path connected.
-/
import Mathlib.Topology.CWComplex.Classical.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.Normed.Module.Convex

/-!
# CW complexes are locally path connected

A CW complex in the sense of Mathlib, on the whole of a Hausdorff space, is a quotient of the
disjoint union of the closed balls of its cells, by the characteristic maps.  Hence it is locally
path connected (`Topology.CWComplex.locallyPathConnectedSpace`), which is what the lifting
theorems for covering maps ask of the base.
-/

open Set Topology

namespace Topology.CWComplex

/-- A CW complex is locally path connected: it is a quotient of the disjoint union of the
closed balls of its cells. -/
theorem locallyPathConnectedSpace (X : Type*) [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] : LocallyPathConnectedSpace X := by
  let q : (Σ c : Σ n, cell (Set.univ : Set X) n, Metric.closedBall (0 : Fin c.1 → ℝ) 1) →
      X :=
    fun z => map z.1.1 z.1.2 z.2
  have hqc : Continuous q := continuous_sigma fun c => (continuousOn c.1 c.2).domRestrict
  have hqs : Function.Surjective q := by
    intro x
    have hx : x ∈ ⋃ (n : ℕ) (j : cell (Set.univ : Set X) n), closedCell n j := by
      rw [CWComplex.union]
      trivial
    simp only [mem_iUnion] at hx
    obtain ⟨n, j, v, hv, rfl⟩ := hx
    exact ⟨⟨⟨n, j⟩, ⟨v, hv⟩⟩, rfl⟩
  have hq : IsQuotientMap q := by
    refine isQuotientMap_iff_isClosed.2
      ⟨hqs, fun s => ⟨fun hs => hs.preimage hqc, fun hs => ?_⟩⟩
    refine (CWComplex.closed (Set.univ : Set X) s (subset_univ s)).2 fun n j => ?_
    have hcomp : CompactSpace (Metric.closedBall (0 : Fin n → ℝ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    have h1 : IsClosed ((fun v : Metric.closedBall (0 : Fin n → ℝ) 1 => map n j v) ⁻¹' s) :=
      isClosed_sigma_iff.1 hs ⟨n, j⟩
    have h2 : s ∩ closedCell n j =
        (fun v : Metric.closedBall (0 : Fin n → ℝ) 1 => map n j v) ''
          ((fun v : Metric.closedBall (0 : Fin n → ℝ) 1 => map n j v) ⁻¹' s) := by
      ext x
      constructor
      · rintro ⟨hx, v, hv, rfl⟩
        exact ⟨⟨v, hv⟩, hx, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨hv, v.1, v.2, rfl⟩
    rw [h2]
    exact (h1.isCompact.image (continuousOn n j).domRestrict).isClosed
  have : ∀ c : Σ n, cell (Set.univ : Set X) n,
      LocallyPathConnectedSpace (Metric.closedBall (0 : Fin c.1 → ℝ) 1) :=
    fun c => (convex_closedBall 0 1).locallyPathConnectedSpace
  exact hq.locallyPathConnectedSpace

end Topology.CWComplex
