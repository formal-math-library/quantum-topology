/-
Allowable graph claspers component by component, `A_k`-surgeries and `A_k`-surgery equivalence
are the allowable graph claspers, the `Y_k`-surgeries and the `Y_k`-equivalence.
-/
import Canon.Clasper.ASurgery
import Canon.Lemmas.Clasper.ADegree
import Canon.Lemmas.Clasper.Pieces
import Canon.Lemmas.Clasper.YSurgery

/-!
# `A_k`-surgeries are `Y_k`-surgeries

The `A`-degree of a connected graph clasper without disk-leaves is the number of its nodes.  So
the claspers of the `A_k`-surgeries are the connected allowable graph claspers with `k` nodes,
an `A_k`-surgery is a `Y_k`-surgery, and `A_k`-surgery equivalence is `Y_k`-equivalence.

## Main results

* `Clasper.GraphClasper.isAllowableGraph_iff_isAllowable`
* `Clasper.GraphClasper.isASurgeryClasper_iff`
* `Clasper.isASurgery_iff_isYSurgery`
* `Clasper.aSurgeryEquivalent_iff_yEquivalent`
-/

open Set
open scoped Manifold ContDiff

namespace Clasper

namespace GraphClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- A graph clasper is allowable component by component exactly when it has no disk-leaf at all
and every component of its surface contains a node: a disk-leaf lies in the component of each of
its points. -/
theorem isAllowableGraph_iff_isAllowable (G : GraphClasper o γ) :
    G.IsAllowableGraph ↔ G.IsAllowable := by
  constructor
  · intro h
    refine ⟨?_, fun x hx => (h x hx).2⟩
    by_contra hd
    have hpos : 0 < G.numDiskLeaves := Nat.pos_of_ne_zero hd
    obtain ⟨p, hp⟩ := G.diskLeaf_nonempty ⟨0, hpos⟩
    exact (h p (G.diskLeaf_subset_carrier _ hp)).1 ⟨0, hpos⟩
      (G.diskLeaf_subset_connectedComponentIn _ hp)
  · intro h x hx
    exact ⟨fun d => absurd h.1 d.pos.ne', h.2 x hx⟩

/-- The claspers of the `A_k`-surgeries are the connected allowable graph claspers with `k`
nodes. -/
theorem isASurgeryClasper_iff {k : ℕ} (G : GraphClasper o γ) :
    G.IsASurgeryClasper k ↔ IsConnected G.carrier ∧ G.IsAllowable ∧ G.numNodes = k := by
  constructor
  · rintro ⟨hc, hA, hk⟩
    refine ⟨hc, hA, ?_⟩
    rw [G.aDegree_of_isConnected hc, hA.1, Nat.zero_add] at hk
    exact hk
  · rintro ⟨hc, hA, hk⟩
    refine ⟨hc, hA, ?_⟩
    rw [G.aDegree_of_isConnected hc, hA.1, Nat.zero_add]
    exact hk

end GraphClasper

variable {k : ℕ} {M N : BordismB.ClosedOrientedManifold 3}

/-- An `A_k`-surgery is a `Y_k`-surgery, and conversely. -/
theorem isASurgery_iff_isYSurgery : IsASurgery k M N ↔ IsYSurgery k M N := by
  constructor
  · rintro ⟨G, hG, hS⟩
    obtain ⟨hc, hA, hk⟩ := G.isASurgeryClasper_iff.1 hG
    exact ⟨G, hc, hA, hk, hS⟩
  · rintro ⟨G, hc, hA, hk, hS⟩
    exact ⟨G, G.isASurgeryClasper_iff.2 ⟨hc, hA, hk⟩, hS⟩

/-- `A_k`-surgery equivalence is `Y_k`-equivalence. -/
theorem aSurgeryEquivalent_iff_yEquivalent : ASurgeryEquivalent k M N ↔ YEquivalent k M N := by
  have e : (fun M N : BordismB.ClosedOrientedManifold 3 =>
      IsASurgery k M N ∨ M.orientation.Diffeomorphic N.orientation) =
      fun M N => IsYSurgery k M N ∨ M.orientation.Diffeomorphic N.orientation := by
    funext M N
    rw [isASurgery_iff_isYSurgery]
  unfold ASurgeryEquivalent YEquivalent
  rw [e]

end Clasper
