import Canon.Lemmas.TopologicalFour.Decomposition.Quotient
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Mapping spaces of finite CW complexes

A Hausdorff space with the structure of a finite CW complex is compact and second countable. So the
space of maps between two such spaces, with the compact-open topology, is second countable, and it
and its subspaces are compactly generated.

## Main statements

* `ComplementaryLemmas.compactSpace_of_finiteCW`, `ComplementaryLemmas.secondCountableTopology_of_finiteCW`
* `ComplementaryLemmas.uCompactlyGeneratedSpace_basedMaps`: the space of based maps is compactly generated.
-/

universe w u v

open Topology

namespace ComplementaryLemmas

section

variable (X : Type u) [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  [RelCWComplex.Finite (Set.univ : Set X)]

omit [T2Space X] [RelCWComplex.Finite (Set.univ : Set X)] in
/-- A finite CW complex is the image of the finite disjoint union of the closed balls of its
cells. -/
theorem exists_surjective_of_finiteCW :
    ∃ f : (Σ p : (Σ n, RelCWComplex.cell (Set.univ : Set X) n),
      Metric.closedBall (0 : Fin p.1 → ℝ) 1) → X, Continuous f ∧ Function.Surjective f := by
  refine ⟨fun q => RelCWComplex.map q.1.1 q.1.2 q.2.1, continuous_sigma fun p =>
    (RelCWComplex.continuousOn p.1 p.2).domRestrict, fun y => ?_⟩
  have hy : y ∈ ⋃ n, ⋃ j, RelCWComplex.closedCell (C := (Set.univ : Set X)) n j := by
    rw [CWComplex.union]
    exact Set.mem_univ y
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
  obtain ⟨j, x, hx, rfl⟩ := Set.mem_iUnion.1 hn
  exact ⟨⟨⟨n, j⟩, ⟨x, hx⟩⟩, rfl⟩

omit [T2Space X] in
/-- A finite CW complex is compact. -/
theorem compactSpace_of_finiteCW : CompactSpace X := by
  have : ∀ n : ℕ, CompactSpace (Metric.closedBall (0 : Fin n → ℝ) 1) := fun n =>
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : Finite (Σ n, RelCWComplex.cell (Set.univ : Set X) n) :=
    RelCWComplex.finite_cells_of_finite (C := Set.univ)
  obtain ⟨f, hf, hs⟩ := exists_surjective_of_finiteCW X
  exact ⟨by rw [← hs.range_eq]; exact isCompact_range hf⟩

/-- A finite CW complex is second countable. -/
theorem secondCountableTopology_of_finiteCW : SecondCountableTopology X := by
  have : ∀ n : ℕ, CompactSpace (Metric.closedBall (0 : Fin n → ℝ) 1) := fun n =>
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : Finite (Σ n, RelCWComplex.cell (Set.univ : Set X) n) :=
    RelCWComplex.finite_cells_of_finite (C := Set.univ)
  obtain ⟨f, hf, hs⟩ := exists_surjective_of_finiteCW X
  exact TopologicalFour.secondCountableTopology_of_surjective hf hs

end

variable {K : Type u} {L : Type v} [TopologicalSpace K] [T2Space K] [CWComplex (Set.univ : Set K)]
  [RelCWComplex.Finite (Set.univ : Set K)] [TopologicalSpace L] [T2Space L]
  [CWComplex (Set.univ : Set L)] [RelCWComplex.Finite (Set.univ : Set L)]

/-- The space of based maps between finite CW complexes, with the compact-open topology, is
compactly generated. -/
theorem uCompactlyGeneratedSpace_basedMaps (k : K) (l : L) :
    UCompactlyGeneratedSpace.{w} {f : C(K, L) // f k = l} := by
  have := compactSpace_of_finiteCW K
  have := secondCountableTopology_of_finiteCW K
  have := secondCountableTopology_of_finiteCW L
  infer_instance

end ComplementaryLemmas
