/-
The complex of the cliques of a finite graph.
-/
import Canon.Lemmas.Combinatorics.FinePattern.LiftedRegion
import Canon.Lemmas.Combinatorics.FinePattern.Drawing.Weights
import Canon.Lemmas.Triangulation.Realization

/-!
# The clique complex

The cliques of at most three vertices of a finite graph are a complex, whose points are the
weights on them, and whose edges and triangles are the cliques of two and three vertices.

## Main definitions and results

* `FinePattern.cliqueComplex`, `FinePattern.closedFace_eq_weights`,
  `FinePattern.stdRealization_cliqueComplex`.
-/

noncomputable section

open Set
open AbstractSimplicialComplex (closedFace)

namespace FinePattern

variable {V : Type} [Fintype V]

/-- A closed face of the standard simplex holds the weights on its vertices. -/
theorem closedFace_eq_weights (s : Finset V) : closedFace s = weights s := by
  ext x
  refine ⟨fun ⟨⟨h0, h1⟩, hs⟩ => ⟨h0, hs, ?_⟩, fun ⟨h0, hs, h1⟩ => ⟨⟨h0, ?_⟩, hs⟩⟩
  · rw [← h1]
    exact Finset.sum_subset s.subset_univ fun i _ hi => hs i hi
  · rw [← h1]
    exact (Finset.sum_subset s.subset_univ fun i _ hi => hs i hi).symm

/-- **The clique complex.** -/
def cliqueComplex (G : SimpleGraph V) : AbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ s ∈ cliques G}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, (Finset.card_le_card hts).trans hs.2.1,
      hs.2.2.subset (Finset.coe_subset.2 hts)⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by simp [cliques]⟩

omit [Fintype V] in
/-- Its faces have at most three vertices. -/
theorem card_le_three_cliqueComplex {G : SimpleGraph V} {s : Finset V}
    (hs : s ∈ (cliqueComplex G).faces) : s.card ≤ 3 :=
  hs.2.1

omit [Fintype V] in
/-- Its edges and triangles. -/
theorem mem_smallFaces_cliqueComplex {G : SimpleGraph V} {s : Finset V} :
    s ∈ smallFaces (cliqueComplex G) ↔ s ∈ cliques G ∧ 2 ≤ s.card := by
  refine ⟨fun h => ⟨h.1.2, by rcases h.2 with h | h <;> omega⟩, fun ⟨h, h2⟩ =>
    ⟨⟨Finset.card_pos.1 (by omega), h⟩, ?_⟩⟩
  have := h.1
  omega

/-- **Its points are the weights on the cliques.** -/
theorem stdRealization_cliqueComplex (G : SimpleGraph V) :
    (cliqueComplex G).stdRealization = body (cliques G) := by
  ext x
  simp only [AbstractSimplicialComplex.stdRealization, body, mem_iUnion, exists_prop,
    closedFace_eq_weights]
  refine ⟨fun ⟨s, hs, hx⟩ => ⟨s, .inl hs.2, hx⟩, fun ⟨s, hs, hx⟩ => ⟨s, ?_, hx⟩⟩
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => by simp [h, weights] at hx
  rcases hs with hs | hs
  · exact ⟨hne, hs⟩
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hs
    exact (cliqueComplex G).singleton_mem v

end FinePattern

end
