/-
The points of the join of two cycles and of the arcs of a grid diagram in it.
-/
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Join
import Mathlib.Analysis.Convex.StdSimplex

/-!
# The points of a complex given by its faces

The points of a finite complex given by the vertex sets of its faces are the weights of total one
on the vertices that are carried by a face.  For the join of two cycles with the arcs of a grid
diagram in it, the points of the join off the arcs are those whose support is not an arc face.

## Main definitions

* `LowDimensionalTopology.faceSpace`: the points of a complex given by its faces.
-/

open Finset

namespace LowDimensionalTopology

variable {ι : Type*} [Fintype ι]

/-- The weights of total one carried by a face. -/
def faceSpace (J : Finset (Finset ι)) : Set (ι → ℝ) :=
  {x | x ∈ stdSimplex ℝ ι ∧ ∃ σ ∈ J, ∀ v, x v ≠ 0 → v ∈ σ}

/-- A point of a complex closed under faces is carried by the face of its non-zero weights. -/
theorem mem_faceSpace_iff {J : Finset (Finset ι)}
    (hJ : ∀ σ ∈ J, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ J) {x : ι → ℝ} {s : Finset ι}
    (hs : ∀ v, v ∈ s ↔ x v ≠ 0) : x ∈ faceSpace J ↔ x ∈ stdSimplex ℝ ι ∧ s ∈ J := by
  constructor
  · rintro ⟨hx, σ, hσ, hsupp⟩
    refine ⟨hx, hJ σ hσ s (fun v hv => hsupp v ((hs v).1 hv)) ?_⟩
    by_contra h
    exact zero_ne_one (α := ℝ) <| (sum_eq_zero fun v _ => by_contra fun hv =>
      h ⟨v, (hs v).2 hv⟩).symm.trans hx.2
  · exact fun ⟨hx, h⟩ => ⟨hx, s, h, fun v hv => (hs v).2 hv⟩

namespace GridJoin

variable {n : ℕ} [NeZero n]

/-- A point of the join is carried by the join of a column gap and a row slab. -/
theorem mem_faceSpace_joinFaces {x : Vertex n → ℝ} :
    x ∈ faceSpace (joinFaces n) ↔ x ∈ stdSimplex ℝ (Vertex n) ∧
      (∃ s, ∀ c, x (.inl c) ≠ 0 → c = s ∨ c = s + 1) ∧
        ∃ k, ∀ r, x (.inr r) ≠ 0 → r = k ∨ r = k + 1 := by
  simp only [faceSpace, Set.mem_ofPred_eq, mem_joinFaces]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨σ, ⟨-, s, k, hσ⟩, h⟩
    refine ⟨⟨s, fun c hc => ?_⟩, k, fun r hr => ?_⟩
    · simpa [gapFace, slabFace] using hσ (h _ hc)
    · simpa [gapFace, slabFace] using hσ (h _ hr)
  · rintro ⟨⟨s, hs⟩, k, hk⟩
    refine ⟨gapFace s ∪ slabFace k, ⟨⟨.inl s, by simp [gapFace]⟩, s, k, subset_rfl⟩, ?_⟩
    rintro (c | r) h
    · simpa [gapFace, slabFace] using hs c h
    · simpa [gapFace, slabFace] using hk r h

omit [NeZero n] in
/-- A point of the arcs is carried by a column and the row of one of its decorations. -/
theorem mem_faceSpace_arcFaces {G : Grid.Diagram n} {x : Vertex n → ℝ} :
    x ∈ faceSpace (arcFaces G) ↔ x ∈ stdSimplex ℝ (Vertex n) ∧
      ∃ s r, (r = G.O s ∨ r = G.X s) ∧ ∀ v, x v ≠ 0 → v = .inl s ∨ v = .inr r := by
  simp only [faceSpace, Set.mem_ofPred_eq, mem_arcFaces]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨σ, ⟨-, s, r, hr, hσ⟩, h⟩
    exact ⟨s, r, hr, fun v hv => by simpa using hσ (h v hv)⟩
  · rintro ⟨s, r, hr, h⟩
    exact ⟨{.inl s, .inr r}, ⟨by simp, s, r, hr, subset_rfl⟩, fun v hv => by simpa using h v hv⟩

end GridJoin

end LowDimensionalTopology
