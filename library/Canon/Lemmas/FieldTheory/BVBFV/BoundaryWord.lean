/-
The words at the boundary vertices of the Feynman graphs of a state are not empty.
-/
import Canon.FieldTheory.BVBFV.FeynmanState
import Canon.FieldTheoryResults.BVBFV.GraphSum

/-!
# The words at boundary vertices

The boundary vertices of the Feynman graphs of a state carry the composite fields among its
variables, and the word of a composite field has a letter.
-/

open scoped Manifold ContDiff
open BVBFV

noncomputable section

namespace Supplements

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι ρ : Type} {aPart : Set N} {deg : ρ → ℕ}

/-- The word of a composite field is not empty. -/
theorem ne_nil_of_block?_eq_some {x : CompositeIndex ι ρ} {c : Bool × List ι}
    (h : CompositeIndex.block? x = some c) : c.2 ≠ [] := by
  rcases x with x | x
  · cases h
  · cases h
    exact x.2.1.2

/-- The word at a boundary vertex is not empty. -/
theorem boundaryWord_ne_nil (l : List (compositeSpace n N ι ρ aPart deg).Point)
    (b : Fin (FeynmanGraph.boundaryVertices l).length) : (FeynmanGraph.boundaryWord l b).2 ≠ [] := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1
    (List.mem_filter.1 ((FeynmanGraph.boundaryVertices l).get_mem b)).2
  rw [FeynmanGraph.boundaryWord, hc]
  exact ne_nil_of_block?_eq_some hc

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {G : GaugeData n M N}

/-- The word of the composite field at a boundary vertex is not empty. -/
theorem blockAt_ne_nil (l : List (G.variables ι).Point) (b : Fin (boundaryCount G l)) :
    (blockAt G l b).2 ≠ [] :=
  boundaryWord_ne_nil l b

end Supplements

end
