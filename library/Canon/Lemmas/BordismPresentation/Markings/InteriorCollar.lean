/-
Collars of simple closed curves in the interior of a surface.
-/
import Canon.Lemmas.BordismPresentation.Markings.Diagram
import Canon.Lemmas.MarkedSurface.Moves.FlatArc
import Canon.Lemmas.MarkedSurface.Parallel.CollarCircle

/-!
# Collars in the interior

A simple closed curve in the interior of a surface is flat, because each of its points has a chart
into the plane.  So it has a collar.

## Main result

* `BordismPresentation.Markings.exists_interior_collar`
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- An embedded circle in the interior has a collar inside any open set around it. -/
theorem exists_interior_collar (X : ESurface I S) {γ : Circle → S}
    (hγ : Topology.IsEmbedding γ) {W : Set S} (hW : IsOpen W) (hγW : range γ ⊆ W)
    (hWb : Disjoint W (I.boundary S)) :
    ∃ κ : Circle × ℝ → S, ContinuousOn κ (univ ×ˢ Icc (-1) 1) ∧
      InjOn κ (univ ×ˢ Icc (-1) 1) ∧ IsOpen (κ '' (univ ×ˢ Ioo (-1) 1)) ∧
      κ '' (univ ×ˢ Icc (-1) 1) ⊆ W ∧ ∀ z, κ (z, 0) = γ z := by
  refine MarkedSurface.exists_collar_circle X.orientation X.finrank_eq_two hγ (fun z => ?_) hW hγW
  obtain ⟨c, hc, -⟩ := exists_planarChart X (disjoint_left.1 hWb (hγW (mem_range_self z)))
  exact MarkedSurface.planarAt_range_circle_of_mem_source c hγ.continuous hγ.injective hc

end BordismPresentation.Markings
