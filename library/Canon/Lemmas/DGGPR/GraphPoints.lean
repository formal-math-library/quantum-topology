/-
The points of a ribbon graph in a bordism lie in the domain of its chart.
-/
import Canon.Lemmas.DGGPR.Operations.Basic

/-!
# The points of a ribbon graph in a bordism

## Main results

* `DGGPR.CobordismGraph.mem_nhd_of_mem_figure`
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set

universe v u

namespace DGGPR.CobordismGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}

/-- The points of the drawing in the open cube are in the neighbourhood of the embedding. -/
theorem mem_nhd_of_mem_figure (G : CobordismGraph (S := S) (S' := S') W)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ G.diagram.figure.1)
    (hc : z.1 ∈ openCube) : z.1 ∈ G.nhd := by
  obtain ⟨r, s, hs, a, -, b, -, γ, rfl⟩ := hz
  exact G.support_subset_nhd ⟨G.diagram.strand_mem_support r hs, hc⟩

end DGGPR.CobordismGraph
