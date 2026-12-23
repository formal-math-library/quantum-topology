/-
The cube data of the designed grids that present knots.
-/
import Canon.Lemmas.Dowlin.DesignedEdge
import Canon.Lemmas.Dowlin.DesignedVertex

/-!
# The designed grid of a knot carries cube data

The homology of the resolved blocks is cyclic over every state and no edge above the crossings
vanishes on it, so the designed grid of a braid word carries the data of a cube model; if the grid
presents a knot, the gradings of the family at the crossings are `M - A` up to a constant.

## Main results

* `KnotFloer.exists_isDesignedCube_of_presents`.
-/

open scoped Manifold
open Grid Grid.BraidGrid

namespace KnotFloer

/-- **The designed grid of a knot carries cube data**, with `M - A` at the crossings. -/
theorem exists_isDesignedCube_of_presents (m : ℕ) (w : List (Fin (m - 1) × Bool)) (hm : 0 < m)
    (S : SignAssignment (size w))
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hG : (diagram w (crossings w)).Presents K) :
    ∃ g shift base gen, IsDesignedCube w hm S g shift base gen ∧
      ∃ C : ℤ, ∀ x, g (sgn w) x = (diagram w (crossings w)).maslov x -
        (diagram w (crossings w)).totalAlexander x + C := by
  obtain ⟨shift, gen, hcyc, hdeg⟩ := exists_cyclic_gen w hm S
  exact ⟨familyGrading w, shift, crossingBase w, gen,
    ⟨isGraded_family w hm S, hcyc, hdeg, edge_ne_zero_of_cyclic w hcyc⟩,
    exists_familyGrading_sgn_eq hG.comp_eq⟩

end KnotFloer
