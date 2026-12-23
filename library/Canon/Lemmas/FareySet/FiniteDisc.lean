/-
The glued triangle and the glued square drawn in the disc, with connected neighbourhoods of
their cusps.
-/
import Canon.Lemmas.FareySet.DiscChart
import Canon.Lemmas.FareySet.FiniteWitness
import Canon.Lemmas.Surface.IdealRealization.CuspConnected

/-!
# The triangle and the square in the disc

The triangle with the cusps `0`, `1`, `2` and the square with the cusps `0`, `1`, `2`, `3` cut
by the diagonal from `0` to `2` (`Canon/Lemmas/FareySet/FiniteMarking.lean`) are drawn in the
open unit disc, their cusps at points of the unit circle in the cyclic order of `Fin 3` and of
`Fin 4`, and every neighbourhood of one of their cusps contains a connected one.  The conditions
of the general statements (`FareySet.exists_disc_of_sbtw`,
`Surface.IdealRealization.IsVertexLabelling.exists_isPreconnected_mem_cusp`) are decided by
evaluation.  Nothing here depends on a labelling of the pairs of cusps.

## Main statements

* `FareySet.FiniteMarking.exists_disc_triangle`, `FareySet.FiniteMarking.exists_disc_square`:
  the disc charts.
* `FareySet.FiniteMarking.exists_isPreconnected_cusp_triangle`,
  `FareySet.FiniteMarking.exists_isPreconnected_cusp_square`: connected neighbourhoods of the
  cusps.
-/

open Filter Topology Surface Surface.IdealRealization

namespace FareySet.FiniteMarking

attribute [local instance] decidableSbtwFin

/-- **The triangle in the disc.**  The glued triangle has a continuous injective map into the
open unit disc that runs into a point of the unit circle along the neighbourhoods of each cusp,
the three points following each other on the circle as the cusps do in `Fin 3`. -/
theorem exists_disc_triangle :
    ∃ (d : IdealRealization triangleSide → ℂ) (θ : Fin 3 → Real.Angle), Continuous d ∧
      Function.Injective d ∧ (∀ e, ‖d e‖ < 1) ∧
      (∀ c, Tendsto d (isVertexLabelling_triangle.cusp c) (𝓝 ((θ c).toCircle : ℂ))) ∧
      ∀ a b c : Fin 3, sbtw a b c ↔ sbtw (θ a) (θ b) (θ c) :=
  exists_disc_of_sbtw isVertexLabelling_triangle (by decide) (by decide) (by decide)

/-- Every neighbourhood of a cusp of the triangle contains a connected one: one corner of the
triangle lies at each cusp. -/
theorem exists_isPreconnected_cusp_triangle (c : Fin 3) :
    ∀ A ∈ isVertexLabelling_triangle.cusp c, ∃ B ∈ isVertexLabelling_triangle.cusp c,
      B ⊆ A ∧ IsPreconnected B := by
  refine isVertexLabelling_triangle.exists_isPreconnected_mem_cusp c fun p q hp hq => ?_
  have hpq : p = q := (by decide : ∀ p q : Fin 1 × Fin 3,
    triangleVertex p.1 p.2 = triangleVertex q.1 q.2 → p = q) p q (hp.trans hq.symm)
  rw [hpq]

/-- **The square in the disc.**  The glued square has a continuous injective map into the open
unit disc that runs into a point of the unit circle along the neighbourhoods of each cusp, the
four points following each other on the circle as the cusps do in `Fin 4`. -/
theorem exists_disc_square :
    ∃ (d : IdealRealization squareSide → ℂ) (θ : Fin 4 → Real.Angle), Continuous d ∧
      Function.Injective d ∧ (∀ e, ‖d e‖ < 1) ∧
      (∀ c, Tendsto d (isVertexLabelling_square.cusp c) (𝓝 ((θ c).toCircle : ℂ))) ∧
      ∀ a b c : Fin 4, sbtw a b c ↔ sbtw (θ a) (θ b) (θ c) :=
  exists_disc_of_sbtw isVertexLabelling_square (by decide) (by decide) (by decide)

/-- Two corners of the square at the same cusp are equal or adjacent across the diagonal. -/
theorem eq_or_fanAdj_square : ∀ p q : Fin 2 × Fin 3,
    squareVertex p.1 p.2 = squareVertex q.1 q.2 → p = q ∨ FanAdj squareSide p q := by
  unfold FanAdj
  decide

/-- Every neighbourhood of a cusp of the square contains a connected one: the corners of the
two triangles at an end of the diagonal are adjacent. -/
theorem exists_isPreconnected_cusp_square (c : Fin 4) :
    ∀ A ∈ isVertexLabelling_square.cusp c, ∃ B ∈ isVertexLabelling_square.cusp c,
      B ⊆ A ∧ IsPreconnected B := by
  refine isVertexLabelling_square.exists_isPreconnected_mem_cusp c fun p q hp hq => ?_
  rcases eq_or_fanAdj_square p q (hp.trans hq.symm) with hpq | hpq
  · rw [hpq]
  · exact Relation.ReflTransGen.single hpq

end FareySet.FiniteMarking
