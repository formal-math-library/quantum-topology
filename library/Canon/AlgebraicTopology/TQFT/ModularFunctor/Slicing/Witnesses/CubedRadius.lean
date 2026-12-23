/-
The smooth ball is not a smoothing of every piecewise linear ball.
-/
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Slicing.Witnesses.Ball
import Canon.Lemmas.ComplementaryLemmas.TetrahedronBall.CubedRadius

/-!
# A piecewise linear ball of which the smooth ball is not a smoothing

* `ComplementaryLemmas.TetrahedronBall.cubedPL`: the ball, given as a single tetrahedron that is mapped
  onto it with the cube of the radius for the radius.
* `ComplementaryLemmas.TetrahedronBall.not_isSmoothing_cubedPL`: the smooth ball is not a smoothing of it.
-/

noncomputable section

open Manifold EuclideanGeometry
open scoped Topology

namespace ComplementaryLemmas.TetrahedronBall

/-- The ball, given as a single tetrahedron that is mapped onto it with the cube of the radius for
the radius. -/
def cubedPL : PLManifold 3 (ClosedBall 3) := cubedTetrahedron

/-- The smooth ball is not a smoothing of the tetrahedron with the cube of the radius: the chart of
the ball at its centre is an inversion at a point of the boundary, which is smooth there. -/
theorem not_isSmoothing_cubedPL : ¬cubedPL.IsSmoothing := by
  have hpole : (0 : EuclideanSpace ℝ (Fin 3)) ≠ ClosedBall.pole 3 := fun h => by
    simpa [← h] using ClosedBall.norm_pole (n := 3)
  have hchart : chartAt (EuclideanHalfSpace 3) (show ClosedBall 3 from origin) =
      ClosedBall.chart (.refl ℝ _) := if_neg hpole
  refine @not_isSmoothing_cubedTetrahedron ClosedBall.instChartedSpace
    (inversion (ClosedBall.pole 3) √2)
    ((contDiffAt_const.inversion contDiffAt_const contDiffAt_id hpole).differentiableAt
      (n := 1) one_ne_zero) ?_
  have hsource := (ClosedBall.chart (.refl ℝ (EuclideanSpace ℝ (Fin 3)))).open_source.mem_nhds
    (show (show ClosedBall 3 from origin) ∈ _ from hpole)
  filter_upwards [hsource] with y hy
  change (chartAt (EuclideanHalfSpace 3) (show ClosedBall 3 from origin) y).1 = _
  rw [hchart]
  exact ClosedBall.val_chart_apply _ hy

end ComplementaryLemmas.TetrahedronBall

end
