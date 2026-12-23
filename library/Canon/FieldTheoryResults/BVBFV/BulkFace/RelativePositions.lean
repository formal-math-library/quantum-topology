/-
Relative positions of points that come together.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Relative positions

When points of a manifold come together at an interior point `x`, their relative positions are
vectors in the tangent space at `x`.  Translations are fixed by putting the first one at the origin.
-/

open scoped Manifold

noncomputable section

namespace Supplements

variable {n j : ℕ}

/-- The relative positions of `j + 2` points of `ℝ ^ (n + 1)`: the coordinates of all points but the
first, in one row. -/
abbrev RelativePositions (n j : ℕ) : Type :=
  EuclideanSpace ℝ (Fin (j * (n + 1) + n + 1))

/-- The points with the relative positions `u`, the first one at the origin. -/
def relativePoints (u : RelativePositions n j) : Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1)) :=
  Fin.cons 0 fun a => WithLp.toLp 2 fun i =>
    u (Fin.cast (Nat.succ_mul j (n + 1)) (finProdFinEquiv (a, i)))

/-- The points of a manifold near `x` with the relative positions `z.2` at the scale `t`, all moved
by `z.1`, in the chart at `x`. -/
def collapsingPoints {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    (x : M) (t : ℝ) (z : EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n j) (a : Fin (j + 2)) :
    M :=
  (extChartAt (𝓡∂ (n + 1)) x).symm (extChartAt (𝓡∂ (n + 1)) x x + z.1 + t • relativePoints z.2 a)

end Supplements
