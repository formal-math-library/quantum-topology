/-
Concordance of knots through slice knots.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Model.SliceConcordance
import Canon.Lemmas.GridConcordance.Slice.ConcordanceSum

/-!
# Concordance of knots through slice knots

Two knots `K` and `K'` of the three-sphere are concordant, that is, joined by an annulus in the
product of the sphere with an interval, exactly when `K # (-K')` bounds a smooth disc in the ball.
Here `-K'` is the mirror image of `K'` with the reversed orientation.

## Main result

* `Knot.concordant_iff_isSlice`: concordance through the connected sum.
-/

open scoped Manifold
open Metric

namespace Knot

/-- Two knots are **concordant** exactly when the connected sum `J` of the first with the mirror
image of the second, with the reversed orientation, is **slice**. -/
theorem concordant_iff_isSlice {K K' J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hJ : IsSphereConnectedSum K K'.sphereMirror.reverse J) : Concordant K K' ↔ IsSlice J :=
  ⟨fun h => GridConcordance.isSlice_of_concordant h hJ, fun h =>
    (GridConcordance.concordant_iff_sum_concordant_unknot hJ).2
      (FarTopology.Rank.concordant_unknot_of_isSlice h)⟩

end Knot
