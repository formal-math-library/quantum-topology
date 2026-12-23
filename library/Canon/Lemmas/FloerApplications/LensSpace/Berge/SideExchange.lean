/-
The tube of the simple knot seen from the other side.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Berge.Sides

/-!
# The tube seen from the other side

The exchange of the two sides carries the tube of the exchanged datum to the tube of the datum,
half a period later and with the same disc coordinate.

## Main results

* `FarFloer.LensBerge.Datum.proj_chart_swap`: the exchanged tube.
-/

open Set Real
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.LensBerge.Datum

variable (d : Datum) {L : Type} [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] [IsManifold (𝓡 3) ∞ L]
  {oL : Manifold.Orientation (𝓡 3) L} (π' : Projection d.p d.q oL)

/-- The exchanged tube is the tube half a period later. -/
theorem proj_chart_swap {q' c : ℤ} (h : d.q * q' = 1 + d.p * c) (θ : ℝ) {w : ℂ}
    (hw : ‖w‖ < 1 / 2) :
    π'.swap (Circle.exp d.riseB) q' c h ((d.swap q' c h).chart (θ, w)) =
      π' (d.chart (θ + π, w)) := by
  rw [Datum.chart, π'.swap_point h (Ioo_subset_Icc_self (height_mem θ hw)), d.swap_angleB h,
    d.swap_angleA h, sub_add_cancel, height_add_pi θ, neg_neg]
  rfl

end FarFloer.LensBerge.Datum

end
