/-
The standard marking of the one-holed torus.
-/
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Piece
import Canon.Lemmas.BordismPresentation.GenusZero.ChartMarking

/-!
# The standard marking of the one-holed torus

The one-holed torus has a standard marking with one curve, and the seam between the holes closes
up to the circle `w = i`.

## Main definitions

* `BordismPresentation.OneHoledTorus.marking`: the standard marking.

## Main results

* `BordismPresentation.OneHoledTorus.isStandardChart_chart`: the coordinates are a standard
  chart of the marking.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Filter Surface Surface.Planar

noncomputable section

namespace BordismPresentation.OneHoledTorus

/-- The data of the marking. -/
def chartData : PantsChartData eSurface where
  curves := {curve}
  points := {basePoint}
  charts := {chart}
  finite_curves := finite_singleton _
  isSimpleClosedCurve := by rintro c rfl; exact isSimpleClosedCurve_curve
  pairwise_disjoint := pairwise_singleton _ _
  disjoint_boundary := by rintro c rfl; exact disjoint_curve
  points_subset := singleton_subset_iff.2 ⟨curve, rfl, mem_curve_basePoint⟩
  existsUnique_point := by
    rintro c rfl
    exact ⟨basePoint, ⟨rfl, mem_curve_basePoint⟩, fun p hp => hp.1⟩
  isPieceChart := by rintro φ rfl; exact isPieceChart_chart
  eq_of_inter_nonempty := by rintro φ rfl φ' rfl -; rfl
  cover x hx := ⟨chart, rfl, image_chart_open ▸ hx⟩

/-- The standard marking. -/
def marking : Marking eSurface :=
  chartData.marking

theorem isStandardChart_chart : marking.IsStandardChart chart :=
  chartData.isStandardChart rfl

theorem isStandard_marking : marking.IsStandard :=
  chartData.isStandard

end BordismPresentation.OneHoledTorus
