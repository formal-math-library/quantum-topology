/-
The corners at the tops of the cores and the slid family.
-/
import Canon.Lemmas.FloerAnalysis.HS.SlideModelBuild
import Canon.Lemmas.FloerAnalysis.ISO.BandTops

/-!
# The top corners of a base

In every place the core and the slid circle cross twice.  On the pants the top crossing is the one
in the upper half plane of the chart, in the bands it is the top of the zero wave and the sine.

## Main definitions

* `FloerAnalysis.HS.SlideBase.IsTopCorners`: these points.
-/

noncomputable section

open Set
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff

namespace FloerAnalysis.HS.SlideBase

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

/-- The points are, place by place, the top crossings of the cores and the slid family. -/
def IsTopCorners (top : Fin D.d → D.Surface) : Prop :=
  ∀ l, top l ∈ range (B.coreCurve l) ∩ range (B.slidFamily l) ∧
    (l ≠ B.kept → l ≠ B.slid → top l = topPoint B.band 0 (1 / 8, 0) l) ∧
    ((l = B.kept ∨ l = B.slid) → ∃ z ∈ B.window, top l = B.chart z ∧ 0 < z.im)

end FloerAnalysis.HS.SlideBase

end
