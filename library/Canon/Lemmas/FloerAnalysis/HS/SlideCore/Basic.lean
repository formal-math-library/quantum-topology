/-
The pants lie in the window.
-/
import Canon.Lemmas.FloerAnalysis.HS.OutsideBands
import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings.IsSmoothEmbeddingTranslateCurve
import Canon.Lemmas.FloerAnalysis.HS.SlideFamilies

/-!
# The pants lie in the window

## Main results

* `FloerAnalysis.HS.SlideBase.pants_subset_window`: the pants lie in the window.
* `FloerAnalysis.HS.SlideBase.range_coreCurve`: the point set of a core.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.HS

namespace SlideBase

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

/-- The pants lie in the window. -/
theorem pants_subset_window : B.shape.pants ⊆ B.window :=
  (B.shape.pants_subset_enlarge B.small).trans B.enlarge_subset

/-- The point set of a core. -/
theorem range_coreCurve (l : Fin D.d) :
    range (B.coreCurve l) = range fun θ => B.shell l (θ, 0) := by
  rw [coreCurve, B.isBandFamily.range_bandCurve, ← B.range_band_core]
  simp [Isotopy.wave]

end SlideBase

end FloerAnalysis.HS
