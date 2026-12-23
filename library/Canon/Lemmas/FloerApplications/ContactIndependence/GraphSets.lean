/-
Graphs of real functions in the plane.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Graphs in the plane

The graphs of `0` and of `±√3 x (1 - x)` meet pairwise at `0` and `1`.

## Main definitions

* `FarFloer.ContactIndependence.TrianglePlane.graphSet`: graphs over the real part.
* `FarFloer.ContactIndependence.TrianglePlane.arch`: the parabola.
-/

noncomputable section

namespace FarFloer.ContactIndependence.TrianglePlane

/-- The graph of `g` over the real part. -/
def graphSet (g : ℝ → ℝ) : Set (Fin 1 → ℂ) :=
  {w | (w 0).im = g (w 0).re}

/-- The parabola through `0` and `1` of slope `√3` at `0`. -/
def arch (x : ℝ) : ℝ :=
  Real.sqrt 3 * (x * (1 - x))

end FarFloer.ContactIndependence.TrianglePlane

end
