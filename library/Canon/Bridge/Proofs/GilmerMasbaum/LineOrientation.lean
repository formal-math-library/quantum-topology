/-
The orientation of the line in both parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.IntervalOrientation
import Canon.Lemmas.Manifold.Orientation.Line

/-!
# The orientation of the line
-/

open scoped Manifold ContDiff

namespace GilmerMasbaum

/-- The orientation of the line is the same in both parts of the library. -/
theorem toOther_lineOrientation :
    Manifold.lineOrientation.toOther = Canon.ManifoldOrientation.real := by
  rw [Manifold.Orientation.toOther_ofModel]
  change Canon.ManifoldOrientation.ofVectorSpace _ =
    Canon.ManifoldOrientation.ofVectorSpace Canon.realOrientation
  congr 1

end GilmerMasbaum
