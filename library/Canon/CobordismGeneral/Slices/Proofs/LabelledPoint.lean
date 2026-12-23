import Canon.CobordismGeneral.Slices.Proofs.RegularMap

/-!
# The labelled point

The point of dimension `n + 1` with its standard frame and labels zero has no critical point of the
last time.  It is the product of the standard sliced point with the interval, and forgetting the
labels gives the point with its standard frame.

## Main definitions

* `CobordismGeneral.Slices.labelledPoint n`: the point in the bottom of the filtration.

## Main results

* `CobordismGeneral.Slices.forgetLabels_labelledPoint`: its frame.
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismGeneral.Slices

open Assembly (framesPoint)
open Generation (filtration monotone_filtration)

/-- The point with its standard frame and labels zero, among the labelled bordisms without
critical points of the last time. -/
def labelledPoint (n : ℕ) :
    ((filtration n 0).toDiagram.obj (CobordismLow.objectIndex (n + 1))) _⦋0⦌ :=
  ((regularMap n).app (CobordismLow.objectIndex (n + 1))).app (op ⦋0⦌)
    (slicedPoint (default : StableFrames n))

/-- **Forgetting the labels of the labelled point gives the point with its standard frame.** -/
theorem forgetLabels_labelledPoint (n : ℕ) :
    ((forgetLabels (n + 1)).app (CobordismLow.objectIndex (n + 1))).app (op ⦋0⦌)
        (labelledPoint n).1 = framesPoint (n + 1) := by
  rw [labelledPoint, regularMap_slicedPoint]
  rfl

end CobordismGeneral.Slices
