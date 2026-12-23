import Canon.Export.Higher.SliceForget
import Canon.InfinityCat.Cofinal
import Mathlib.AlgebraicTopology.Quasicategory.Basic

/-!
# The projection from a slice over a vertex
-/

universe u

open Simplicial

namespace Export

/-- For a vertex `x` of a quasicategory `X` the projection `X/x ⟶ X` is a right fibration.

Catalogue: qt-thm-w-export-isrightfibration-oververtex-forget -/
theorem isRightFibration_overVertex_forget (X : SSet.{u}) [SSet.Quasicategory X] (x : X _⦋0⦌) :
    InfinityCat.IsRightFibration (sliceOverVertexForget x) :=
  sorry

end Export
