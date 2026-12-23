/-
The standard orientation of the half line.
-/
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The standard orientation of the half line

Collars of bordisms are parametrised by products with the half line `[0, ∞)`, Mathlib's
`EuclideanHalfSpace 1`.  This file fixes its orientation.

## Main definitions

* `BordismB.halfLine`: the orientation of `[0, ∞)` in which the direction of increasing values is
  positive.
-/

open scoped Manifold
open Module

noncomputable section

namespace BordismB

/-- The standard orientation of the half-line `[0, ∞)`, in which the vector pointing towards
increasing values is positive. -/
def halfLine : Manifold.Orientation (𝓡∂ 1) (EuclideanHalfSpace 1) :=
  Manifold.Orientation.ofModel (𝓡∂ 1)
    ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).orientation

end BordismB
