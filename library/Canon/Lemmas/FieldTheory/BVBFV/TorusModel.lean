/-
The torus as a polarised manifold with empty boundary.
-/
import Canon.FieldTheory.BVBFV.PolarisedManifold
import Canon.Lemmas.Manifold.TorusTopForm

/-!
# The torus as a polarised manifold

The torus, with empty boundary: a closed manifold of even dimension.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.TorusModel

open Manifold

attribute [local instance] TorusOverHalfSpace.isManifold TorusOverHalfSpace.compactSpace
  TorusOverHalfSpace.t2Space emptyCurveChartedSpace isManifold_emptyCurve

/-- The torus, with nothing to polarise. -/
def torus : PolarisedManifold 1 where
  M := TorusOverHalfSpace
  orientation := TorusOverHalfSpace.orientation
  N := PEmpty.{1}
  boundaryOrientation := Orientation.ofIsEmpty
  incl := PEmpty.elim
  smooth_incl := fun x => x.elim
  isBoundary := isBoundary_torus_empty
  aPart := Set.univ
  isClopen_aPart := isClopen_univ

end BVBFV.TorusModel

end
