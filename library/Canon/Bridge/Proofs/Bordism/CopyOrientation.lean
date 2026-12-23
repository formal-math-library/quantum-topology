/-
The orientation of a bordism and of its copy in the other part of the library.
-/
import Canon.Bridge.Proofs.Bordism.CollarModel

/-!
# The orientation of the copy of a bordism

The identity onto the copy of a bordism in the other part of the library preserves the orientation.
-/

open scoped Manifold ContDiff

namespace BordismB

variable {S T : ClosedOrientedManifold 2}

/-- The identity onto the copy in the other part of the library preserves the orientation. -/
theorem isOrientationPreserving_toOtherDiffeomorph (W : BordismB S T) :
    Canon.IsOrientationPreserving W.orientation.toOther W.toOther.orientation
      W.toOtherDiffeomorph :=
  (Manifold.Orientation.preserves_toOther_iff _ _ _).2
    (Manifold.ModelChange.preserves_equiv _ _ W.orientation)

end BordismB
