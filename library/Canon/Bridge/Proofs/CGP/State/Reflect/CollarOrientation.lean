/-
The collar of the manifold with the opposite orientation.
-/
import Canon.Other.Proofs.TQFT.Bordism

/-!
# The collar of the manifold with the opposite orientation

## Main results

* `Canon.ClosedOrientedManifold.collarOrientation_reverse`: reversing a closed manifold reverses
  the orientation of its collar.
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon

/-- The product orientation changes its sign with the first factor. -/
lemma ClosedOrientedManifold.collarOrientation_reverse {d : ℕ} (X : ClosedOrientedManifold d) :
    X.reverse.collarOrientation = -X.collarOrientation := by
  ext1
  funext p
  exact prodOrientation_neg_left _ _

end Canon

end
