import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Adjacent
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Rotate

/-!
# All rotations of a frame

A node below another one is rotated towards its sibling by one flip and away from it after a half
twist, a node at the root by the choice of another root.

## Main results

* `hasRotations`: every node can be rotated both ways.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Stable

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- **The rotations**: every node of every frame can be rotated both ways. -/
theorem hasRotations : HasRotations E := by
  intro Γ L T N hF a b A B p hp
  rcases hp with ⟨q, x, y, tx, ty, hs, ht, rfl⟩ | ⟨c, hc, ht, rfl⟩
  · rcases ht with rfl | rfl
    · exact ⟨hF.canRotate_left_far hs, hF.canRotate_left hs⟩
    · exact ⟨hF.canRotate_right hs, hF.canRotate_right_far hs⟩
  · exact hF.canRotate_root hc ht

end ConjectureProofs.FGDuality.Cut
