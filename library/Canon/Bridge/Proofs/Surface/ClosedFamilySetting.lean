/-
The standard closed surface of the other part of the library, with its orientation as one of ours.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Surface.ClosedModelOrientation
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.WordSlide
import Canon.QuantumRep.AMU.Statements

/-!
# The closed surface that carries the family of Detcherry and Kalfagianni

The infinite family of mapping classes is built on the closed surface
`Canon.HandlebodyProfile.Surface g`, whose handles, twists and slide of points are available.

* `QuantumRep.preserves_handleWord_closedModel`: the word of twists preserves orientation.
-/

open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

open Canon.HandlebodyProfile Canon.StandardSurface

/-- The word of twists in the handles preserves the orientation of the closed surface. -/
theorem preserves_handleWord_closedModel (g : ℕ) (k : ℕ → ℤ) :
    (closedModelOrientation g).Preserves (closedModelOrientation g) (handleWord g k g) := by
  rw [← Manifold.Orientation.preserves_toOther_iff]
  simpa [closedModelOrientation] using isOrientationPreserving_handleWord _ k g

end QuantumRep
