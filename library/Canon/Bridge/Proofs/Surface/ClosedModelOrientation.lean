/-
The closed model surface of the other part of the library, with its orientation as one of ours.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar

/-!
# The orientation of the closed model surface

The standard orientation of `Canon.HandlebodyProfile.Surface g`, read as a `Manifold.Orientation`.

## Main definitions

* `QuantumRep.closedModelOrientation g`
-/

open scoped Manifold

noncomputable section

namespace QuantumRep

open Canon.HandlebodyProfile

/-- The standard orientation of the closed surface of genus `g`, as a `Manifold.Orientation`. -/
def closedModelOrientation (g : ℕ) : Manifold.Orientation (𝓡 2) (Surface g) :=
  Manifold.Orientation.ofOther (Canon.StandardCollar.orientation g)

end QuantumRep
