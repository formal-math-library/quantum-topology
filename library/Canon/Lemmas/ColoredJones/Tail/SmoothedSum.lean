/-
The vertex sum with one crossing replaced by its `A`-smoothing.
-/
import Canon.Lemmas.ColoredJones.Tail.PartGluing

/-!
# The vertex sum at a smoothed crossing

With the crossing `v` replaced by its `A`-smoothing, a state gives complementary counts to the two
darts joined at `v`, and a strand that arrives at a dart of `v` turns by the corner there.

## Main definitions

* `Diagram.PD.smoothedValues`, `Diagram.PD.smoothedSum`: the counts and the state sum.
-/

open Finset

namespace Diagram

namespace PD

variable {R : Type*} [CommRing R]

/-- The counts complementary along the arcs and along the `A`-smoothing at `v`. -/
def smoothedValues (D : PD) (N : ℕ) (v : D.Crossing) : Finset (D.Dart → ℤ) :=
  (D.arcValues N).filter fun m =>
    ∀ j : ZMod 4, m (D.smooth (fun _ => false) (v, j)) = N - m (v, j)

/-- The state sum of the code with the crossing `v` replaced by its `A`-smoothing, without the
components that meet no crossing. -/
noncomputable def smoothedSum (D : PD) (η A : Rˣ) (φ : PowerSeries ℤ →+* R) (N : ℕ)
    (τ : D.Dart → ℤ) (v : D.Crossing) : R :=
  ∑ m ∈ D.smoothedValues N v,
    ((η ^ (∑ d, τ d * m d +
        ∑ j : ZMod 4, D.cornerTurn (fun _ => false) (v, j) * ((N : ℤ) - m (v, j))) : Rˣ) : R) *
      ∏ c ∈ univ.erase v, D.localWeight η A φ N m c

end PD

end Diagram
