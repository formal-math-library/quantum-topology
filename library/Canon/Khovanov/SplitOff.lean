/-
Labelling a small circle that a crossing splits off.
-/
import Canon.Khovanov.Homology

/-!
# Labelling a circle that a crossing splits off

In the proofs that Khovanov homology is invariant under the Reidemeister moves one meets a
crossing `c` of a diagram whose two smoothings differ by a small circle: the smoothing in which
`c` gets the 0-resolution is the smoothing in which `c` gets the 1-resolution, together with one
more circle.  The chains over the states of the first kind are then the chains over the states of
the second kind tensored with the algebra `A` of the extra circle, and one writes `y ⊗ 1` and
`y ⊗ x` for the chain `y` with the extra circle labelled `1` or `x`.

This file defines the map `y ↦ y ⊗ 1` (or `y ↦ y ⊗ x`) on the chains of the diagram, the extra
circle being named by a dart on it.

## Main definitions

* `KhovanovB.IsSplitOff D c w ℓ T S`: the enhanced state `S` is the enhanced state `T` with the
  crossing `c` given the 0-resolution, which splits off the circle through the dart `w`, and
  that circle labelled `ℓ`;
* `KhovanovB.splitOff R D c w ℓ`: the linear map on chains that sends the basis vector of `T` to the
  sum of the basis vectors of such `S`.
-/

namespace KhovanovB

open Diagram

universe u

/-- The enhanced state `S` is obtained from the enhanced state `T` by changing the crossing `c`
from the 1-resolution to the 0-resolution, which splits off the circle through the dart `w`, and
labelling that circle by `ℓ`: the state of `T` has the 1-resolution at `c`, the state of `S` is
that of `T` with the 0-resolution at `c`, the two arcs of `S` at `c` lie on different circles,
one of which is the circle through `w` (a dart at `c` lies on it and the opposite dart does not),
the circle of `S` through `w` carries the label `ℓ`, and every other circle of `S` carries the
label of the circle of `T` through the same dart, or of the same component without crossings. -/
def IsSplitOff (D : PD) (c : D.Crossing) (w : D.Dart) (ℓ : Bool) (T S : EnhancedState D) : Prop :=
  T.state c = true ∧ S.state = Function.update T.state c false ∧
    (∃ d : D.Dart, d.1 = c ∧ D.dartCircle S.state d = D.dartCircle S.state w ∧
      D.dartCircle S.state (D.opp d) ≠ D.dartCircle S.state w) ∧
    S.label (D.dartCircle S.state w) = ℓ ∧
    (∀ d : D.Dart, D.dartCircle S.state d ≠ D.dartCircle S.state w →
      S.label (D.dartCircle S.state d) = T.label (D.dartCircle T.state d)) ∧
    ∀ l : Fin D.loops, S.label (D.loopCircle S.state l) = T.label (D.loopCircle T.state l)

instance instDecidableIsSplitOff (D : PD) (c : D.Crossing) (w : D.Dart) (ℓ : Bool)
    (T S : EnhancedState D) : Decidable (IsSplitOff D c w ℓ T S) := by
  unfold IsSplitOff
  infer_instance

/-- The map `y ↦ y ⊗ v` on the chains of the diagram `D`, for a crossing `c` whose 0-resolution
splits off a circle, the circle through the dart `w`, and for the basis element `v` of `A`
named by `ℓ` (`false` is `1 = v₊`, `true` is `x = v₋`).  Let `T` be an enhanced state whose state
has the 1-resolution at `c`, such that with the 0-resolution at `c` the two arcs at `c` lie on
different circles, one of them the circle through `w`: the 0-resolution splits that circle off.
The basis vector of `T` is sent to the basis vector of the enhanced state with the 0-resolution
at `c` in which the circle through `w` is labelled `ℓ` and the other circles are labelled as in
`T`; the basis vectors of all other enhanced states are sent to zero.  So the image of the chains
over such a state with the 1-resolution at `c` is the space of the chains over the same state
with the 0-resolution at `c` in which the circle through `w` is labelled `ℓ`.

See more: Lee, An endomorphism of the Khovanov invariant (2005), §2.2.2
Convention: the circle split off is named by a dart `w` on it; the 0-resolution of `c` splits off the circle through `w` when its two arcs at `c` lie on different circles, one of them the circle through `w`, and the map is zero on the basis vectors of the other enhanced states. -/
def splitOff (R : Type u) [CommRing R] (D : PD) (c : D.Crossing) (w : D.Dart) (ℓ : Bool) :
    (EnhancedState D → R) →ₗ[R] (EnhancedState D → R) :=
  Matrix.vecMulLinear (Matrix.of fun T S => if IsSplitOff D c w ℓ T S then (1 : R) else 0)

end KhovanovB
