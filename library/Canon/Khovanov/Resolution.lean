/-
The chains of a diagram with one crossing smoothed, inside the Khovanov chains of the diagram.
-/
import Canon.Khovanov.Homology
import Canon.Diagram.Resolve

/-!
# Smoothing one crossing in the Khovanov complex

Let `c` be a crossing of the diagram `D`.  The enhanced states of `D` whose state has the value
`e` at `c` are the enhanced states of the diagram `D.resolve c e`, in which `c` is replaced by
its `0`-smoothing (`e = false`) or by its `1`-smoothing (`e = true`).  So the chains of `D` are
the direct sum of the chains of the two smoothed diagrams.

## Main definitions

* `KhovanovB.EnhancedState.restrict`: the enhanced state of `D.resolve c e` given by an enhanced
  state of `D`.
* `KhovanovB.resolveIncl R D c e`: the chains of `D.resolve c e` as chains of `D`.
-/

namespace KhovanovB

open Diagram

/-- The circle of the state `s` of `D` that a given circle of the diagram smoothed at the
crossing `c` is, for the state which `s` induces on the other crossings.  A circle through a
dart is the circle of `s` through the same dart of `D`, and a component without crossings of `D`
is the same component.  Of the circles without crossings that the smoothing closes up, the first
is the circle of `s` through the dart `0` of `c` if the arc at that dart closes up by itself;
every other one is the circle through the dart `2` of `c`. -/
def resolveCircle (D : PD) (c : D.Crossing) (e : Bool) (s : D.State) :
    (D.resolve c e).Circle (fun k => s (PD.skip c k)) → D.Circle s :=
  Sum.elim (fun d => D.dartCircle s (D.resolveDart c e d.1))
    (fun l =>
      if h : l.1 < D.loops then D.loopCircle s ⟨l.1, h⟩
      else if l.1 = D.loops ∧ D.edge (c, 0) = D.smooth (fun _ => e) (c, 0) then
        D.dartCircle s (c, 0)
      else D.dartCircle s (c, 2))

/-- The enhanced state of the diagram smoothed at the crossing `c` that an enhanced state of `D`
gives: the state is restricted to the other crossings, and every circle keeps its label.  It is
meant for enhanced states whose state has the value `e` at `c`. -/
def EnhancedState.restrict {D : PD} (S : EnhancedState D) (c : D.Crossing) (e : Bool) :
    EnhancedState (D.resolve c e) where
  state := fun k => S.state (PD.skip c k)
  label := fun C => S.label (resolveCircle D c e S.state C)

/-- The chains of the diagram `D.resolve c e`, in which the crossing `c` of `D` is replaced by
its `0`-smoothing (`e = false`) or its `1`-smoothing (`e = true`), as chains of `D`: the basis
vector of an enhanced state of the smoothed diagram is sent to the basis vector of the enhanced
state of `D` with the same smoothings at the other crossings, the smoothing `e` at `c`, and the
same labels on the circles.  In terms of coefficients, the value of the image of `y` at an
enhanced state `S` of `D` is the value of `y` at the restriction of `S` if the state of `S` has
the value `e` at `c`, and zero otherwise.

See more: Lee, An endomorphism of the Khovanov invariant (2005), §2.2.2
Convention: when the smoothing closes up two circles without crossings, the first of the two new components of the smoothed diagram is the one through the dart 0 of the crossing. -/
def resolveIncl (R : Type*) [CommRing R] (D : PD) (c : D.Crossing) (e : Bool) :
    (EnhancedState (D.resolve c e) → R) →ₗ[R] (EnhancedState D → R) where
  toFun y := fun S => if S.state c = e then y (S.restrict c e) else 0
  map_add' y z := by
    funext S
    by_cases h : S.state c = e
    · simp only [if_pos h, Pi.add_apply]
    · simp only [if_neg h, Pi.add_apply, add_zero]
  map_smul' r y := by
    funext S
    by_cases h : S.state c = e
    · simp only [if_pos h, Pi.smul_apply, RingHom.id_apply]
    · simp only [if_neg h, Pi.smul_apply, RingHom.id_apply, smul_zero]

end KhovanovB
