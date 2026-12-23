/-
The ladybug matching of a ladybug configuration, as a bijection between the circles of its two
surgeries.
-/
import Canon.Khovanov.Ladybug

/-!
# The ladybug matching as a bijection

A ladybug configuration consists of one circle and two arcs whose ends alternate along it.  The
surgery along either arc cuts the circle in two, and the right pair of Lipshitz and Sarkar gives
a bijection between the two circles of the first surgery and the two circles of the second: a
circle goes to the circle that contains the same arc of the right pair.

In the cube of resolutions of a diagram code the configuration is cut out by a state `s` and two
crossings `a` and `b` with the `0`-smoothing (`KhovanovB.IsLadybug`); the circles of the surgery
along the arc at a crossing are the circles through that crossing once its smoothing is changed.

## Main definitions

* `KhovanovB.IsLadybugMatching D s a b e`: the bijection `e` is the ladybug matching of the
  ladybug configuration of the crossings `a` and `b` in the state `s`.
-/

namespace KhovanovB

/-- The bijection `e` is the **ladybug matching** of the ladybug configuration that the
crossings `a` and `b` form in the state `s` of a diagram code, the arc at `a` being the first
arc and the arc at `b` the second.

The surgery along the first arc leaves two circles through `a`, the circles `Z₁₁` and `Z₁₂` of
the state with the smoothing at `a` changed; the surgery along the second arc leaves two circles
through `b`, the circles `Z₂₁` and `Z₂₂` of the state with the smoothing at `b` changed.  The
bijection `e` goes from the first two circles to the second two, and it sends each circle to the
circle that contains the same arc of the right pair (`KhovanovB.LadybugMatched`).

See more: lipshitz-sarkar-khovanov-homotopy-type p.41
See more: lipshitz-sarkar-khovanov-homotopy-type p.42
See more: lipshitz-sarkar-khovanov-homotopy-type p.42
Convention: a predicate on a bijection, from the circles through a after the surgery at a to the circles through b after the surgery at b; it holds only if a and b form a ladybug configuration in s (`IsLadybug`), the one a state of a diagram code cuts out; the right pair is that of `LadybugMatched`. -/
def IsLadybugMatching (D : Diagram.PD) (s : D.State) (a b : D.Crossing)
    (e : {Z : D.Circle (Function.update s a true) //
          ∃ i : ZMod 4, Z = D.dartCircle (Function.update s a true) (a, i)} ≃
        {Z : D.Circle (Function.update s b true) //
          ∃ i : ZMod 4, Z = D.dartCircle (Function.update s b true) (b, i)}) : Prop :=
  IsLadybug D s a b ∧ ∀ Z, LadybugMatched D s a b Z.1 (e Z).1

end KhovanovB
