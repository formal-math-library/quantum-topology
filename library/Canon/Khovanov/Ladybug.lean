/-
Ladybug configurations in the cube of resolutions of a diagram code, and the ladybug matching.
-/
import Canon.Diagram.Circle

/-!
# Ladybug configurations and the ladybug matching

Two crossings `a` and `b` of a diagram code that carry the `0`-smoothing in a state `s` span a
square in the cube of resolutions: its corners are `s`, the two states obtained by changing the
smoothing at one of the crossings, and the state obtained by changing both.  Changing the
smoothing at a crossing is a surgery of the smoothed picture along a short arc through the
crossing, joining the two strands of the smoothing.

* `KhovanovB.IsLadybug D s a b`: the square is a ladybug configuration, that is, the two surgery
  arcs end on one circle of `s` and their ends alternate along it.
* `KhovanovB.LadybugMatched D s a b Z₁ Z₂`: the ladybug matching, a relation between the circles
  of the two intermediate states of the square.

The matching is the one determined by the right pair of Lipshitz and Sarkar.  At a crossing with
the `0`-smoothing, leaving the surgery arc at one of its ends and turning right leads out of the
crossing through the dart that the smoothing joins to its counterclockwise neighbour; for the
`0`-smoothing these are the two darts of the undercrossing strand.
-/

namespace KhovanovB

/-- The crossings `a` and `b`, both carrying the `0`-smoothing in the state `s`, form a ladybug
configuration: all strands of the smoothing of `s` at the two crossings lie on one and the same
circle, and the ends of the surgery arc at `b` are separated on that circle by the ends of the
surgery arc at `a`.  The separation is read off after the surgery at `a`, which cuts the circle
at the ends of its arc: the two strands at `b`, one through the dart `(b, 0)` and one through the
dart `(b, 2)`, lie on different circles of the state in which the smoothing at `a` is changed.

See more: lipshitz-sarkar-khovanov-homotopy-type p.40
Convention: the configuration is the one that a state of a diagram code cuts out: its circle is the circle of s through a and b, its arcs are the surgery arcs at a and b; alternation is tested after the surgery at a. -/
def IsLadybug (D : Diagram.PD) (s : D.State) (a b : D.Crossing) : Prop :=
  a ≠ b ∧ s a = false ∧ s b = false ∧
    (∀ i j : ZMod 4, D.dartCircle s (a, i) = D.dartCircle s (b, j)) ∧
    D.dartCircle (Function.update s a true) (b, 0) ≠
      D.dartCircle (Function.update s a true) (b, 2)

instance instDecidableIsLadybug (D : Diagram.PD) (s : D.State) (a b : D.Crossing) :
    Decidable (IsLadybug D s a b) := by
  unfold IsLadybug
  infer_instance

/-- The ladybug matching at a ladybug configuration of the crossings `a` and `b` in the state
`s`, as a relation between a circle `Z₁` of the state with the smoothing at `a` changed and a
circle `Z₂` of the state with the smoothing at `b` changed: the two circles are matched when they
contain one and the same arc of the right pair.  The arcs of the right pair are the two pieces of
the circle through `a` and `b` that one enters by leaving the surgery arc at `a` at one of its
ends and turning right; such a piece leaves the crossing `a` through a dart `(a, i)` that the
smoothing of `s` joins to its counterclockwise neighbour `(a, i + 1)`, and the circle of either
intermediate state that contains the piece is the circle through that dart.

See more: lipshitz-sarkar-khovanov-homotopy-type p.41
See more: lipshitz-sarkar-khovanov-homotopy-type p.42
Convention: the right pair, in the local form of the proof of Lemma 5.8 (along an arc to Z, turn right), at the crossing a: darts run counterclockwise, so the turn leaves a through a dart joined by the smoothing to its counterclockwise neighbour; off ladybug configurations the relation is read as it stands. -/
def LadybugMatched (D : Diagram.PD) (s : D.State) (a b : D.Crossing)
    (Z₁ : D.Circle (Function.update s a true)) (Z₂ : D.Circle (Function.update s b true)) :
    Prop :=
  ∃ i : ZMod 4, D.smooth s (a, i) = (a, i + 1) ∧
    Z₁ = D.dartCircle (Function.update s a true) (a, i) ∧
    Z₂ = D.dartCircle (Function.update s b true) (a, i)

instance instDecidableLadybugMatched (D : Diagram.PD) (s : D.State) (a b : D.Crossing)
    (Z₁ : D.Circle (Function.update s a true)) (Z₂ : D.Circle (Function.update s b true)) :
    Decidable (LadybugMatched D s a b Z₁ Z₂) := by
  unfold LadybugMatched
  infer_instance

end KhovanovB
