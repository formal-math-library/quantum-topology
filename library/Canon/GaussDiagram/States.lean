/-
States of a Gauss diagram and the curves obtained by doubling its chords.
-/
import Canon.GaussDiagram.Reidemeister
import Canon.Diagram.Basic

/-!
# States of a Gauss diagram

A state of a Gauss diagram gives each arrow one of the values `1` and `-1`.  A state tells how to
double every chord of the diagram, which turns the circles into a collection of closed curves;
their number and the signed count of the arrows on which the state agrees with the sign are the
two quantities of the state sum for the Jones polynomial on Gauss diagrams.

## Main definitions

* `GaussDiagramB.State`: the states of a Gauss diagram.
* `GaussDiagramB.stateWeight`: the sum of the products of the values of the state with the signs.
* `GaussDiagramB.stateCircles`: the number of closed curves after all chords are doubled.

The helper `GaussDiagramB.arcPerm` joins the two sides of consecutive arrow ends along the
circles, and `GaussDiagramB.doublePerm` joins sides across the doubled chords.
-/

namespace GaussDiagramB

variable {n : ℕ}

/-- A state of a Gauss diagram: a function from its arrows to the two values `1` and `-1`.

See more: cdm-vassiliev-book p.405 -/
abbrev State (D : GaussDiagramB n) : Type := Fin D.arrows → ℤˣ

/-- The integer attached to a state `s`: the sum over all arrows of the value of `s` times the
sign of the arrow, that is the number of arrows on which the state agrees with the sign minus the
number of those on which it differs.

See more: cdm-vassiliev-book p.406 -/
def stateWeight (D : GaussDiagramB n) (s : D.State) : ℤ :=
  ∑ c, (s c : ℤ) * (D.sign c : ℤ)

/-- The arcs of the circles between consecutive arrow ends.  A pair `(e, b)` is a side of the
arrow end `e`: the point of the circle just before `e` for `b = false`, just after `e` for
`b = true`.  The arc that leaves an end arrives at the next end of the circle, and the
permutation exchanges the two sides that such an arc joins. -/
def arcPerm (D : GaussDiagramB n) : Equiv.Perm ((Fin D.arrows × Bool) × Bool) where
  toFun x := if x.2 then (D.next x.1, false) else (D.next.symm x.1, true)
  invFun x := if x.2 then (D.next x.1, false) else (D.next.symm x.1, true)
  left_inv x := by
    obtain ⟨e, b⟩ := x
    cases b <;> simp
  right_inv x := by
    obtain ⟨e, b⟩ := x
    cases b <;> simp

/-- The doubling of the chords prescribed by a state `s`.  The chord of an arrow is replaced by
two parallel strands, each joining a side of one end of the arrow to a side of the other end.
If `s` is `1` on the arrow, the side before each end is joined to the side after the other end,
so that the strands continue the circles in their direction; otherwise the two sides before the
ends are joined to each other, and so are the two sides after the ends.  The permutation
exchanges the two sides that a strand joins. -/
def doublePerm (D : GaussDiagramB n) (s : D.State) :
    Equiv.Perm ((Fin D.arrows × Bool) × Bool) where
  toFun x := ((x.1.1, !x.1.2), if s x.1.1 = 1 then !x.2 else x.2)
  invFun x := ((x.1.1, !x.1.2), if s x.1.1 = 1 then !x.2 else x.2)
  left_inv x := by
    obtain ⟨⟨c, b⟩, b'⟩ := x
    by_cases h : s c = 1 <;> simp [h]
  right_inv x := by
    obtain ⟨⟨c, b⟩, b'⟩ := x
    by_cases h : s c = 1 <;> simp [h]

/-- The number of closed curves obtained from a Gauss diagram by doubling all its chords as a
state `s` prescribes.  Each chord is replaced by two parallel strands and the circles are cut at
its two ends.  Where `s` is `1` the strands join the arcs so that the direction of the circles
is respected, as in the smoothing of a crossing that follows the orientation; doubling in this
way a single chord with both ends on one circle splits that circle into two.  Where `s` is `-1`
the strands join the two arriving arcs to each other and the two departing arcs to each other.
Following alternately an arc and a strand runs along a closed curve; each curve is run along in
its two directions, and the circles without arrow ends are counted as they are.

See more: cdm-vassiliev-book p.406
Convention: the source gives the two ways of doubling by pictures; the value `1` of the state is read as the doubling that respects the orientation, which reproduces the table of the source for the left trefoil. -/
def stateCircles (D : GaussDiagramB n) (s : D.State) : ℕ :=
  Diagram.numCycles (D.doublePerm s * D.arcPerm) / 2 +
    (Finset.univ.filter fun i => (D.circle i).length = 0).card

end GaussDiagramB
