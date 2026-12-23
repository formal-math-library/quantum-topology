import Canon.Diagram.Basic
import Canon.Complexity.Encoding

/-!
# Oriented link diagrams as words of crossing records

A planar-diagram code writes an oriented link diagram crossing by crossing: each crossing has a
record made of the labels of its four edges, read counterclockwise from the edge along which the
under strand enters, and of its sign; a last entry counts the components without crossings.  This
file writes the diagrams `Diagram.PD` in that form, as words over Mathlib's machine alphabet
`Computability.Γ'`.

* `Diagram.PD.recordCode D o`: the word of the oriented diagram `(D, o)`: the number of
  crossings, the records of the crossings, and one numeral for each component without crossings.

The word is that of the code of the diagram: it determines the oriented diagram up to the
place from which the four ends of each crossing are numbered and up to the directions of the
components without crossings.  Its length is bounded by a polynomial in the number of crossings
plus the number of components; see `Canon/Diagram/RecordCode/Sanity.lean`.
-/

namespace Diagram

namespace PD

open Computability

/-- The dart at which the under strand enters the crossing `c` of an oriented diagram: of the two
darts of the under strand at `c`, the one at which the strand does not leave. -/
def underIn (D : PD) (o : D.Orientation) (c : D.Crossing) : D.Dart :=
  if o.out (c, if D.oddOver c then 0 else 1) then (c, if D.oddOver c then 2 else 3)
  else (c, if D.oddOver c then 0 else 1)

/-- The end at which the edge at the dart `d` of an oriented diagram leaves a crossing: `d`
itself or the dart at the other end. -/
def leavingEnd (D : PD) (o : D.Orientation) (d : D.Dart) : D.Dart :=
  if o.out d then d else D.edge d

/-- The label of the edge at the dart `d` of an oriented diagram with `n` crossings, one of the
numbers `1, …, 2 n`: an edge that leaves the crossing number `c`, counted from `0`, is labelled
`2 c + 1` if it leaves along the under strand and `2 c + 2` if it leaves along the over strand. -/
def edgeLabel (D : PD) (o : D.Orientation) (d : D.Dart) : ℕ :=
  2 * (D.leavingEnd o d).1.val + if D.isOver (D.leavingEnd o d) then 2 else 1

/-- The record of the crossing `c` of an oriented diagram: the labels of the edges at its four
darts, counterclockwise from the dart at which the under strand enters, followed by `1` if the
crossing is positive and by `0` if it is negative. -/
def recordList (D : PD) (o : D.Orientation) (c : D.Crossing) : List ℕ :=
  [D.edgeLabel o (D.underIn o c), D.edgeLabel o (D.rot (D.underIn o c)),
    D.edgeLabel o (D.opp (D.underIn o c)), D.edgeLabel o (D.rot (D.opp (D.underIn o c))),
    if D.sign o c = 1 then 1 else 0]

/-- The word that writes an oriented link diagram, crossing by crossing, as the input of a
computation: the word of the planar-diagram code `(X, f)` that the diagram realises when the edge
that leaves the crossing number `c`, counted from `0`, along the under strand is named `2 c + 1`,
and along the over strand `2 c + 2`.  It is made of the binary numerals, each followed by a comma,
of the number `n` of crossings; then of the record of each crossing in turn, which is made of the
labels, among `1, …, 2 n`, of the four edges at the crossing, read counterclockwise from the edge
along which the under strand enters, and of the sign of the crossing, `1` for a positive and `0` for
a negative crossing; then of one `0` for each of the `f` components without crossings.  A diagram
with `n` crossings and no other component is written with `O(n log n)` symbols.  The word determines
the oriented diagram up to the place from which the four ends of each crossing are numbered and up
to the directions of the components without crossings, which it does not hold: it is an injective
code of the oriented diagrams in which every crossing is numbered from the end at which the under
strand enters and these components carry one fixed direction.

See more: burton-homfly-pt-fpt p.2
See more: standard textbooks
Convention: an input diagram is written as the string encoding of a PD code it realises, the one whose edge leaving crossing c (from 0) is 2c+1 under, 2c+2 over (codes at large: Khovanov.PDCode.encoding); sign 1/0 for +1/−1; binary numerals; f, of unfixed numeral, in unary, so the length bounds n + f. -/
def recordCode (D : PD) (o : D.Orientation) : List Γ' :=
  Complexity.natListCode (D.numCrossings ::
    ((List.finRange D.numCrossings).flatMap (D.recordList o) ++ List.replicate D.loops 0))

end PD

end Diagram
