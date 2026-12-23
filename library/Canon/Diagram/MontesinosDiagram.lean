/-
Reduced and admissible Montesinos diagrams.
-/
import Canon.Diagram.TangleSum

/-!
# Reduced and admissible Montesinos diagrams

An alternating diagram of the rational tangle of slope `q` comes from a continued fraction of `q`
whose entries all have the sign of `q`: an entry `a` gives a band of `|a|` crossings, the bands
being horizontal and vertical in turn from the outside inwards.  All crossings of a band are on one
side of what is inside the band: at its left or at its right if the band is horizontal, on top or at
the bottom if it is vertical.  A reduced Montesinos diagram is a cyclic sum of such diagrams, with
any choice of the sides.  It is admissible if the sides are the prescribed ones in the tangles whose
slope has absolute value below `1`; nothing is asked of the other tangles.

## Main definitions

* `FurtherTheory.IsReducedMontesinos P r`: the code `P` is a reduced Montesinos diagram with tangles
  of slopes `r`.
* `FurtherTheory.IsAdmissibleMontesinos P r`: it is moreover admissible.
-/

namespace Diagram

/-- A crossing added on the left of a tangle diagram: the two left ends are twisted once about
each other.  The darts of the new crossing sit at its corners as in `Diagram.hTwist`, and the
overcrossing strand has positive slope if `pos` is true. -/
def leftTwist (pos : Bool) (T : TangleB.PD 2 2) : TangleB.PD 2 2 :=
  addCrossing T (fun i => 3 - i) (by decide) (by decide) endSW endNW 1 0 pos
    (isPlanar_detach_detach_extendEdge T.edge_edge T.edge_ne T.planar (by decide) (by decide)
      hasFacePotentials_three_sub (by decide) (by decide) (rotPerm_ends _).2.2.1 (by decide))

/-- A crossing added at the bottom of a tangle diagram: the two bottom ends are twisted once
about each other.  The darts of the new crossing sit at its corners as in `Diagram.vTwist`, and
the overcrossing strand has positive slope if `pos` is true. -/
def bottomTwist (pos : Bool) (T : TangleB.PD 2 2) : TangleB.PD 2 2 :=
  addCrossing T (fun i => 1 - i) (by decide) (by decide) endSE endSW 2 1 pos
    (isPlanar_detach_detach_extendEdge T.edge_edge T.edge_ne T.planar (by decide) (by decide)
      hasFacePotentials_one_sub (by decide) (by decide) (rotPerm_ends _).2.1 (by decide))

end Diagram

namespace FurtherTheory

open Diagram

/-- The tangle diagram of a list of bands, read from the outermost band inwards.  The flag tells
whether the first band is horizontal.  A band `(a, s)` has `|a|` crossings, in which the
overcrossing strand has slope of the sign of `a`.  They are all at the right of what is inside the
band, or on top of it, if `s` is true, and all at the left, or at the bottom, if `s` is false. -/
def bandTangle : Bool → List (ℤ × Bool) → TangleB.PD 2 2
  | true, [] => inftyTangle
  | false, [] => zeroTangle
  | true, (a, s) :: l =>
    ((if s then hTwist else leftTwist) (decide (0 < a)))^[a.natAbs] (bandTangle false l)
  | false, (a, s) :: l =>
    ((if s then vTwist else bottomTwist) (decide (0 < a)))^[a.natAbs] (bandTangle true l)

/-- The numbers of crossings of the bands `l` are the entries of a constant-sign continued fraction
of `q`: they have the sign of `q`, and only the outermost one may be zero. -/
def IsConstantSign (q : ℚ) (l : List (ℤ × Bool)) : Prop :=
  (∀ b ∈ l.tail, b.1 ≠ 0) ∧ (∀ b ∈ l, b.1 ≠ 0 → (0 < b.1 ↔ 0 < q)) ∧
    ((fraction (l.map Prod.fst)).1 : ℚ) = q * (fraction (l.map Prod.fst)).2

/-- The code `P` is, up to relabelling, the cyclic sum of tangle diagrams whose bands are in the
relation `R` to the slopes `r`: the numerator closure of their row. -/
def IsCyclicSum (R : ℚ → List (ℤ × Bool) → Prop) (P : PD) (r : List ℚ) : Prop :=
  ∃ bs, List.Forall₂ R r bs ∧
    (numerator ((bs.map (bandTangle true)).foldr tangleSum zeroTangle)).Iso P

/-- The code `P` is a **reduced Montesinos diagram** with tangles of slopes `r`, in their cyclic
order: there are at least three slopes, none an integer, which all have the same sign or all
have absolute value below `1`, and `P` is the cyclic sum of diagrams of these tangles each of which
comes from a constant-sign continued fraction of its slope.  The side on which the crossings of a
band lie is free, but it is the same for all crossings of the band: if a vertical band is divided,
the theorem on guts can fail
(`FurtherTheory.complexDiscNumber_dividedBand`).  The diagram is
alternating exactly when all slopes have one sign
(`FurtherTheory.IsReducedMontesinos.isAlternating_iff`).  It is a diagram of exactly the Montesinos
link with slopes `r`, whichever sides are chosen
(`FurtherTheory.IsReducedMontesinos.exists_isDiagramOfSphere_iff`), and every Montesinos link made
of at least three tangles has such a diagram (`FurtherTheory.exists_isReducedMontesinos_iff`).

See more: fkp-guts-surfaces-colored p.118 ; fkp-guts-surfaces-colored p.117
Convention: all crossings of a band are on one side, as p.118 lets one choose; it does not exclude divided bands in so many words, but for divided vertical ones and slopes above `1`, if read as allowing them, the wider claim on guts, as we formalise it, has a counterexample in Lean. A positive slope gives overcrossing strands of positive slope: two positive tangles give A-adequacy. Slopes are in ℚ less ℤ, as on p.117; the closure is the numerator closure of the row from left to right and a relabelling is `Diagram.PD.Iso`. -/
structure IsReducedMontesinos (P : PD) (r : List ℚ) : Prop where
  /-- There are at least three tangles. -/
  three_le_length : 3 ≤ r.length
  /-- No slope is an integer. -/
  den_ne_one : ∀ q ∈ r, q.den ≠ 1
  /-- The slopes have one sign, or they have absolute value below `1`. -/
  slopes : (∀ q ∈ r, 0 < q) ∨ (∀ q ∈ r, q < 0) ∨ ∀ q ∈ r, |q| < 1
  /-- The diagram is a cyclic sum of diagrams of constant-sign continued fractions. -/
  isCyclicSum : IsCyclicSum IsConstantSign P r

/-- The crossings of the vertical bands are on top, and those of the horizontal bands are at the
right if `right` is true and at the left if it is false.  The flag tells whether the first band is
horizontal. -/
def HasAdmissibleSides (right : Bool) : Bool → List (ℤ × Bool) → Prop
  | _, [] => True
  | true, b :: l => b.2 = right ∧ HasAdmissibleSides right false l
  | false, b :: l => b.2 = true ∧ HasAdmissibleSides right true l

/-- The code `P` is a **reduced admissible Montesinos diagram** with tangles of slopes `r`: a
reduced Montesinos diagram in which every tangle of slope `q` with `|q| < 1` has the crossings of
its vertical bands on top and those of its horizontal bands at the right if `q > 0`, at the left if
`q < 0`.  In the tangles of slope of absolute value above `1` the sides are free.  A vertical band
with crossings on top and at the bottom is never allowed: with one the diagram may need a complex
disc, which the theorem on guts excludes (`FurtherTheory.complexDiscNumber_dividedBand`).  Every
reduced Montesinos diagram can be made admissible, and the new diagram is one of the same links
(`FurtherTheory.IsReducedMontesinos.exists_isAdmissibleMontesinos`).

Convention: right for `q > 0`, as the displayed definition has it; the text of p.118 calls the crossing of the figure of 3/5 left. As in all reduced diagrams here a band has its crossings on one side; for divided vertical bands and slopes above `1`, not excluded in so many words, the wider claim on guts, as we read and formalise it, fails in Lean. 

If all slopes have absolute value below `1`, such a diagram is twist reduced
(`FurtherTheory.IsReducedMontesinos.isTwistReduced`).  Read as a claim about every such
diagram, it can fail with two slopes above `1`
(`FurtherTheory.exists_isAdmissibleMontesinos_not_isTwistReduced`): then crossings of the outer
horizontal bands of two tangles are twist equivalent also if other crossings lie between them.

See more: fkp-guts-surfaces-colored p.119 -/
structure IsAdmissibleMontesinos (P : PD) (r : List ℚ) : Prop extends
    IsReducedMontesinos P r where
  /-- It is the cyclic sum of diagrams with the prescribed sides. -/
  hasAdmissibleSides : IsCyclicSum (fun q l => IsConstantSign q l ∧
    (|q| < 1 → HasAdmissibleSides (decide (0 < q)) true l)) P r

end FurtherTheory
