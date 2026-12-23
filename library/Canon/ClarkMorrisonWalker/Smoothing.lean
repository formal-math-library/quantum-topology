/-
Disoriented crossingless smoothings, as abstract one-manifolds.
-/
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Disoriented smoothings

A disoriented circle is a circle whose orientation flips at finitely many disorientation marks,
each of which carries a fringe towards one of its two sides.  At a mark the two adjacent pieces
either both leave it, and the mark is a source, or both arrive, and it is a sink.  Cobordisms
between smoothings have abstract insides, so of a smoothing only this is recorded, not the way it
lies in the plane: a circle has a disorientation number for each of its two orientations, the one
minus the other.

## Main definitions

* `ClarkMorrisonWalker.DisorientedSmoothing`: closed disoriented one-manifolds.
* `ClarkMorrisonWalker.DisorientedSmoothing.ofCircles`, `DisorientedSmoothing.empty`,
  `DisorientedSmoothing.disjointUnion`.
-/

namespace ClarkMorrisonWalker

/-- A **disoriented smoothing**: a closed disoriented one-manifold, that is a compact one-manifold
without boundary, piecewise oriented, with a preferred normal direction, the fringe, at every
point where the orientation changes, up to homeomorphism.  Up to relabelling they are in bijection
with the closed smooth one-manifolds of this kind up to homeomorphisms that keep orientations and
fringes: `ClarkMorrisonWalker.DisorientedSmoothing.exists_equiv_disorientedCurve`.  They are the
objects of the disoriented cobordism category of links.

* `Circle` is the set of its circles without marks; any two oriented circles are homeomorphic,
  so nothing more is recorded about them.
* `Source` and `Sink` are the marks, at which the two adjacent intervals both start, or both end.
* A pair `(m, b)` is a side of the mark `m`: the side to which the fringe points if `b` is true,
  and the other side if not.  `interval` sends the side of a source to the side of a sink at
  which the interval that starts there ends.  So every interval runs from a source to a sink, and
  the circles with marks are traced out by following the intervals.

See more: clark-morrison-walker-functoriality p.8 ; clark-morrison-walker-functoriality p.11 ; clark-morrison-walker-functoriality p.15
Convention: p.8's closed case (links), up to homeomorphism: cobordisms are abstract (p.11, p.15), so the disc plays no part and Lemma 4.4's number has no sign; oriented circles without marks are all homeomorphic, so only their set is kept; sides are named by the fringe, intervals run source to sink. -/
structure DisorientedSmoothing where
  /-- The circles without marks. -/
  Circle : Type
  /-- The marks at which both adjacent intervals start. -/
  Source : Type
  /-- The marks at which both adjacent intervals end. -/
  Sink : Type
  [finite_circle : Finite Circle]
  [finite_source : Finite Source]
  [finite_sink : Finite Sink]
  /-- From the side of a source on which an interval starts, the side of a sink at which it
  ends. -/
  interval : Source × Bool ≃ Sink × Bool

namespace DisorientedSmoothing

variable (S T : DisorientedSmoothing)

instance : Finite S.Circle := S.finite_circle

instance : Finite S.Source := S.finite_source

instance : Finite S.Sink := S.finite_sink

/-- The marks of a smoothing. -/
abbrev Mark : Type := S.Source ⊕ S.Sink

/-- A smoothing made of circles without marks, one for each element of `C`. -/
def ofCircles (C : Type) [Finite C] : DisorientedSmoothing where
  Circle := C
  Source := PEmpty
  Sink := PEmpty
  interval := Equiv.refl _

/-- The empty smoothing. -/
def empty : DisorientedSmoothing := ofCircles PEmpty

/-- The disjoint union of two smoothings. -/
def disjointUnion : DisorientedSmoothing where
  Circle := S.Circle ⊕ T.Circle
  Source := S.Source ⊕ T.Source
  Sink := S.Sink ⊕ T.Sink
  interval := (Equiv.sumProdDistrib _ _ _).trans
    ((S.interval.sumCongr T.interval).trans (Equiv.sumProdDistrib _ _ _).symm)

/-- There are as many sources as sinks. -/
theorem natCard_source : Nat.card S.Source = Nat.card S.Sink := by
  have h := Nat.card_congr S.interval
  simp only [Nat.card_prod] at h
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h

end DisorientedSmoothing

end ClarkMorrisonWalker
