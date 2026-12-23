/-
The state sum of a diagram whose components are replaced by bands of coloured strands.
-/
import Canon.Lemmas.ColoredJones.Tail.BandKernel
import Canon.Lemmas.Diagram.Component

/-!
# The band sum of a diagram

Let every component of an oriented diagram carry a band of coloured parallel strands.  A state
gives every arc, named by the dart at its tail, a state of the band of its component; its weight
is the product of the band kernels of the crossings and of `η` to the turning of each arc times
the charge of its state.  The components without crossings give the values of their strands.

## Main definitions

* `Diagram.PD.outUnder`, `Diagram.PD.outOver`, `Diagram.PD.inUnder`, `Diagram.PD.inOver`: the
  tails of the four arcs at a crossing.
* `Diagram.PD.bandWeight`, `Diagram.PD.bandSum`: the weight of a state and the state sum.
-/

open Finset PowerSeries

namespace Diagram

namespace PD

variable (D : PD) (o : D.Orientation)

/-- The dart at which the strand with the given label leaves a crossing. -/
def outDart (over : Bool) (c : D.Crossing) : D.Dart :=
  let d : D.Dart := if D.isOver (c, 0) = over then (c, 0) else (c, 1)
  if o.out d = true then d else D.opp d

/-- The dart at which the under strand leaves a crossing. -/
def outUnder (c : D.Crossing) : D.Dart := D.outDart o false c

/-- The dart at which the over strand leaves a crossing. -/
def outOver (c : D.Crossing) : D.Dart := D.outDart o true c

/-- The tail of the arc that arrives on the under strand of a crossing. -/
def inUnder (c : D.Crossing) : D.Dart := D.edge (D.opp (D.outUnder o c))

/-- The tail of the arc that arrives on the over strand of a crossing. -/
def inOver (c : D.Crossing) : D.Dart := D.edge (D.opp (D.outOver o c))

/-- The kind of a crossing: whether the over strand leaves a quarter turn counterclockwise after
the under strand. -/
def crossingKind (c : D.Crossing) : Bool :=
  decide (D.outOver o c = D.rot (D.outUnder o c))

/-- An outgoing dart at a crossing is outgoing. -/
theorem out_outDart (over : Bool) (c : D.Crossing) : o.out (D.outDart o over c) = true := by
  unfold outDart
  dsimp only
  split_ifs with h1 h2 h2
  all_goals first | assumption | (rw [o.out_opp]; simp_all)

/-- The tail of the arc entering below is outgoing. -/
theorem out_inUnder (c : D.Crossing) : o.out (D.inUnder o c) = true := by
  rw [inUnder, o.out_edge, o.out_opp, outUnder, out_outDart]; rfl

/-- The tail of the arc entering above is outgoing. -/
theorem out_inOver (c : D.Crossing) : o.out (D.inOver o c) = true := by
  rw [inOver, o.out_edge, o.out_opp, outOver, out_outDart]; rfl

/-- The arcs below at a crossing are on one component. -/
theorem componentOf_inUnder (c : D.Crossing) :
    D.componentOf (D.inUnder o c) = D.componentOf (D.outUnder o c) := by
  rw [inUnder, componentOf_edge, componentOf_opp]

/-- The arcs above at a crossing are on one component. -/
theorem componentOf_inOver (c : D.Crossing) :
    D.componentOf (D.inOver o c) = D.componentOf (D.outOver o c) := by
  rw [inOver, componentOf_edge, componentOf_opp]

/-- The tails of the arcs of a component. -/
abbrev ComponentArc (i : D.Component) : Type :=
  {d : D.Dart // o.out d = true ∧ D.componentOf d = i}

/-- A state of a diagram with bands: a state of its band for every arc of every component. -/
abbrev BandAssignment (L : D.Component → List ℕ) : Type :=
  (i : D.Component) → D.ComponentArc o i → BandState (L i)

variable {R : Type*} [CommRing R] (η A : Rˣ) (φ : PowerSeries ℤ →+* R)

/-- The weight of one crossing, between two assignments: the arriving and the leaving one. -/
noncomputable def bandCrossing (L : D.Component → List ℕ) (s t : D.BandAssignment o L)
    (c : D.Crossing) : R :=
  bandKernel η A φ (D.crossingKind o c) (L (D.componentOf (D.outUnder o c)))
    (L (D.componentOf (D.outOver o c)))
    (s _ ⟨D.inUnder o c, D.out_inUnder o c, D.componentOf_inUnder o c⟩)
    (s _ ⟨D.inOver o c, D.out_inOver o c, D.componentOf_inOver o c⟩)
    (t _ ⟨D.outUnder o c, D.out_outDart o false c, rfl⟩)
    (t _ ⟨D.outOver o c, D.out_outDart o true c, rfl⟩)

/-- The factor of the turning of the arcs in a state. -/
def bandTurn (τ : D.Dart → ℤ) (L : D.Component → List ℕ) (s : D.BandAssignment o L) : R :=
  ∏ i, ∏ e : D.ComponentArc o i, ((η ^ (τ e.1 * bandCharge (L i) (s i e)) : Rˣ) : R)

/-- The weight of a state. -/
noncomputable def bandWeight (τ : D.Dart → ℤ) (L : D.Component → List ℕ)
    (s : D.BandAssignment o L) : R :=
  D.bandTurn o η τ L s * ∏ c, D.bandCrossing o η A φ L s s c

/-- **The band sum**: the sum of the weights of the states, times the values of the strands of
the components without crossings. -/
noncomputable def bandSum (τ : D.Dart → ℤ) (L : D.Component → List ℕ) : R :=
  (∑ s : D.BandAssignment o L, D.bandWeight o η A φ τ L s) *
    ∏ k : Fin D.loops, ((L (D.loopComponent k)).map (loopWeight η)).prod

end PD

end Diagram
