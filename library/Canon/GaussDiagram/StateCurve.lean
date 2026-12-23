import Canon.GaussDiagram.States
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.ZMod.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The curve of a state of a Gauss diagram

Doubling every chord of a Gauss diagram cuts the circles at the arrow ends and joins the free ends
by strands, two for each chord.  The closed curve that this gives is first recorded as a graph in
which every vertex has two neighbours, on any number of circles; for a knot diagram it is drawn in
the plane, with the points on the unit circle and straight edges between them.

## Main definitions

* `GaussDiagramB.curveGraph`: the edges of the doubled curve.
* `GaussDiagramB.stateCurve`: the immersed plane curve of a state.
-/

namespace GaussDiagramB

variable {n : ℕ}

/-- The points that mark out the doubled curve of a diagram: a free end on either side of each
arrow end, a point inside each arc between consecutive arrow ends, and three points on each
circle without arrow ends. -/
abbrev CurvePoint (D : GaussDiagramB n) : Type :=
  ((Fin D.arrows × Bool) × Bool) ⊕ (Fin D.arrows × Bool) ⊕
    ({i : Fin n // (D.circle i).length = 0} × ZMod 3)

/-- One step along the curve of the state `s`.  A free end is followed along its strand to another
free end, or into the arc on which it lies; the arc that starts after the end `e` stops before
the end `D.next e`; the three points of a bare circle follow one another cyclically. -/
def curveStep (D : GaussDiagramB n) (s : D.State) : D.CurvePoint → D.CurvePoint → Prop
  | .inl x, .inl y => D.doublePerm s x = y
  | .inl x, .inr (.inl e) => x = (e, true) ∨ x = (D.next e, false)
  | .inr (.inr p), .inr (.inr q) => p.1 = q.1 ∧ q.2 = p.2 + 1
  | _, _ => False

/-- The edges of the doubled curve of the state `s`: two points are joined if one follows the
other, in either direction. -/
def curveGraph (D : GaussDiagramB n) (s : D.State) : SimpleGraph D.CurvePoint :=
  SimpleGraph.fromRel (D.curveStep s)

/-- A numbering `0, 1, …, 2a - 1` of the ends of the `a` arrows of a knot diagram in the order in
which they are met along its circle, from some point of the circle on. -/
abbrev Numbering (G : GaussDiagramB 1) : Type :=
  {e : Fin (2 * G.arrows) ≃ Fin G.arrows × Bool // G.circle 0 = ↑(List.ofFn e)}

/-- The place in the plane of a point of the curve.  The end number `j` of `a` arrows sits on the
unit circle at the angle `π j / a`, its two free ends a quarter of a step before and after it, and
the arc that follows it has its point half a step after it; a circle without arrows has its three
points at the cube roots of unity. -/
noncomputable def curvePlace (G : GaussDiagramB 1) (ρ : G.Numbering) : G.CurvePoint → ℂ
  | .inl (e, b) => (Circle.exp (Real.pi *
      (((ρ.1.symm e : ℕ) : ℝ) + if b then (1 / 4 : ℝ) else -(1 / 4)) / G.arrows) : ℂ)
  | .inr (.inl e) => (Circle.exp (Real.pi * (((ρ.1.symm e : ℕ) : ℝ) + 1 / 2) / G.arrows) : ℂ)
  | .inr (.inr p) => (Circle.exp (2 * Real.pi * ((p.2.val : ℕ) : ℝ) / 3) : ℂ)

/-- The immersed plane curve of a state `s` of the Gauss diagram of a knot, obtained by doubling
all its chords at once: short arcs of the circle about the two ends of each chord are taken away
and the four free ends are joined in pairs by two straight strands along the chord.  Where `s` is
`1` the strands join each arriving arc to the departing arc at the other end and run parallel;
where `s` is `-1` they join the two arriving arcs and the two departing arcs, and cross once.  The
curve is a closed polygonal curve: the graph gives the edges, the map gives the places of their
end points in the plane, and each edge is the straight segment between these.

See more: cdm-vassiliev-book p.405
See more: cdm-vassiliev-book p.406
See more: cdm-vassiliev-book p.405
See more: cdm-vassiliev-book p.406
Convention: the circle is drawn as a polygon inscribed in the unit circle, the arrow ends equally spaced from the first of a numbering `ρ` on, and another numbering turns the picture about the centre; the value `1` is the doubling that respects the orientation. -/
noncomputable def stateCurve (G : GaussDiagramB 1) (ρ : G.Numbering) (s : G.State) :
    SimpleGraph G.CurvePoint × (G.CurvePoint → ℂ) :=
  (G.curveGraph s, G.curvePlace ρ)

end GaussDiagramB
