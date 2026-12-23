/-
The code of a plane diagram is planar.
-/
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.Raw.Marking

/-!
# The code of a plane diagram is planar

If an oriented code `(P, o)` is read off a plane diagram (`Diagram.PD.Presents`), then `P`
satisfies Euler's formula for the sphere: `P.IsPlanar`.  Hence every code that is a diagram of a
link in `ℝ³` or in the 3-sphere is planar.

## Main definitions

* `Diagram.PD.Orientation.sgn`: the sign of a dart, `1` where the strand leaves its crossing.
* `Diagram.PD.Orientation.toRaw`: the orientation of the raw code of a diagram code.

## Main results

* `Diagram.PD.IsMarking.toRaw`: a marking of a code is a marking of its raw code
* `Diagram.PD.IsMarking.isPlanar`
* `Diagram.PD.Presents.isPlanar`
* `Diagram.PD.IsDiagramOf.isPlanar`
* `Diagram.PD.IsDiagramOfSphere.isPlanar`

The plane diagram, seen in the complex plane, is a drawing of the raw code in the sense of
`Diagram.RawPD.ComplexDrawing`, and raw codes with a drawing are planar
(`Diagram.RawPD.IsMarking.isPlanar`): the winding numbers of the flows on the code about the
points of the faces are face potentials.  The Jordan curve theorem is not used.
-/

open Set

open scoped Manifold ContDiff

namespace Diagram

namespace PD

/-- The sign of a dart in an orientation: `1` if the strand leaves the crossing at the dart, `-1`
if it arrives there. -/
def Orientation.sgn {P : PD} (o : P.Orientation) (d : P.Dart) : ℝ :=
  if o.out d = true then 1 else -1

theorem Orientation.sgn_of_out {P : PD} (o : P.Orientation) {d : P.Dart} (h : o.out d = true) :
    o.sgn d = 1 := if_pos h

theorem Orientation.sgn_of_not_out {P : PD} (o : P.Orientation) {d : P.Dart}
    (h : ¬ o.out d = true) : o.sgn d = -1 := if_neg h

/-- The orientation of the raw code of a diagram code: the same directions. -/
def Orientation.toRaw {P : PD} (o : P.Orientation) : P.toRaw.Orientation :=
  ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩

/-- The signs of the darts of the raw code are the signs of the darts of the code. -/
theorem Orientation.sgn_toRaw {P : PD} (o : P.Orientation) (d : P.Dart) :
    o.toRaw.sgn d = o.sgn d :=
  rfl

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- A marking of the darts of a code on a plane diagram is a marking of the darts of its raw
code. -/
theorem IsMarking.toRaw (h : P.IsMarking o D comp par) : P.toRaw.IsMarking o.toRaw D comp par :=
  h

/-- **The code of a plane diagram is planar**: a marking of the darts of a code on a plane diagram
makes the diagram a drawing of the code in the complex plane. -/
theorem IsMarking.isPlanar (h : P.IsMarking o D comp par) : P.IsPlanar := by
  have h1 : P.toRaw.numFaces = P.toRaw.numCrossings + 2 * P.toRaw.numPieces := h.toRaw.isPlanar
  rw [P.numFaces_toRaw, P.numPieces_toRaw] at h1
  exact h1

/-- **The code of a plane diagram is planar.** -/
theorem Presents.isPlanar (h : P.Presents o D) : P.IsPlanar := by
  obtain ⟨comp, par, hm⟩ := h
  exact hm.isPlanar

/-- A code that is a diagram of a link in `ℝ³` is planar. -/
theorem IsDiagramOf.isPlanar
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (h : P.IsDiagramOf o L) : P.IsPlanar := by
  obtain ⟨D, hD, -⟩ := h
  exact hD.isPlanar

/-- A code that is a diagram of a link in the 3-sphere is planar. -/
theorem IsDiagramOfSphere.isPlanar
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o K) : P.IsPlanar := by
  obtain ⟨L, -, hL⟩ := h
  exact hL.isPlanar

end PD

end Diagram
