/-
Every planar code has a drawing by straight segments in the plane.
-/
import Canon.Lemmas.Diagram.Raw.Examples
import Canon.Lemmas.Diagram.Realization.Moves
import Canon.Lemmas.Diagram.Realization.Straight

/-!
# Planar codes can be drawn

A code whose arcs satisfy Euler's formula for the sphere has a drawing by straight segments in
the plane (`Diagram.PD.IsDrawing`).  The integer flows on such arcs have face potentials
(`Diagram.exists_flow_potential`); with them the code is taken apart from the outside, one
crossing or one arc at a time (`Diagram.Realization.sweepable_univ`); each step is drawn as one
or two layers between consecutive integer levels
(`Diagram.Realization.exists_isStateDrawing_univ`), and such a layered drawing is a drawing by
straight segments (`Diagram.Realization.IsStateDrawing.isDrawing`).

* `Diagram.PD.exists_isDrawing_of_faceCount`: the drawing, from Euler's count of the faces.
* `Diagram.PD.IsPlanar.exists_isDrawing`: the drawing of a planar code.
-/

namespace Diagram

namespace PD

/-- A code whose arcs satisfy Euler's formula for the sphere has a drawing by straight segments
in the plane. -/
theorem exists_isDrawing_of_faceCount {D : PD}
    (hp : faceCount D.edge D.edge_edge = D.numCrossings + 2 * pieceCount D.edge) :
    ∃ path : D.Dart → List (ℝ × ℝ), D.IsDrawing path := by
  obtain ⟨H, path, corner, turn, h⟩ :=
    Realization.exists_isStateDrawing_univ (edge := D.edge) D.edge_edge D.edge_ne
      fun z hz hc => exists_flow_potential D.edge D.edge_edge D.edge_ne hp z hz hc
  exact ⟨_, Realization.IsStateDrawing.isDrawing D h⟩

/-- **Every planar code has a drawing by straight segments in the plane.** -/
theorem IsPlanar.exists_isDrawing {D : PD} (hD : D.IsPlanar) :
    ∃ path : D.Dart → List (ℝ × ℝ), D.IsDrawing path :=
  exists_isDrawing_of_faceCount hD.faceCount_eq

end PD

end Diagram
