/-
The exchange of passages at a triangular face keeps a link diagram on the sphere.
-/
import Canon.Lemmas.Diagram.TriangleFlipRaw
import Canon.Lemmas.Diagram.StrandCount

/-!
# Carrying the arcs across a triangle keeps the diagram on the sphere

The arcs of a diagram code can be carried along by a permutation `ρ` of the darts
(`Diagram.PD.conjEdge`) when this keeps Euler's formula for the sphere (`Diagram.PD.ConjPlanar`).
This file proves the condition for the exchange of passages at a triangular face
(`Diagram.PD.trianglePerm`), which is the third Reidemeister move on the arcs.

## Main results

* `Diagram.PD.conjPlanar_trianglePerm`: the exchange of passages at a triangular face with its
  corners at three different crossings keeps the diagram on the sphere.
* `Diagram.PD.conjEdge_trianglePerm_edge`: the arcs of the diagram after the exchange.
-/

namespace Diagram

namespace PD

variable {D : PD} {a b c : D.Dart}

/-- The exchange of passages at a triangular face with its corners `a`, `b`, `c` at three
different crossings keeps the diagram on the sphere: the arcs carried along by it satisfy Euler's
formula. -/
theorem conjPlanar_trianglePerm (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a) :
    D.ConjPlanar (D.trianglePerm a b c) :=
  faceCount_eq_of_flows _ _
    (fun _ h => D.edge_ne _ ((D.trianglePerm a b c).eq_symm_apply.mpr h))
    (D.isPlanar.flows_coboundaries_of_flip hab hbc hac h₁ h₂ h₃)

/-- The arcs of a diagram after the exchange of passages at a triangular face with its corners
`a`, `b`, `c` at three different crossings. -/
theorem conjEdge_trianglePerm_edge (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a)
    (d : D.Dart) :
    (D.conjEdge (D.trianglePerm a b c)).edge d =
      D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d)) :=
  D.conjEdge_edge (conjPlanar_trianglePerm hab hbc hac h₁ h₂ h₃) d

end PD

end Diagram
