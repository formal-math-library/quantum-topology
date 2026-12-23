/-
The Conway knot and the Kinoshita–Terasaka knot.
-/
import Canon.Diagram.Presents

/-!
# The Conway knot and the Kinoshita–Terasaka knot

The Conway knot `11n34` and the Kinoshita–Terasaka knot `11n42` are the two knots with eleven
crossings and trivial Alexander polynomial.  Each is given here by a diagram with eleven
crossings.  The two diagrams differ by a mutation: a disc that holds five crossings, a band of
two and a band of three, is turned over.

A diagram is written as a table: its `c`-th row lists, for the four darts `0, 1, 2, 3` of the
crossing `c` counterclockwise, the darts at the other ends of their arcs.  At every crossing the
strand through the darts `1` and `3` is the upper one.

## Main definitions

* `Knot.conwayKnotDiagram`, `Knot.kinoshitaTerasakaDiagram`: the two diagrams.
* `Knot.IsConwayKnot K`: the knot `K` of the 3-sphere is the Conway knot.
* `Knot.IsKinoshitaTerasakaKnot K`: the knot `K` of the 3-sphere is the Kinoshita–Terasaka knot.
-/

open scoped Manifold

namespace Knot

/-- The table of the arcs of `Knot.conwayKnotDiagram`. -/
def conwayKnotArcs : Fin 11 → Fin 4 → Fin 11 × ZMod 4 :=
  ![![(2, 3), (2, 2), (3, 1), (3, 0)], ![(3, 3), (9, 3), (6, 3), (6, 2)],
    ![(6, 1), (8, 3), (0, 1), (0, 0)], ![(0, 3), (0, 2), (4, 0), (1, 0)],
    ![(3, 2), (8, 2), (10, 1), (9, 0)], ![(10, 3), (8, 0), (6, 0), (7, 2)],
    ![(5, 2), (2, 0), (1, 3), (1, 2)], ![(9, 1), (10, 0), (5, 3), (9, 2)],
    ![(5, 1), (10, 2), (4, 1), (2, 1)], ![(4, 3), (7, 0), (7, 3), (1, 1)],
    ![(7, 1), (4, 2), (8, 1), (5, 0)]]

/-- The table of the arcs of `Knot.kinoshitaTerasakaDiagram`. -/
def kinoshitaTerasakaArcs : Fin 11 → Fin 4 → Fin 11 × ZMod 4 :=
  ![![(5, 1), (5, 0), (1, 0), (4, 2)], ![(0, 2), (8, 2), (10, 1), (9, 0)],
    ![(10, 3), (8, 0), (3, 0), (7, 2)], ![(2, 2), (5, 2), (6, 1), (6, 0)],
    ![(6, 3), (6, 2), (0, 3), (9, 3)], ![(0, 1), (0, 0), (3, 1), (8, 3)],
    ![(3, 3), (3, 2), (4, 1), (4, 0)], ![(9, 1), (10, 0), (2, 3), (9, 2)],
    ![(2, 1), (10, 2), (1, 1), (5, 3)], ![(1, 3), (7, 0), (7, 3), (4, 3)],
    ![(7, 1), (1, 2), (8, 1), (2, 0)]]

/-- The diagram of the Conway knot with eleven crossings: six positions of the basic polyhedron
`6*`, four filled by single crossings, one by a band of two crossings and one by two bands of
two and of three crossings.  Read from the crossing `0` along the knot it is
`X[1,6,2,7] X[3,13,4,12] X[5,22,6,1] X[7,2,8,3] X[8,17,9,18] X[10,16,11,15] X[11,5,12,4]
X[14,20,15,19] X[16,21,17,22] X[18,14,19,13] X[20,9,21,10]`. -/
def conwayKnotDiagram : Diagram.PD :=
  haveI : Fact (Diagram.IsPlanarPairing fun d : Fin 11 × ZMod 4 => conwayKnotArcs d.1 d.2) :=
    ⟨by decide +kernel⟩
  ⟨11, fun d => conwayKnotArcs d.1 d.2, by decide +kernel, by decide +kernel,
    Diagram.PD.overOfOdd fun _ => true, Diagram.PD.overOfOdd_rot _, 0⟩

/-- The diagram of the Kinoshita–Terasaka knot with eleven crossings: the diagram of the Conway
knot with the position that holds the bands of two and of three crossings turned over, which puts
the two bands in the other order.  Read from the crossing `0` along the knot it is
`X[1,9,2,8] X[2,17,3,18] X[4,16,5,15] X[5,10,6,11] X[7,12,8,13] X[9,1,10,22] X[11,6,12,7]
X[14,20,15,19] X[16,21,17,22] X[18,14,19,13] X[20,3,21,4]`. -/
def kinoshitaTerasakaDiagram : Diagram.PD :=
  haveI : Fact
      (Diagram.IsPlanarPairing fun d : Fin 11 × ZMod 4 => kinoshitaTerasakaArcs d.1 d.2) :=
    ⟨by decide +kernel⟩
  ⟨11, fun d => kinoshitaTerasakaArcs d.1 d.2, by decide +kernel, by decide +kernel,
    Diagram.PD.overOfOdd fun _ => true, Diagram.PD.overOfOdd_rot _, 0⟩

/-- The knot `K` of the 3-sphere is the **Conway knot**, the knot `11n34` of the knot tables: the
diagram `Knot.conwayKnotDiagram`, with one of its two directions, is a diagram of `K`.  It has
eleven crossings and Alexander polynomial `1`, and it is a mutant of the Kinoshita–Terasaka knot
`11n42`.

See more: beke-hayden-tour-dimension-four p.24
See more: piccirillo-conway-knot-not p.2
Convention: one of the two mirror images is meant, the one with Jones polynomial `-t⁴ + 2t³ - 2t² + 2t + t⁻² - 2t⁻³ + 2t⁻⁴ - 2t⁻⁵ + t⁻⁶`, `t + t³ - t⁴` being the right-handed trefoil's, as for `11n42`; the other is `Knot.Link.sphereMirror`; the direction of the knot is not part of the notion. -/
def IsConwayKnot (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∃ o : conwayKnotDiagram.Orientation, conwayKnotDiagram.IsDiagramOfSphere o K

/-- The knot `K` of the 3-sphere is the **Kinoshita–Terasaka knot**, the knot `11n42` of the knot
tables: the diagram `Knot.kinoshitaTerasakaDiagram`, with one of its two directions, is a diagram
of `K`.  It has eleven crossings and Alexander polynomial `1`.

See more: piccirillo-conway-knot-not p.2
Convention: of the two mirror images the one obtained from the Conway knot of `Knot.IsConwayKnot` by a mutation is meant, with the same Jones polynomial; the other is `Knot.Link.sphereMirror`; the direction of the knot is not part of the notion. -/
def IsKinoshitaTerasakaKnot
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  ∃ o : kinoshitaTerasakaDiagram.Orientation, kinoshitaTerasakaDiagram.IsDiagramOfSphere o K

end Knot
