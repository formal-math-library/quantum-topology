/-
Diagrams of links in the 3-sphere with a marked point on a chosen component.
-/
import Canon.Diagram.Circle
import Canon.Diagram.Presents

/-!
# Link diagrams with a marked point

The reduced Khovanov homology of a link is computed from a diagram with a marked point on one of
its arcs.  With integer coefficients the result depends on the component of the link that
carries the marked point.  This file says when an oriented code with a marked arc is a diagram of
a given link in the 3-sphere whose marked point lies on a given component of the link.

## Main definitions

* `Diagram.PD.IsPointedDiagramOfSphere P o p K i`: the oriented code `(P, o)` is a diagram of the
  link `K` in the 3-sphere, and its arc `p` is an arc of the component `i` of `K`.
-/

open scoped Manifold

namespace Diagram

namespace PD

/-- The oriented code `(P, o)` with the marked arc `p` is a diagram of the link `K` in the
3-sphere with the marked point on the component `i` of `K`.  The link `K` is isotopic in the
sphere, components keeping their labels and directions, to the image under the inverse
stereographic projection of a link `L` in `ℝ³`; the code `(P, o)` is the code of the vertical
projection `D` of `L`; and `p` is an arc of the `i`-th curve of `D`.  The last condition reads: if
`p` joins two crossings, its two ends are placed on the `i`-th curve, and if `p` is a component of
the code without crossings, the `i`-th curve passes through no crossing.

The components of a code without crossings are not told apart by the code.  So each of them
counts as an arc of every curve of `D` that passes through no crossing.

See more: ozsvath-szabo-branched-double-covers p.31
See more: ozsvath-szabo-branched-double-covers p.30
Convention: the marked point is recorded by the arc of the diagram on which it lies, the distinguished component by its label among those of the link; the 3-sphere is `ℝ³` with one point added, through `Knot.stereoInv`; a link of the sphere stands for its isotopy class; `o` records the directions. -/
def IsPointedDiagramOfSphere {k : ℕ} (P : PD) (o : P.Orientation) (p : P.Edge)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) (i : Fin k) : Prop :=
  ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (D : PlaneDiagram k) (comp : P.Dart → Fin k) (par : P.Dart → ℝ),
    K.IsotopicB L.toSphere ∧ D.IsProjectionOf L ∧ P.IsMarking o D comp par ∧
      (∀ d, P.edgeOf d = p → comp d = i) ∧ ∀ l, p = Sum.inr l → ∀ t, D i t ∉ D.crossings

end PD

end Diagram
