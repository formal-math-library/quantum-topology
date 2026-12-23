/-
Codes of diagrams whose blackboard framing is a given framing.
-/
import Canon.Diagram.Blackboard
import Canon.Diagram.Component
import Canon.Diagram.Presents

/-!
# Blackboard diagrams of framed links

A code of a link diagram is a diagram of a framed link, with its blackboard framing, when some
plane diagram has this code and is the picture of a framed link isotopic to the given one.  The
components of the code are matched with the numbered components of the link.

## Main definitions

* `Diagram.PD.IsBlackboardDiagramOf`: this relation.
-/

namespace Diagram

namespace PD

/-- The oriented code `(P, o)` is a **diagram of the framed link `L` whose blackboard framing is
the framing of `L`**, and `e` tells which component of `L` each component of the code draws:
there are a framed link isotopic to `L` and a plane diagram that is its projection with the
blackboard framing and has the code `(P, o)`, and the component through a dart is sent by `e` to
the number of the component of the plane diagram on which the dart lies.  The components of the
code without crossings get the remaining numbers.

See more: cdm-vassiliev-book p.33
Convention: links are taken in `ℝ³` up to isotopy with numbered directed components; the direction of a component of the code without crossings is not compared, reversing such a component giving an isotopic framed link. -/
def IsBlackboardDiagramOf {k : ℕ} (P : PD) (o : P.Orientation)
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k) (e : P.Component ≃ Fin k) : Prop :=
  ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k) (D : PlaneDiagram k)
    (comp : P.Dart → Fin k) (par : P.Dart → ℝ),
    L.IsotopicB K ∧ D.IsBlackboardProjectionOf K ∧ P.IsMarking o D comp par ∧
      ∀ d, e (P.componentOf d) = comp d

end PD

end Diagram
