/-
Diagrams of links of the 3-sphere together with the numbering of their components.
-/
import Canon.Diagram.Component
import Canon.Diagram.Presents

/-!
# Numbered diagrams of links

A code of a diagram does not number its components, while the components of a parametrized link
are numbered.  A numbering of the components of a code by those of the link lets data given on
the components of the link, such as weights, be read on the diagram.

## Main definition

* `Diagram.PD.IsNumberedDiagramOfSphere P o K e`: the oriented code `(P, o)` is a diagram of `K`
  in which the component `a` of the code is the component `e a` of `K`.
-/

open scoped Manifold

namespace Diagram

namespace PD

variable {k : ℕ}

/-- The oriented code `(P, o)` is a diagram of the link `K` of the 3-sphere in which the
component `a` of the code draws the component `e a` of `K`: `K` is isotopic to a link of `ℝ³`
with a plane diagram on which the code is read off so that every dart of a component `a` lies on
the curve numbered `e a`.

See more: batson-seed-link-splitting-spectral p.7
See more: cdm-vassiliev-book p.21
Convention: as for `Diagram.PD.IsDiagramOfSphere`; as `e` is a bijection, the components of the code without crossings correspond to the curves without crossings, in any order, the code recording nothing that tells these apart. -/
def IsNumberedDiagramOfSphere (P : PD) (o : P.Orientation)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k)
    (e : P.Component ≃ Fin k) : Prop :=
  ∃ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (D : PlaneDiagram k) (comp : P.Dart → Fin k) (par : P.Dart → ℝ),
    K.IsotopicB L.toSphere ∧ D.IsDiagramOf L ∧ P.IsMarking o D comp par ∧
      ∀ d, e (P.componentOf d) = comp d

end PD

end Diagram
