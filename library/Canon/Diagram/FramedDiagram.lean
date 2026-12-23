/-
Diagrams of framed links: a link diagram with an integer on each component.
-/
import Canon.Diagram.Presents
import Canon.Diagram.Component
import Canon.Knot.IntFramed

/-!
# Diagrams of framed links

A framed link in the 3-sphere is drawn as a link diagram with an integer, the framing, written on
each component.  This file says when a code with such integers is a diagram of a given framed
link.

## Main definitions

* `Diagram.PD.IsFramedDiagramOfSphere P o f L`: the oriented code `(P, o)`, with the integer `f s`
  on its component `s`, is a diagram of the framed link `L` in the 3-sphere.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PD

/-- The oriented code `(P, o)` with the integers `f` on its components is a diagram of the framed
link `L` in the 3-sphere.  The link of `L` is isotopic in the sphere, components keeping their
labels and directions, to the image under the inverse stereographic projection of a link `K` in
`ℝ³`; the code `(P, o)` is the code of the vertical projection `D` of `K`; and the integer on each
component of the code is the framing of the component of `L` that it draws.  The last condition
uses the matching `e` between the components of the code and the labels of the components of `L`:
a component through a dart is matched with the component of the plane diagram on which the dart
is placed, and the components of the code without crossings are matched with the remaining
labels.

The integer on a component is its framing, whatever the writhe of the component in the diagram.
A diagram drawn so that the normal field of the framing is parallel to its plane, the blackboard
framing, is the case in which each integer is the writhe `Diagram.PD.linking o s s` of its
component.

See more: beke-hayden-tour-dimension-four p.8
Convention: the integer on a component is its framing, the self-linking number, written on the diagram; it need not be the writhe of the component, which it is when the framing field is parallel to the plane; the 3-sphere is `ℝ³` with one point added; the code carries the direction of the link. -/
def IsFramedDiagramOfSphere {k : ℕ} (P : PD) (o : P.Orientation) (f : P.Component → ℤ)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k) : Prop :=
  ∃ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (D : PlaneDiagram k) (comp : P.Dart → Fin k) (par : P.Dart → ℝ) (e : P.Component ≃ Fin k),
    L.toLink.IsotopicB K.toSphere ∧ D.IsProjectionOf K ∧ P.IsMarking o D comp par ∧
      (∀ d, e (P.componentOf d) = comp d) ∧ ∀ s, f s = L.framing (e s)

end PD

end Diagram
