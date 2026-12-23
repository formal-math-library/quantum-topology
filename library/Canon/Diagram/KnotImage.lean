/-
Knot diagrams of a knot that is given by its image, a subset of the 3-sphere.
-/
import Canon.Diagram.Presents
import Canon.Knot.Ambient

/-!
# Diagrams of a knot given by its image

A knot is often identified with its image, a subset `K` of the 3-sphere, which carries no
direction and is taken up to ambient isotopy.  A code `P : Diagram.PD` is a diagram of such a
knot when it is the diagram of a parametrized knot of the same class, run through in one of its
two directions.

## Main definitions

* `Diagram.PD.IsDiagramOfKnot P K`: the code `P` is a knot diagram of the subset `K` of the
  3-sphere.
-/

open scoped Manifold

namespace Diagram

namespace PD

/-- The code `P` is a knot diagram of the knot `K`, the knot being given by its image, a subset of
the 3-sphere: there are a smooth knot `L` of the sphere whose image is ambient isotopic to `K` and
a direction `o` of the code such that `(P, o)` is a diagram of `L`.

The set `K` is not asked to be a smooth curve: it is compared with the image of `L` through an
ambient isotopy of the sphere, so that all sets ambient isotopic to `K` have the same diagrams.
The code does not record a direction of the knot, and `o` may be either direction.

See more: hass-lagarias-pippenger-complexity p.8
See more: hass-lagarias-pippenger-complexity p.7
Convention: a knot is a subset of the 3-sphere, without direction and up to ambient isotopy, as in the source; the knot that is projected is any smooth knot whose image is ambient isotopic to `K`; the 3-sphere is `ℝ³` with one point added. -/
def IsDiagramOfKnot (P : PD) (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : Prop :=
  ∃ (o : P.Orientation) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
    Knot.AmbientIsotopic K L.carrier ∧ P.IsDiagramOfSphere o L

end PD

end Diagram
