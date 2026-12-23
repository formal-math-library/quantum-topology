/-
Tame knots of the 3-sphere: the subsets ambient isotopic to a polygonal knot.
-/
import Canon.Knot.Ambient
import Canon.Knot.Polygonal
import Canon.Knot.Stereographic

/-!
# Tame knots in the 3-sphere

Classical knot theory is a theory of tame knots: the knots that are ambient isotopic to a
polygonal knot, a simple closed polygon.  This file defines them as subsets of the 3-sphere, the
one-point compactification of Euclidean 3-space; the polygon lies in 3-space and is carried to
the sphere by the inverse stereographic projection.

## Main definitions

* `Knot.IsTameKnot C`: the subset `C` of the 3-sphere is ambient isotopic to the image of a
  polygonal knot of Euclidean 3-space.

The tube form of tameness, again for subsets of the 3-sphere, is `Knot.IsTame` of `Canon.Knot.Tame`;
a tame knot in the sense of this file is tame in that sense.
-/

namespace Knot

/-- A subset `C` of the 3-sphere is a *tame knot* if it is ambient isotopic to a polygonal knot:
there is a polygonal knot `P` of Euclidean 3-space, a simple closed polygon (`Knot.IsPolygonal`),
such that `C` is ambient isotopic (`Knot.AmbientIsotopic`) to the image of `P` in the sphere
under the inverse stereographic projection (`Knot.stereoInv`), so that a continuous family of
homeomorphisms of the sphere onto itself leads from the identity to a homeomorphism that maps
`C` onto the image of `P`.  A tame knot is a subset of the sphere: it has neither a
parametrization nor an orientation, and it need not be a polygon.

See more: hass-lagarias-pippenger-complexity p.7
Convention: the knot is a subset of the 3-sphere, the unit sphere of Euclidean 4-space, taken as the one-point compactification of 3-space; the polygon lies in 3-space and is carried to the sphere by the inverse stereographic projection; the isotopy is one of the sphere; links are not treated. -/
def IsTameKnot (C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : Prop :=
  ∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsPolygonal P ∧ AmbientIsotopic C (stereoInv '' P)

end Knot
