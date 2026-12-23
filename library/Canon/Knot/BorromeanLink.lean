/-
The Borromean rings as a type of links in the 3-sphere.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Knot.BorromeanRings

/-!
# The Borromean rings

A link of three components in the 3-sphere is a copy of the Borromean rings when some
relabelling and reorientation of its components is isotopic to the standard model
`Knot.borromeanRings`, three closed curves on great 2-spheres arranged in a cyclic pattern.

## Main definitions

* `Knot.Link.IsBorromeanRings L`: the link `L` is a copy of the Borromean rings.
-/

open scoped Manifold
open Metric

namespace Knot

namespace Link

/-- The link `L` of the 3-sphere **is the Borromean rings**: with its components relabelled and
some of them reversed it is isotopic to the standard model `Knot.borromeanRings`, whose `i`-th
component lies in the great sphere `x_i = 0`, the three crossing the coordinate axes at the
heights `±1/3` in a cyclic pattern.

See more: cdm-vassiliev-book p.20
Convention: the source draws the link, with no orientations or labels; here it is the class of the model `Knot.borromeanRings` under isotopy, relabelling and reversal of components, in the 3-sphere rather than ℝ³. -/
def IsBorromeanRings (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3) : Prop :=
  L.UnorientedEquivalent borromeanRings

end Link

end Knot
