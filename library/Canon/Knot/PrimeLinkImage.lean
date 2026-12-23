/-
Prime links of the 3-sphere as subsets.
-/
import Canon.Knot.PrimeLink

/-!
# Prime links as subsets of the 3-sphere

Before its components are numbered and oriented, a link of the 3-sphere is a subset: a finite
disjoint union of smoothly embedded circles.  This file says when a subset of the 3-sphere is a
prime link.

## Main definition

* `Knot.IsPrimeLink C`: the subset `C` of the 3-sphere is the image of a prime link.
-/

open scoped Manifold
open Metric

namespace Knot

/-- A subset `C` of the 3-sphere is a *prime link* if it is the image of a link `L` of the sphere,
with any number of components, that is prime in the sense of `Knot.Link.IsPrime`: `L` is not a
trivial link with one or two components, and whenever `L` is a connected sum of two links, one of
the two is an unknot.

A subset that is not a finite disjoint union of smoothly embedded circles is no prime link.  The
link `L` with image `C` is not unique: its components may be numbered, oriented and parametrized
in several ways.

See more: kindred-geometric-flyping p.4
See more: kindred-geometric-flyping p.4
Convention: the 3-sphere is the unit sphere of `ℝ⁴` and links are smooth; the empty set, the image of the link without components, counts as a prime link, as that link meets both conditions. -/
def IsPrimeLink (C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : Prop :=
  ∃ (n : ℕ) (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
    L.carrier = C ∧ L.IsPrime

end Knot
