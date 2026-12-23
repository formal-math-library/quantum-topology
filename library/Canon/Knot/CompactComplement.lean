/-
The compact complement of a knot or link in the 3-sphere.
-/
import Canon.Knot.Sphere
import Canon.Knot.Tube

/-!
# The compact complement of a link in the 3-sphere

Removing a knot or link `L` from the 3-sphere leaves a space that is not compact.  Removing
instead the interior of a tubular neighbourhood `N` of `L` leaves the compact space `S³ ∖ int N`,
the compact complement of `L`.

## Main definition

* `Knot.Link.IsCompactComplement L X`: the subset `X` of the 3-sphere is a compact complement of
  the link `L`, the sphere without the interior of some tubular neighbourhood of `L`.
-/

open scoped Manifold
open Metric

namespace Knot

namespace Link

/-- The subset `X` of the 3-sphere is a compact complement of the link `L`: there is a tubular
neighbourhood `N` of `L` in the sphere such that `X = S³ ∖ int N` is what remains of the sphere
when the interior of `N` is removed.  A tubular neighbourhood is given by a tube `T : Knot.Tube L`,
a family of disjoint solid tori `S¹ × D²` around the components of `L`; its interior is the open
tube, the union of the open solid tori `S¹ × int D²`, and `X` is the exterior `T.exterior` of the
link with respect to `T`.  So `X` contains the boundary tori of the solid tori and misses the
link.  The 3-sphere is the unit sphere of `ℝ⁴`.

See more: thurston-gt3m-notes p.9
See more: thurston-gt3m-notes p.9
Convention: a relation between a link and a subset of the sphere, since the compact complement depends on the tubular neighbourhood chosen: `X` is a compact complement of `L` when some choice gives it; the link is smooth, with any number of components, a knot being a link with one component. -/
def IsCompactComplement {n : ℕ} (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (X : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : Prop :=
  ∃ T : Tube L, X = T.exterior

end Link

end Knot
