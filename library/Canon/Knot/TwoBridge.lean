/-
Two-bridge knots `b(p, m)` in the 3-sphere, named by the lens space that doubly covers the sphere
with branching along the knot.
-/
import Canon.Knot.BridgeNumber
import Canon.Knot.Sphere
import Canon.Manifold3.BranchedCover
import Canon.Manifold3.LensSpace

/-!
# Two-bridge knots

A two-bridge knot is a knot in the 3-sphere of bridge number two.  The double covering of the
3-sphere branched along a two-bridge knot is a lens space `L(p, m)`, with `p` and `m` coprime, and
the knot is then written `b(p, m)`.  The sources take `m` odd with `1 ≤ m < p` for every
two-bridge knot; such a name is here a name of the mirror image as well: the lens space carries
no orientation, so a knot and its mirror image have the same names.

## Main definitions

* `Knot.IsTwoBridge p m K`: the knot `K` in the 3-sphere is the two-bridge knot `b(p, m)` or its
  mirror image.  The names that keep mirror images apart are those of `Knot.IsTwoBridgeLink`.

The 3-sphere is the unit sphere of `ℝ⁴`, and a knot in it is a link with one component.
-/

open scoped Manifold
open Metric

namespace Knot

/-- The knot `K` in the 3-sphere is the two-bridge knot `b(p, m)` or its mirror image: the integers
`p` and `m` are coprime, the knot is isotopic to the image in the 3-sphere of a knot `K₀` of `ℝ³`
whose bridge number is two, and the lens space `L(p, m)` is a double covering of the 3-sphere
branched along that image, by some map of `L(p, m)` onto the sphere.

See more: le-colored-jones-a-polynomial p.14
See more: le-tran-aj-conjecture p.2
Convention: names are read up to mirror image, as the source's normal form needs (every two-bridge knot has a name with `m` odd, `1 ≤ m < p`; the two trefoils cannot both have one otherwise): the lens space has no orientation; `p`, `m` are coprime, else unrestricted; the trivial knot is not two-bridge. -/
def IsTwoBridge (p : ℕ) (m : ℤ)
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  IsCoprime (p : ℤ) m ∧
    ∃ K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K₀.toSphere ∧ bridgeNumber K₀ = 2 ∧
        ∃ π : Manifold3.LensSpace p m → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
          Manifold3.IsDoubleBranchedCover π K₀.toSphere.carrier

end Knot
