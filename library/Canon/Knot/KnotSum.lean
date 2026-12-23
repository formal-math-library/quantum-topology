/-
The connected sum of two knots of the 3-sphere, as an isotopy class.
-/
import Canon.Knot.Sphere

/-!
# The knot sum

The connected sum of two oriented knots of the oriented 3-sphere is defined up to isotopy.  Here
it is the set of all knots of the 3-sphere that arise, up to isotopy, by cutting an unknotted
arc out of each of the two knots and joining the two remaining arcs head to tail.

## Main definitions

* `Knot.knotSum K₁ K₂`: the connected sum `K₁ # K₂`, an isotopy class of knots of the 3-sphere.
-/

open scoped Manifold
open Metric

namespace Knot

/-- The **connected sum** (knot sum) `K₁ # K₂` of two oriented knots `K₁`, `K₂` of the oriented
3-sphere, as an isotopy class of oriented knots: the set of the knots `K` of the 3-sphere such
that `K₁`, `K₂` and `K` are isotopic to the images in the 3-sphere of three knots `k₁`, `k₂`, `k`
of `ℝ³`, with a common parameter `t`, of the following kind.

* `k₁` runs along the unit circle `t ↦ (cos t, sin t, 0)` at the parameters with `cos t > c`,
  for some `c < 0`, and lies in the half-space `x < 0` at the parameters with `cos t < 0`.
* `k₂` runs along the same circle at the parameters with `cos t < c`, for some `c > 0`, and
  lies in the half-space `x > 0` at the parameters with `cos t > 0`.
* `k` follows `k₂` at the parameters with `cos t ≥ 0` and `k₁` at those with `cos t ≤ 0`.

So an unknotted arc, half of the circle, is cut out of each of the two knots, and the two
remaining arcs are joined, head to tail, to one knot.  The set is not empty, and its members are
the knots isotopic to any one of them.

See more: purcell-hyperbolic-knot-theory p.238
Convention: the sum is given as the set of its representatives, which is non-empty and is one class under isotopy in the 3-sphere; a knot is a parametrized knot, which stands for an oriented knot; the sum is formed in `ℝ³`, the complement of a point of the sphere, in a standard position of the two knots. -/
def knotSum (K₁ K₂ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Set (Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :=
  {K | ∃ k₁ k₂ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
    K₁.IsotopicB k₁.toSphere ∧ K₂.IsotopicB k₂.toSphere ∧ K.IsotopicB k.toSphere ∧
    (∃ c < 0, (∀ t, c < Real.cos t → k₁ 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧
      ∀ t, Real.cos t < 0 → (k₁ 0 t) 0 < 0) ∧
    (∃ d > 0, (∀ t, Real.cos t < d → k₂ 0 t = !₂[Real.cos t, Real.sin t, 0]) ∧
      ∀ t, 0 < Real.cos t → 0 < (k₂ 0 t) 0) ∧
    (∀ t, 0 ≤ Real.cos t → k 0 t = k₂ 0 t) ∧ ∀ t, Real.cos t ≤ 0 → k 0 t = k₁ 0 t}

end Knot
