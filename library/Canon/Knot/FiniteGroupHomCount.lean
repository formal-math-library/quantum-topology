/-
The number of homomorphisms from the group of a knot of the 3-sphere to a finite group.
-/
import Canon.Knot.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The number `h_G(K)` of a knot and a finite group

The group of a knot `K` of the 3-sphere is the fundamental group of the complement of `K`.  For a
finite group `G`, the number of group homomorphisms from the group of `K` to `G` is an invariant
of the knot; for the symmetric group on three letters and for the dihedral groups it counts
colourings of the diagrams of the knot.

## Main definitions

* `Knot.finiteGroupHomCount K x G`: the number of homomorphisms to the finite group `G` from the
  fundamental group of the complement of the knot `K` of the 3-sphere, based at the point `x` of
  the complement.
-/

open scoped Manifold

namespace Knot

/-- The number `h_G(K)` of a knot `K` of the 3-sphere and a finite group `G`: the number of
elements of the set of group homomorphisms to `G` from the group of `K`, the fundamental group of
the complement of the image of `K` in the 3-sphere.

The 3-sphere is the unit sphere of `ℝ⁴`, a knot is a link with one component, and the
fundamental group is taken at a point `x` of the complement.

See more: ohtsuki-problems-invariants p.30
Convention: the base point of the fundamental group of the complement is an argument; the number is `Nat.card` of the set of homomorphisms. -/
noncomputable def finiteGroupHomCount
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (x : ↥(K.carrierᶜ)) (G : Type*) [Group G] [Finite G] : ℕ :=
  Nat.card (FundamentalGroup ↥(K.carrierᶜ) x →* G)

end Knot
