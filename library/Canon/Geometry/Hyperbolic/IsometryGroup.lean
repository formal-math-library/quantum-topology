/-
The isometry group of hyperbolic 3-space in the upper half-space model.
-/
import Canon.Geometry.Hyperbolic.RegularSimplex
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# The isometry group of hyperbolic 3-space

The isometries of the upper half-space form a subgroup of its group of permutations; orientation
preserving or not, they are the bijections that keep the hyperbolic distance.

## Main definition

* `UpperHalfSpace.isometryGroup`: the group of isometries of hyperbolic 3-space.
-/

noncomputable section

namespace UpperHalfSpace

/-- The **isometry group** of hyperbolic 3-space: the bijections of the upper half-space that
preserve the hyperbolic distance of every two points, those reversing the orientation included.

See more: purcell-hyperbolic-knot-theory p.49
Convention: an isometry is a distance-preserving bijection, equivalently a diffeomorphism preserving the metric; the group is a subgroup of the permutations of the points. -/
def isometryGroup : Subgroup (Equiv.Perm UpperHalfSpace) where
  carrier := {γ | ∀ x y, hyperbolicDist (γ x) (γ y) = hyperbolicDist x y}
  one_mem' _ _ := rfl
  mul_mem' {γ δ} hγ hδ x y := (hγ (δ x) (δ y)).trans (hδ x y)
  inv_mem' {γ} hγ x y := by
    have h := hγ (γ⁻¹ x) (γ⁻¹ y)
    simpa [Equiv.Perm.inv_def] using h.symm

end UpperHalfSpace
