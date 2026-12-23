/-
The empty closed oriented manifold.
-/
import Canon.Bordism.Basic
import Canon.Manifold.Orientation.Sum

/-!
# The empty manifold

The empty set is a closed oriented manifold of every dimension.  It is the unit object for the
disjoint union, and the bordisms from it to itself are the closed manifolds of one dimension more.

## Main definitions

* `BordismB.ClosedOrientedManifold.empty m`: the empty manifold of dimension `m`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace ClosedOrientedManifold

/-- The empty set as a closed oriented manifold of dimension `m`: the unit object for the
disjoint union. -/
def empty (m : ℕ) : ClosedOrientedManifold m :=
  letI : ChartedSpace (EuclideanSpace ℝ (Fin m)) Empty := ChartedSpace.empty _ _
  { carrier := Empty
    orientation := Manifold.Orientation.ofIsEmpty }

instance (m : ℕ) : IsEmpty (empty m).carrier := inferInstanceAs (IsEmpty Empty)

end ClosedOrientedManifold

end BordismB
