/-
Semisimple four-dimensional field theories do not see exotic smooth structures.
-/
import Canon.Bordism.PartitionFunction
import Canon.Bordism.SemisimpleFusionAlgebra
import Canon.Manifold.OrientedHomeomorphic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Semisimple theories do not see exotic smooth structures

* `BordismB.TQFT.partitionFunction_eq_of_homeomorphPreserves`: a semisimple theory has the same
  value on two closed oriented smooth 4-manifolds which are homeomorphic by a map preserving
  orientation.
-/

open CategoryTheory MonoidalCategory

universe u

namespace BordismB

namespace TQFT

/-- **Semisimple four-dimensional theories do not see exotic smooth structures.**  Let `Z` be an
oriented field theory of dimension four over an algebraically closed field `k` which is semisimple:
its algebra of local operators `Z(S³)` and its fusion algebra `Z(S² × S¹)` are semisimple.  If two
closed oriented smooth 4-manifolds `M` and `N`, connected or not, are homeomorphic by an
orientation-preserving homeomorphism, then `Z(M) = Z(N)`.

Convention: a closed 4-manifold is a bordism from the empty 3-manifold to itself, and its value is the partition function; preservation of orientation by a homeomorphism is local degree +1 at every point.

Catalogue: qt-thm-w-semisimple-oriented-4d-tfts-do-not-see-exotic-sm
First proved or stated (we believe): Reutter (2020), Semisimple 4-dimensional topological field theories cannot detect exotic smooth structure. -/
theorem partitionFunction_eq_of_homeomorphPreserves {k : Type u} [Field k] [IsAlgClosed k]
    (Z : TQFT 3 (ModuleCat.{u} k)) (hZ : Z.IsSemisimple)
    (M N : BordismB (𝟙_ (ClosedOrientedManifold 3)) (𝟙_ (ClosedOrientedManifold 3)))
    (h : M.carrier ≃ₜ N.carrier) (hh : M.orientation.HomeomorphPreserves N.orientation h) :
    Z.partitionFunction M = Z.partitionFunction N :=
  sorry

end TQFT

end BordismB
