import Canon.DouglasReutter.Invariant
import Canon.DouglasReutter.SingularManifold
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The state sum of Douglas and Reutter does not depend on the simplicial skeleton

* `FurtherTheorems.SkeletonIndependence.exists_isStateSum_isStateSum`: on an oriented singular
  combinatorial 4-manifold with ordered vertices, any two simplicial skeletons of a spherical
  prefusion 2-category give the same state sum.

A spherical prefusion 2-category is taken in semistrict form, as a semistrict monoidal
2-category with a spherical pivotal structure.
-/

namespace FurtherTheorems.SkeletonIndependence

open CategoryTheory Bicategory SemistrictMonoidal DouglasReutter
open PreAbstractSimplicialComplex (IsSingularCombinatorialManifold)

universe w' w v u u₁

variable {k : Type w'} [Field k] [IsAlgClosed k] [CharZero k]
  {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  {M : SemistrictMonoidal B} {P : M.PlanarPivotal}

/-- **The state sum is independent of the simplicial skeleton.**  The coefficients form an
algebraically closed field of characteristic `0`, and `C` is prefusion with a spherical pivotal
structure.  Let `T` be a singular combinatorial 4-manifold, its vertices in the order of their
numbering, with an orientation `o`, and let `ω` and `ω'` be two simplicial skeletons of `C`:
choices of a simple object in every equivalence class and of a simple 1-morphism in every
isomorphism class between a product of two chosen objects and a chosen object.  Then the state
sums of `T` for `ω` and for `ω'` have values, and they are equal.

Catalogue: qt-thm-w-part-douglas-reutter-fusion-2-categories-1 -/
theorem exists_isStateSum_isStateSum (S : Pivotal P) (h : M.IsPrefusion k) (hS : S.IsSpherical)
    {X : Type u₁} [TopologicalSpace X] (T : TriangulationB X)
    (hT : IsSingularCombinatorialManifold T.complex.toPreAbstractSimplicialComplex 4)
    (o : T.Orientation 4) (ω ω' : Skeleton M) :
    ∃ z : k, IsStateSum h S ω o z ∧ IsStateSum h S ω' o z :=
  sorry

end FurtherTheorems.SkeletonIndependence
