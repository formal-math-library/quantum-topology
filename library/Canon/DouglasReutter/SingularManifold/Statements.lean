import Canon.DouglasReutter.Invariant
import Canon.DouglasReutter.SingularManifold
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Invariance of the state sum of Douglas and Reutter

* `DouglasReutter.exists_isStateSum_of_isOrientedBistellarEquivalent`: bistellar equivalent
  oriented singular combinatorial 4-manifolds have one state sum.
* `DouglasReutter.exists_isStateSum_of_isOrientedPLHomeomorphic`: so do piecewise linearly
  homeomorphic ones, whatever the orders of their vertices and the skeletons: independence of
  the triangulation.

A spherical prefusion 2-category is taken in semistrict form, as a semistrict monoidal
2-category with a spherical pivotal structure.
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal TriangulationB
open PreAbstractSimplicialComplex (IsSingularCombinatorialManifold)

universe w' w v u u₁ u₂

variable {k : Type w'} [Field k] [IsAlgClosed k] [CharZero k]
  {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  {M : SemistrictMonoidal B} {P : M.PlanarPivotal}

/-- **The state sum is invariant under bistellar equivalence.**  The coefficients form
an algebraically closed field of characteristic `0`, and `C` is prefusion with a spherical pivotal
structure.  It has a simplicial skeleton.  If two oriented singular combinatorial 4-manifolds with ordered vertices are bistellar
equivalent, then for any simplicial skeletons chosen on either side the two state sums have
values and are equal.

Catalogue: qt-thm-w-douglasreutter-state-sum-is-unchanged-by-bistell
First proved or stated (we believe): Douglas, Reutter (2018), Fusion 2-categories and a state-sum invariant for 4-manifolds. -/
theorem exists_isStateSum_of_isOrientedBistellarEquivalent (S : Pivotal P)
    (h : M.IsPrefusion k) (hS : S.IsSpherical) :
    Nonempty (Skeleton M) ∧
      ∀ {X : Type u₁} [TopologicalSpace X] {Y : Type u₂} [TopologicalSpace Y]
        (T : TriangulationB X) (T' : TriangulationB Y),
        IsSingularCombinatorialManifold T.complex.toPreAbstractSimplicialComplex 4 →
        IsSingularCombinatorialManifold T'.complex.toPreAbstractSimplicialComplex 4 →
        ∀ (o : T.Orientation 4) (o' : T'.Orientation 4),
          IsOrientedBistellarEquivalent o o' →
          ∀ Ω Ω' : Skeleton M, ∃ z : k, IsStateSum h S Ω o z ∧ IsStateSum h S Ω' o' z :=
  sorry

/-- **Independence of the triangulation.**  The coefficients form an algebraically closed
field of characteristic `0`, and `C` is prefusion with a spherical pivotal structure, as every
spherical fusion 2-category is.
Its global dimension is not zero and it has a simplicial skeleton.  If two oriented singular
combinatorial 4-manifolds, each with some order of its vertices, have an orientation-preserving
piecewise linear homeomorphism between their realisations, then their state sums, for any
simplicial skeletons, have values and are equal: the state sum is an invariant of oriented
singular piecewise linear 4-manifolds.

Catalogue: qt-thm-w-triangulation-independence-of-the-douglasreutter
First proved or stated (we believe): Douglas, Reutter (2018), Fusion 2-categories and a state-sum invariant for 4-manifolds. -/
theorem exists_isStateSum_of_isOrientedPLHomeomorphic (S : Pivotal P)
    (h : M.IsPrefusion k) (hS : S.IsSpherical) :
    Bicategory.dim B k ≠ 0 ∧ Nonempty (Skeleton M) ∧
      ∀ {X : Type u₁} [TopologicalSpace X] {Y : Type u₂} [TopologicalSpace Y]
        (T : TriangulationB X) (T' : TriangulationB Y),
        IsSingularCombinatorialManifold T.complex.toPreAbstractSimplicialComplex 4 →
        IsSingularCombinatorialManifold T'.complex.toPreAbstractSimplicialComplex 4 →
        ∀ (o : T.Orientation 4) (o' : T'.Orientation 4),
          IsOrientedPLHomeomorphic o o' →
          ∀ Ω Ω' : Skeleton M, ∃ z : k, IsStateSum h S Ω o z ∧ IsStateSum h S Ω' o' z :=
  sorry

end DouglasReutter
