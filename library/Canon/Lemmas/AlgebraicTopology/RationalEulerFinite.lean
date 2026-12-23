import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# The rational Euler characteristic of a finite discrete space

The alternating sum of the dimensions of the rational singular homology groups of a finite
totally disconnected space is its number of points: the homology is concentrated in degree
`0`, where it is a sum of one copy of `ℚ` for each point.

* `AlgebraicTopology.eulerChar_singularHomology_eq_card`: the statement, for the graded module
  `k ↦ H_k(X; ℚ)` with coefficients in the universe of `X`.
-/

universe u

open CategoryTheory

namespace AlgebraicTopology

/-- The alternating sum of the dimensions of the rational singular homology groups of a finite
totally disconnected space is its number of points. -/
theorem eulerChar_singularHomology_eq_card (X : Type u) [TopologicalSpace X]
    [TotallyDisconnectedSpace X] [Fintype X] :
    GradedObject.eulerChar (ComplexShape.down ℕ) (fun k =>
      ((singularHomologyFunctor (ModuleCat.{u} ℚ) k).obj (ModuleCat.of ℚ (ULift.{u} ℚ))).obj
        (TopCat.of X)) = Fintype.card X := by
  classical
  have hzero : ∀ k : ℕ, k ∉ ({0} : Finset ℕ) → Module.finrank ℚ
      (((singularHomologyFunctor (ModuleCat.{u} ℚ) k).obj (ModuleCat.of ℚ (ULift.{u} ℚ))).obj
        (TopCat.of X)) = 0 := fun k hk => by
    have hz := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{u} ℚ) k
      (ModuleCat.of ℚ (ULift.{u} ℚ)) (TopCat.of X) (Finset.notMem_singleton.1 hk)
    have := ModuleCat.isZero_iff_subsingleton.1 hz
    exact Module.finrank_zero_of_subsingleton
  rw [GradedObject.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _ {0}
    ((GradedObject.finrankSupport_subset_iff _ _).2 hzero), Finset.sum_singleton]
  have e := (singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{u} ℚ)
    (ModuleCat.of ℚ (ULift.{u} ℚ)) (TopCat.of X) ≪≫
      ModuleCat.coprodIsoDirectSum (fun _ : X => ModuleCat.of ℚ (ULift.{u} ℚ))).toLinearEquiv
  rw [LinearEquiv.finrank_eq e, Module.finrank_directSum]
  simp

end AlgebraicTopology
