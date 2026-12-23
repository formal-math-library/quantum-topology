import Canon.Bridge.Proofs.Export.FiniteType.Highest
import Canon.Export.FiniteType.ExistsHighest.Statements

/-!
# Highest-weight vectors in invariant subspaces: proof
-/

open QuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Export

/-- Every non-zero invariant subspace of a finite-dimensional representation of Serre's Lie
algebra of finite type has a highest-weight vector of integral weight.

Route: `Canon.SerreAlgebra.exists_highest` over an algebraic closure, after renumbering, carried
down by `Export.SerreFamily.exists_highest`: the equations of a highest vector are linear over
the field, so extension of scalars creates no solution. -/
theorem exists_highestWeightVector_mem_proved {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsFiniteType) {K : Type*} [Field K] [CharZero K]
    {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [LieRingModule (Matrix.ToLieAlgebra K C.cartan) M]
    [LieModule K (Matrix.ToLieAlgebra K C.cartan) M]
    (N : LieSubmodule K (Matrix.ToLieAlgebra K C.cartan) M) (hN : N ≠ ⊥) :
    let gen : CartanMatrix.Generators I → Matrix.ToLieAlgebra K C.cartan := fun x =>
      LieSubmodule.Quotient.mk (N := CartanMatrix.Relations.toIdeal K C.cartan)
        (FreeLieAlgebra.of K x)
    ∃ v ∈ N, v ≠ 0 ∧ (∀ i, ⁅gen (.E i), v⁆ = 0) ∧
      ∃ μ : I → ℤ, ∀ i, ⁅gen (.H i), v⁆ = (μ i : K) • v :=
  SerreFamily.exists_highest_toLieAlgebra hC
    (LieModule.toEnd K (Matrix.ToLieAlgebra K C.cartan) M) (N := N.toSubmodule)
    (fun _ _ hn => N.lie_mem hn) (mt (LieSubmodule.toSubmodule_eq_bot N).1 hN)

end Export
