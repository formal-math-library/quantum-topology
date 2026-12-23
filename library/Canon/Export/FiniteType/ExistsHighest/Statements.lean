/-
Highest-weight vectors of integral weight in invariant subspaces of finite-dimensional
representations of a semisimple Lie algebra given by Serre's presentation.
-/
import Canon.RootSystem.Basic
import Mathlib.Algebra.Lie.SerreConstruction
import Mathlib.Algebra.Lie.Submodule
import Mathlib.Algebra.CharP.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Highest-weight vectors in invariant subspaces

Serre's Lie algebra of a Cartan matrix of finite type, over any field of characteristic zero, has
a highest-weight vector of integral weight in every non-zero invariant subspace of a
finite-dimensional representation.
-/

namespace Export

open QuantumGroup

/-- Let `a` be a generalized Cartan matrix of finite type, given with positive symmetrizers as a
Cartan datum `C`, let `K` be a field of characteristic zero and `𝔤` the Lie algebra over `K` on
the Chevalley generators `e i`, `f i`, `h i` with Serre's relations for `a`.  In a
finite-dimensional representation `M` of `𝔤`, every non-zero invariant subspace `N` contains a
non-zero vector `v` with `e i • v = 0` for all `i` and with `h i • v = μ i • v` for some family
of integers `μ`.

Catalogue: qt-thm-w-export-exists-highest -/
theorem exists_highestWeightVector_mem {I : Type*} [Fintype I] [DecidableEq I]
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
  sorry

end Export
