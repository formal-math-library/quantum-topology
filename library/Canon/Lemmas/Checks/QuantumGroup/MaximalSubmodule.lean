/-
The maximal submodule of a Verma module in finite type, for any lattice data.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.LengthGrading
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice

/-!
# The maximal submodule of a Verma module in finite type

The simple module `L(λ)` of the quantum group is the quotient of the Verma module `M(λ)` by the
greatest submodule inside the span of the lower vectors.  For a Cartan datum of finite type and
`q` not a root of unity this is the one maximal proper submodule of `M(λ)`, for all lattice data:
no sum of simple roots vanishes on the lattice, as the matrix of their pairings is positive
definite.

* `Checks.MaximalSubmodule.isCoatom_iff_eq`: a submodule of `M(λ)` is a maximal proper submodule
  exactly when it is `VermaModuleB.maximalSubmodule`.
* `Checks.MaximalSubmodule.eq_sSup_ne_top`: it is the sum of all the proper submodules.
-/

namespace Checks.MaximalSubmodule

open QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  {k : Type*} [Field k] (q : kˣ) (R : LatticeDatum C Λ) (wt : Λ →+ ℤ)

/-- In finite type no nonempty sum of simple roots vanishes on the lattice. -/
theorem separates (hC : C.IsFiniteType) : R.Separates := by
  classical
  intro w hw
  obtain ⟨μ, hμ⟩ := LatticeDatum.separates_rootLattice C hC w hw
  refine ⟨μ.sum fun i n => n • R.root i, fun h => hμ ?_⟩
  rw [← h]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  rw [Finsupp.sum, map_sum]
  conv_lhs => rw [← μ.sum_single, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, R.pairing_root, ← Finsupp.smul_single_one, map_zsmul]
  exact congrArg _ ((RootDatum.rootLattice C).pairing_root i j)

/-- In finite type, for `q` not a root of unity, the maximal submodule of the Verma module is the
sum of all its proper submodules. -/
theorem eq_sSup_ne_top (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) :
    VermaModuleB.maximalSubmodule q R wt =
      sSup {N : Submodule (Uq k q R) (VermaModuleB q R wt) | N ≠ ⊤} := by
  classical
  exact VermaModuleB.maximalSubmodule_eq_sSup
    (Uq.serreDatum_wt_ne_one (k := k) hq (separates R hC))

/-- In finite type, for `q` not a root of unity, the Verma module has exactly one maximal proper
submodule, the one by which the simple module `L(λ)` is formed. -/
theorem isCoatom_iff_eq (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (N : Submodule (Uq k q R) (VermaModuleB q R wt)) :
    IsCoatom N ↔ N = VermaModuleB.maximalSubmodule q R wt := by
  classical
  refine ⟨fun hN => ?_, fun h => h ▸ VermaModuleB.isCoatom_maximalSubmodule q R wt⟩
  have hle : N ≤ VermaModuleB.maximalSubmodule q R wt :=
    (le_sSup hN.1).trans (eq_sSup_ne_top q R wt hC hq).ge
  exact ((hN.le_iff_eq (VermaModuleB.isCoatom_maximalSubmodule q R wt).1).1 hle).symm

end Checks.MaximalSubmodule
