import Canon.Algebra.Homology.MatrixFactorization.Category
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Localization.FractionRing

universe v u t

open CategoryTheory Cardinal TensorProduct

namespace MatrixFactorization

variable {R : Type u} [CommRing R] {w : R}

/-- The printed rank of a factorization: the dimension over a field `K` of `K ⊗[R] M⁰`, where the
source takes `K` the fraction field of `R` and writes the factors as `M⁰ ⊗_R K`. Here `K` is any
field that is an `R`-algebra, and the rank is returned as a cardinal.
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, p. 19, prose. -/
noncomputable def printedRank (K : Type t) [Field K] [Algebra R K]
    (M : MatrixFactorization.{v} R w) : Cardinal.{max t v} :=
  Module.rank K (K ⊗[R] M.obj.X₀)

/-- Over a domain `R` with fraction field `K`, the rank over `K` of `K ⊗[R] M⁰` is the lift of
`rank M`: a free module's rank is kept by base change. No condition on `w`. -/
theorem rank_tensor_fractionRing_eq_lift_rank [IsDomain R] (K : Type t) [Field K] [Algebra R K]
    [IsFractionRing R K] (M : MatrixFactorization.{v} R w) :
    Module.rank K (K ⊗[R] M.obj.X₀) = Cardinal.lift.{t} M.rank := by
  have := M.property.1
  exact Module.rank_baseChange

/-- Over a domain `R` with fraction field `K`, the printed rank of `M` is the lift of `rank M`. -/
theorem printedRank_eq_lift_rank [IsDomain R] (K : Type t) [Field K] [Algebra R K]
    [IsFractionRing R K] (M : MatrixFactorization.{v} R w) :
    M.printedRank K = Cardinal.lift.{t} M.rank :=
  rank_tensor_fractionRing_eq_lift_rank K M

/-- The printed finite rank condition: the printed rank of `M` (that of `M⁰`) is finite, i.e. less
than `ℵ₀`. This is the finite rank condition the source uses (p. 21, p. 22), read with the rank
of p. 19 (`printedRank`).
See more: Khovanov–Rozansky, Matrix factorizations and link homology I, §3, unnumbered
(p. 22, prose). -/
def PrintedFiniteRank (K : Type t) [Field K] [Algebra R K] (M : MatrixFactorization.{v} R w) :
    Prop :=
  M.printedRank K < ℵ₀

/-- For a free module `N` over a nontrivial commutative ring, `N` is finitely generated exactly
when its rank is finite. -/
theorem module_finite_iff_rank_lt_aleph0 [Nontrivial R] (N : Type v) [AddCommGroup N]
    [Module R N] [Module.Free R N] : Module.Finite R N ↔ Module.rank R N < ℵ₀ :=
  Module.rank_lt_aleph0_iff.symm

/-- Over a nontrivial commutative ring, `M` has finite rank exactly when `M⁰` and `M¹` both have
finite rank. -/
theorem isFiniteRank_iff_rank_lt_aleph0_and [Nontrivial R] (M : MatrixFactorization.{v} R w) :
    IsFiniteRank M ↔
      Module.rank R M.obj.X₀ < ℵ₀ ∧ Module.rank R M.obj.X₁ < ℵ₀ := by
  have := M.property.1
  have := M.property.2
  exact and_congr (module_finite_iff_rank_lt_aleph0 _) (module_finite_iff_rank_lt_aleph0 _)

/-- Over a domain, for `w ≠ 0` the map `d₁ : M¹ → M⁰` is injective, since `d₀ d₁ = w` and `M¹` is
free, hence torsion-free. -/
theorem d₁_injective [IsDomain R] (hw : w ≠ 0) (M : MatrixFactorization.{v} R w) :
    Function.Injective M.obj.d₁ := fun x y hxy => by
  have := M.property.2
  have hx : M.obj.d₀ (M.obj.d₁ x) = w • x := LinearMap.congr_fun M.obj.d₀_comp_d₁ x
  have hy : M.obj.d₀ (M.obj.d₁ y) = w • y := LinearMap.congr_fun M.obj.d₀_comp_d₁ y
  refine smul_right_injective M.obj.X₁ hw ?_
  change w • x = w • y
  rw [← hx, ← hy, hxy]

/-- Over a domain and for `w ≠ 0`, `M` has finite rank (`M⁰` and `M¹` finitely generated) exactly
when `rank M = rk M⁰` is finite. -/
theorem isFiniteRank_iff_rank_lt_aleph0 [IsDomain R] (hw : w ≠ 0)
    (M : MatrixFactorization.{v} R w) : IsFiniteRank M ↔ M.rank < ℵ₀ := by
  have hle : Module.rank R M.obj.X₁ ≤ Module.rank R M.obj.X₀ :=
    M.obj.d₁.rank_le_of_injective (d₁_injective hw M)
  rw [isFiniteRank_iff_rank_lt_aleph0_and]
  exact ⟨fun h => h.1, fun h => ⟨h, hle.trans_lt h⟩⟩

/-- Over a domain `R` with fraction field `K` and for `w ≠ 0`, `IsFiniteRank` is the printed
finite rank condition. -/
theorem isFiniteRank_iff_printedFiniteRank [IsDomain R] (K : Type t) [Field K] [Algebra R K]
    [IsFractionRing R K] (hw : w ≠ 0) (M : MatrixFactorization.{v} R w) :
    IsFiniteRank M ↔ M.PrintedFiniteRank K := by
  rw [isFiniteRank_iff_rank_lt_aleph0 hw, PrintedFiniteRank, printedRank_eq_lift_rank,
    Cardinal.lift_lt_aleph0]

/-- A free module is finitely generated exactly when it admits a basis indexed by a finite type. -/
theorem module_finite_iff_exists_fintype_basis (N : Type v) [AddCommGroup N] [Module R N]
    [Module.Free R N] :
    Module.Finite R N ↔ ∃ (ι : Type v) (_ : Fintype ι), Nonempty (Module.Basis ι R N) :=
  ⟨fun _ => ⟨_, Module.Free.ChooseBasisIndex.fintype R N, ⟨Module.Free.chooseBasis R N⟩⟩,
    fun ⟨_, _, ⟨b⟩⟩ => Module.Finite.of_basis b⟩

/-- `M` has finite rank exactly when `M⁰` and `M¹` each admit a finite basis; no condition on `R`
or `w`. -/
theorem isFiniteRank_iff_exists_fintype_basis (M : MatrixFactorization.{v} R w) :
    IsFiniteRank M ↔
      (∃ (ι : Type v) (_ : Fintype ι), Nonempty (Module.Basis ι R M.obj.X₀)) ∧
        ∃ (ι : Type v) (_ : Fintype ι), Nonempty (Module.Basis ι R M.obj.X₁) := by
  have := M.property.1
  have := M.property.2
  exact and_congr (module_finite_iff_exists_fintype_basis _)
    (module_finite_iff_exists_fintype_basis _)

/-- `M` has finite rank exactly when `M⁰` and `M¹` admit bases indexed by `Fin m` and `Fin n`. -/
theorem isFiniteRank_iff_exists_basis_fin (M : MatrixFactorization.{v} R w) :
    IsFiniteRank M ↔
      (∃ m : ℕ, Nonempty (Module.Basis (Fin m) R M.obj.X₀)) ∧
        ∃ n : ℕ, Nonempty (Module.Basis (Fin n) R M.obj.X₁) := by
  rw [isFiniteRank_iff_exists_fintype_basis]
  refine and_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨ι, _, ⟨b⟩⟩
    exact ⟨_, ⟨b.reindex (Fintype.equivFin ι)⟩⟩
  · rintro ⟨m, ⟨b⟩⟩
    exact ⟨ULift (Fin m), inferInstance, ⟨b.reindex Equiv.ulift.symm⟩⟩
  · rintro ⟨ι, _, ⟨b⟩⟩
    exact ⟨_, ⟨b.reindex (Fintype.equivFin ι)⟩⟩
  · rintro ⟨n, ⟨b⟩⟩
    exact ⟨ULift (Fin n), inferInstance, ⟨b.reindex Equiv.ulift.symm⟩⟩

end MatrixFactorization
