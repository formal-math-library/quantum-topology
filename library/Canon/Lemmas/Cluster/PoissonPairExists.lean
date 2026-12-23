/-
A skew-symmetric coefficient matrix for an exchange matrix of full rank.
-/
import Canon.Lemmas.Cluster.PoissonMutation
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Compatible coefficient matrices

An exchange matrix of full column rank with a skew-symmetrisable principal part has, for each
diagonal matrix `d` that symmetrises it, a skew-symmetric `Ω` with `Bᵀ Ω` equal to `d` followed by
zero columns. With a left inverse `L` of `B` and `E = [d 0]` it is
`Ω = Lᵀ E - Eᵀ L - Lᵀ (E B) L`.
-/

namespace Cluster

open Matrix

variable {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A matrix of full column rank has a left inverse. -/
theorem exists_left_inverse_of_rank (A : Matrix ι κ K) (hrank : A.rank = Fintype.card κ) :
    ∃ L : Matrix κ ι K, L * A = 1 := by
  have hker : LinearMap.ker (Matrix.toLin' A) = ⊥ := by
    refine Submodule.finrank_eq_zero.1 ?_
    have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' A)
    rw [Module.finrank_fintype_fun_eq_card] at h1
    rw [Matrix.rank, ← Matrix.toLin'_apply'] at hrank
    omega
  obtain ⟨g, hg⟩ := (Matrix.toLin' A).exists_leftInverse_of_injective hker
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]

omit [DecidableEq ι] in
/-- A matrix of full column rank has no zero column. -/
theorem exists_entry_ne_zero_of_rank (B : Matrix ι κ ℤ)
    (hrank : (B.map (Int.cast : ℤ → K)).rank = Fintype.card κ) (k : κ) :
    ∃ i, B i k ≠ 0 := by
  classical
  obtain ⟨L, hL⟩ := exists_left_inverse_of_rank (B.map (Int.cast : ℤ → K)) hrank
  by_contra! h
  simpa [Matrix.mul_apply, h] using congrFun (congrFun hL k) k

/-- **Existence of a compatible coefficient matrix.** -/
theorem exists_isPoissonPair [CharZero K] {f : κ → ι} (B : Matrix ι κ ℤ)
    (hrank : (B.map (Int.cast : ℤ → K)).rank = Fintype.card κ) (d : κ → K)
    (hd : ∀ l m, d l * (B (f l) m : K) = -(d m * (B (f m) l : K))) :
    ∃ Ω : ι → ι → K, (∀ i j, Ω i j = -Ω j i) ∧ (∀ i, Ω i i = 0) ∧ IsPoissonPair f B Ω d := by
  set A : Matrix ι κ K := B.map (Int.cast : ℤ → K) with hA
  obtain ⟨L, hL⟩ := exists_left_inverse_of_rank A hrank
  let D : Matrix κ ι K := Matrix.of fun l j => if f l = j then d l else 0
  have hDA : (D * A)ᵀ = -(D * A) := by
    ext l m
    simp [D, hA, Matrix.mul_apply, ite_mul, hd m l]
  let M : Matrix ι ι K := Lᵀ * D - Dᵀ * L - Lᵀ * (D * A) * L
  have hMskew : Mᵀ = -M := by
    simp only [M, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [show Aᵀ * Dᵀ = -(D * A) by rw [← Matrix.transpose_mul, hDA]]
    simp only [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc]
    abel
  have hM : Aᵀ * M = D := by
    have h1 : Aᵀ * Lᵀ = 1 := by rw [← Matrix.transpose_mul, hL, Matrix.transpose_one]
    simp only [M, Matrix.mul_sub, ← Matrix.mul_assoc, h1, Matrix.one_mul]
    rw [show Aᵀ * Dᵀ = -(D * A) by rw [← Matrix.transpose_mul, hDA]]
    simp [Matrix.neg_mul]
  have hskew : ∀ i j, M i j = -M j i := fun i j => by
    simpa using congrFun (congrFun hMskew j) i
  refine ⟨fun i j => M i j, hskew, fun i => ?_, fun l j => ?_⟩
  · have h2 : (2 : K) * M i i = 0 := by rw [two_mul]; exact add_eq_zero_iff_eq_neg.2 (hskew i i)
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  · have h := congrFun (congrFun hM l) j
    simpa [hA, D, Matrix.mul_apply] using h

omit [Fintype κ] [DecidableEq κ] in
/-- The coefficient matrix of a pair with a nonzero diagonal is not zero. -/
theorem IsPoissonPair.exists_ne_zero {f : κ → ι} {B : Matrix ι κ ℤ} {Ω : ι → ι → K} {d : κ → K}
    (h : IsPoissonPair f B Ω d) {l : κ} (hl : d l ≠ 0) : ∃ i j, Ω i j ≠ 0 := by
  by_contra! h0
  exact hl (by simpa [h0] using (h l (f l)).symm)

end Cluster
