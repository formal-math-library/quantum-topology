import Canon.Lemmas.LieSuper.SkewDim
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Skew-symmetric matrices killed by a matrix

The skew-symmetric matrices of size `r`, Mathlib's `LieAlgebra.Orthogonal.so`, form a space of
dimension `r.choose 2` over a field of characteristic zero.  Those killed by the transpose of a
matrix `A` of size `m × n` and full column rank form one of dimension `(m - n).choose 2`.

## Main result

* `Checks.finrank_skewMatricesKer`: the dimension of the space of the skew-symmetric matrices
  killed by `Aᵀ`.
-/

open Matrix LieAlgebra.Orthogonal

namespace Checks

variable {K : Type*} [Field K] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ]

omit [DecidableEq ι] in
/-- The product of a skew-symmetric matrix with a matrix on the left and its transpose on the right
is skew-symmetric. -/
theorem transpose_mul_mul_transpose {κ : Type*} (M : Matrix κ ι K) {Ω : Matrix ι ι K}
    (h : Ωᵀ = -Ω) : (M * Ω * Mᵀ)ᵀ = -(M * Ω * Mᵀ) := by
  rw [transpose_mul, transpose_mul, transpose_transpose, h, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]

omit [DecidableEq κ] in
/-- The kernel of the transpose of a matrix of full column rank is parametrised by a matrix `C`
with a left inverse `L`. -/
theorem exists_kernel_matrix (A : Matrix ι κ K) (hA : A.rank = Fintype.card κ) :
    ∃ (C : Matrix ι (Fin (Fintype.card ι - Fintype.card κ)) K)
      (L : Matrix (Fin (Fintype.card ι - Fintype.card κ)) ι K), Aᵀ * C = 0 ∧ L * C = 1 ∧
        ∀ Ω : Matrix ι ι K, Aᵀ * Ω = 0 → C * (L * Ω) = Ω := by
  let N := LinearMap.ker (Matrix.toLin' Aᵀ)
  have hN : Module.finrank K N = Fintype.card ι - Fintype.card κ := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' Aᵀ)
    rw [Module.finrank_fintype_fun_eq_card, Matrix.toLin'_apply', ← Matrix.rank,
      Matrix.rank_transpose, hA] at h1
    change Module.finrank K (LinearMap.ker (Matrix.toLin' Aᵀ)) = _
    rw [Matrix.toLin'_apply']
    omega
  let b := Module.finBasisOfFinrankEq K N hN
  obtain ⟨g, hg⟩ := N.subtype.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2
    N.injective_subtype)
  have hg' : ∀ v (hv : v ∈ N), g v = ⟨v, hv⟩ := fun v hv => LinearMap.congr_fun hg ⟨v, hv⟩
  let c := N.subtype ∘ₗ b.equivFun.symm.toLinearMap
  let l := b.equivFun.toLinearMap ∘ₗ g
  refine ⟨LinearMap.toMatrix' c, LinearMap.toMatrix' l, ?_, ?_, fun Ω hΩ => ?_⟩
  · have h0 : Matrix.toLin' Aᵀ ∘ₗ c = 0 := LinearMap.ext fun v => (b.equivFun.symm v).2
    rw [← LinearMap.toMatrix'_toLin' Aᵀ, ← LinearMap.toMatrix'_comp, h0, map_zero]
  · rw [← LinearMap.toMatrix'_comp]
    convert LinearMap.toMatrix'_id
    refine LinearMap.ext fun v => ?_
    change b.equivFun (g (b.equivFun.symm v : N)) = v
    rw [hg' _ (b.equivFun.symm v).2]
    exact b.equivFun.apply_symm_apply v
  · have hcol : ∀ j, Ω.col j ∈ N := fun j => by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply]
      ext k
      exact congrFun (congrFun hΩ k) j
    rw [← Matrix.mul_assoc, ← LinearMap.toMatrix'_comp]
    ext i j
    have h : Matrix.toLin' (LinearMap.toMatrix' (c ∘ₗ l)) (Ω.col j) i = Ω i j := by
      rw [Matrix.toLin'_toMatrix']
      change (b.equivFun.symm (b.equivFun (g (Ω.col j))) : ι → K) i = _
      rw [LinearEquiv.symm_apply_apply, hg' _ (hcol j)]
      rfl
    exact h

/-- The skew-symmetric matrices killed by the transpose of `A`. -/
def skewMatricesKer (A : Matrix ι κ K) : Submodule K (Matrix ι ι K) where
  carrier := {Ω | Ωᵀ = -Ω ∧ Aᵀ * Ω = 0}
  add_mem' {Ω Ω'} h h' := ⟨by rw [transpose_add, h.1, h'.1, neg_add],
    by rw [Matrix.mul_add, h.2, h'.2, add_zero]⟩
  zero_mem' := ⟨by simp, Matrix.mul_zero _⟩
  smul_mem' c Ω h := ⟨by rw [transpose_smul, h.1, smul_neg],
    by rw [Matrix.mul_smul, h.2, smul_zero]⟩

omit [DecidableEq κ] in
/-- For a matrix `A` of size `m × n` of full column rank, the skew-symmetric matrices killed by the
transpose of `A` form a space of dimension `(m - n).choose 2`. -/
theorem finrank_skewMatricesKer [CharZero K] (A : Matrix ι κ K) (hA : A.rank = Fintype.card κ) :
    Module.finrank K (skewMatricesKer A) = (Fintype.card ι - Fintype.card κ).choose 2 := by
  obtain ⟨C, L, hC, hL, hCL⟩ := exists_kernel_matrix A hA
  let e : skewMatricesKer A ≃ₗ[K] so (Fin (Fintype.card ι - Fintype.card κ)) K :=
    { toFun := fun Ω => ⟨L * Ω.1 * Lᵀ, (mem_so _ _ _).2 (transpose_mul_mul_transpose L Ω.2.1)⟩
      map_add' := fun Ω Ω' => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun c Ω => Subtype.ext (by simp)
      invFun := fun Θ => ⟨C * Θ.1 * Cᵀ, transpose_mul_mul_transpose C ((mem_so _ _ _).1 Θ.2), by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hC, Matrix.zero_mul, Matrix.zero_mul]⟩
      left_inv := fun Ω => Subtype.ext (by
        have h1 : C * (L * Ω.1) = Ω.1 := hCL _ Ω.2.2
        have h2 : Ω.1 * Lᵀ * Cᵀ = Ω.1 := by
          have := congrArg transpose h1
          rw [transpose_mul, transpose_mul, Ω.2.1, Matrix.neg_mul, Matrix.neg_mul] at this
          exact neg_injective this
        change C * (L * Ω.1 * Lᵀ) * Cᵀ = Ω.1
        rw [← Matrix.mul_assoc C, h1, h2])
      right_inv := fun Θ => Subtype.ext (by
        change L * (C * Θ.1 * Cᵀ) * Lᵀ = Θ.1
        have h2 : Cᵀ * Lᵀ = 1 := by rw [← transpose_mul, hL, transpose_one]
        rw [Matrix.mul_assoc C, ← Matrix.mul_assoc L, hL, Matrix.one_mul, Matrix.mul_assoc, h2,
          Matrix.mul_one]) }
  rw [e.finrank_eq, LieSuperalgebraB.finrank_so_fin, Nat.choose_two_right]

end Checks
