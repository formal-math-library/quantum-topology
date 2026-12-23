/-
Normalised Gauss sums of block sums and of unimodular matrices.
-/
import Canon.Bridge.Proofs.GaussSum.StableEquivalence
import Canon.Lemmas.AbelianInvariant.NormalisedGaussSum
import Canon.Other.Proofs.Lemmas.LinearAlgebra.Unimodular.Diagonal

/-!
# Normalised Gauss sums and unimodular matrices

The quotient of the Gauss sum of a symmetric integer matrix by `γ₊ ^ σ₊ * γ₋ ^ σ₋` is invariant
under integral congruence and multiplicative on block sums.  A unimodular matrix is stably
diagonal with entries `±1`, so its normalised Gauss sum is `1`; hence stably equivalent matrices
have the same normalised Gauss sum.

## Main results

* `Matrix.normalisedGaussSum_of_isUnit_det`: the value `1` on unimodular matrices.
* `Matrix.normalisedGaussSum_eq_of_stablyCongruent`.
-/

open scoped Matrix
open Canon MurakamiOhtsukiOkada

namespace Matrix

variable {N : ℕ} [NeZero N] {ζ : ℂ} {ι κ μ ν : Type*} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] [Fintype ν]
  [DecidableEq ν]

/-- The normalised Gauss sum is invariant under integral congruence. -/
theorem normalisedGaussSum_eq_of_matrixCongruent (h₂ : ζ ^ (2 * N) = 1) (hN : ζ ^ (N * N) = 1)
    {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} (hA : A.IsSymm) (h : MatrixCongruent A B) :
    normalisedGaussSum N ζ B = normalisedGaussSum N ζ A := by
  obtain ⟨e, M, hM, he⟩ := exists_isUnit_submatrix_eq_of_matrixCongruent h
  exact normalisedGaussSum_eq_of_congr h₂ hN e hA hM he

/-- **The normalised Gauss sum of a unimodular matrix is `1`.** -/
theorem normalisedGaussSum_of_isUnit_det (h₂ : ζ ^ (2 * N) = 1) (hN : ζ ^ (N * N) = 1)
    (hp : MurakamiOhtsukiOkada.gaussSum N ζ (1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0)
    (hn : MurakamiOhtsukiOkada.gaussSum N ζ (-1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0)
    {U : Matrix ι ι ℤ} (hU : U.IsSymm) (hu : IsUnit U.det) : normalisedGaussSum N ζ U = 1 := by
  have hζ := ne_zero_of_pow_mul_self (N := N) hN
  obtain ⟨k, e, g, P, he, hg, hP, hPg⟩ := exists_stable_diagonal_of_unimodular hU hu
  have h := normalisedGaussSum_eq_of_matrixCongruent (ζ := ζ) h₂ hN
    (hU.fromBlocks transpose_zero (isSymm_diagonal e)) (hPg ▸ MatrixCongruent.of_isUnit_det _ hP)
  rw [normalisedGaussSum_fromBlocks hζ, normalisedGaussSum_diagonal hζ hp hn hg,
    normalisedGaussSum_diagonal hζ hp hn he, mul_one] at h
  exact h.symm

/-- Matrices that become congruent after adding unimodular blocks have the same normalised Gauss
sum. -/
theorem normalisedGaussSum_eq_of_stablyCongruent (h₂ : ζ ^ (2 * N) = 1) (hN : ζ ^ (N * N) = 1)
    (hp : MurakamiOhtsukiOkada.gaussSum N ζ (1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0)
    (hn : MurakamiOhtsukiOkada.gaussSum N ζ (-1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0)
    {A : Matrix ι ι ℤ} {B : Matrix κ κ ℤ}
    {U : Matrix μ μ ℤ} {W : Matrix ν ν ℤ} (hA : A.IsSymm) (hU : U.IsSymm) (hW : W.IsSymm)
    (hu : IsUnit U.det) (hw : IsUnit W.det)
    (h : MatrixCongruent (fromBlocks A 0 0 U) (fromBlocks B 0 0 W)) :
    normalisedGaussSum N ζ A = normalisedGaussSum N ζ B := by
  have hζ := ne_zero_of_pow_mul_self (N := N) hN
  have h' := normalisedGaussSum_eq_of_matrixCongruent (ζ := ζ) h₂ hN
    (hA.fromBlocks transpose_zero hU) h
  rw [normalisedGaussSum_fromBlocks hζ, normalisedGaussSum_fromBlocks hζ,
    normalisedGaussSum_of_isUnit_det h₂ hN hp hn hU hu,
    normalisedGaussSum_of_isUnit_det h₂ hN hp hn hW hw, mul_one, mul_one] at h'
  exact h'.symm

end Matrix
