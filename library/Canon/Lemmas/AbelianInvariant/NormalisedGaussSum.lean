/-
Congruences, block sums and diagonal matrices for the normalised Gauss sum.
-/
import Canon.Lemmas.AbelianInvariant.Root
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.Knot.LinkingInertia

/-!
# The normalised Gauss sum of congruent and block diagonal matrices

For a root of unity `q` with `q ^ (2 N) = q ^ (N N) = 1` the normalised Gauss sum of a symmetric
integer matrix is invariant under congruence by integer matrices with determinant `±1` and under
relabelling, it is multiplicative on block sums, and it is `1` on diagonal matrices with entries
`±1`.

## Main results

* `MurakamiOhtsukiOkada.normalisedGaussSum_eq_of_congr`.
* `MurakamiOhtsukiOkada.normalisedGaussSum_fromBlocks`.
* `MurakamiOhtsukiOkada.normalisedGaussSum_diagonal`.
-/

open scoped Matrix
open Matrix

namespace MurakamiOhtsukiOkada

variable {N : ℕ} [NeZero N] {q : ℂ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

/-- The normalised Gauss sum does not change under a unimodular congruence and relabelling. -/
theorem normalisedGaussSum_eq_of_congr (h₂ : q ^ (2 * N) = 1) (hN : q ^ (N * N) = 1) (e : ι ≃ κ)
    {A M : Matrix ι ι ℤ} {B : Matrix κ κ ℤ} (hA : A.IsSymm) (hM : IsUnit M.det)
    (hB : B.submatrix e e = M * A * Mᵀ) :
    normalisedGaussSum N q B = normalisedGaussSum N q A := by
  simp only [normalisedGaussSum, MurakamiOhtsukiOkada.gaussSum]
  rw [← sum_zpow_dotProduct_submatrix e B, hB, sum_zpow_dotProduct_mul_mul_transpose h₂ hN hA hM,
    ← posInertia_map_intCast_mul_mul_transpose hA M hM.ne_zero,
    ← negInertia_map_intCast_mul_mul_transpose hA M hM.ne_zero, ← hB,
    posInertia_map_intCast_eq_of_equiv e (B.submatrix e e) B fun _ _ => rfl,
    negInertia_map_intCast_eq_of_equiv e (B.submatrix e e) B fun _ _ => rfl]

/-- The normalised Gauss sum is multiplicative on block sums. -/
theorem normalisedGaussSum_fromBlocks (hq : q ≠ 0) (A : Matrix ι ι ℤ) (B : Matrix κ κ ℤ) :
    normalisedGaussSum N q (fromBlocks A 0 0 B) =
      normalisedGaussSum N q A * normalisedGaussSum N q B := by
  simp only [normalisedGaussSum, MurakamiOhtsukiOkada.gaussSum]
  rw [sum_zpow_dotProduct_fromBlocks hq, fromBlocks_map, Matrix.map_zero _ Int.cast_zero,
    Matrix.map_zero _ Int.cast_zero, posInertia_fromBlocks_zero, negInertia_fromBlocks_zero,
    pow_add, pow_add, div_mul_div_comm, mul_mul_mul_comm]

/-- The normalised Gauss sum of a diagonal matrix with entries `±1` is `1`. -/
theorem normalisedGaussSum_diagonal (hq : q ≠ 0)
    (hp : MurakamiOhtsukiOkada.gaussSum N q (1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0)
    (hn : MurakamiOhtsukiOkada.gaussSum N q (-1 : Matrix (Fin 1) (Fin 1) ℤ) ≠ 0)
    {d : ι → ℤ} (hd : ∀ i, IsUnit (d i)) : normalisedGaussSum N q (diagonal d) = 1 := by
  rw [gaussSum_one_eq] at hp
  rw [gaussSum_neg_one_eq] at hn
  have hG : MurakamiOhtsukiOkada.gaussSum N q (diagonal d) =
      ∏ i, ∑ y : ZMod N, q ^ (d i * (y.val : ℤ) ^ 2) := by
    rw [MurakamiOhtsukiOkada.gaussSum, Fintype.prod_sum]
    refine Fintype.sum_congr _ _ fun x => ?_
    simp only [dotProduct, mulVec_diagonal]
    let f : ι → ℤ := fun i => ((x i).val : ℤ) * (d i * ((x i).val : ℤ))
    rw [show (∑ i, ((x i).val : ℤ) * (d i * ((x i).val : ℤ))) = ∑ i, f i from rfl]
    have : ∀ s : Finset ι, q ^ (∑ i ∈ s, f i) = ∏ i ∈ s, q ^ f i := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hq, ih]
    rw [this]
    refine Finset.prod_congr rfl fun i _ => congrArg (q ^ ·) ?_
    ring
  rw [normalisedGaussSum, gaussSum_one_eq, gaussSum_neg_one_eq, hG,
    diagonal_map Int.cast_zero, posInertia_diagonal, negInertia_diagonal,
    Fintype.card_subtype, Fintype.card_subtype]
  have hterm : ∀ i, (∑ y : ZMod N, q ^ (d i * (y.val : ℤ) ^ 2)) =
      (∑ y : ZMod N, q ^ (1 * (y.val : ℤ) ^ 2)) ^ (if 0 < ((d i : ℤ) : ℝ) then 1 else 0) *
        (∑ y : ZMod N, q ^ (-1 * (y.val : ℤ) ^ 2)) ^ (if ((d i : ℤ) : ℝ) < 0 then 1 else 0) :=
    fun i => by rcases Int.isUnit_iff.1 (hd i) with h | h <;> simp [h]
  rw [Fintype.prod_congr _ _ hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, Finset.sum_boole, Finset.sum_boole, Nat.cast_id, Nat.cast_id,
    div_self]
  exact mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hn)

/-- A root of unity with `q ^ (N N) = 1` is not zero. -/
theorem ne_zero_of_pow_mul_self (hN : q ^ (N * N) = 1) : q ≠ 0 := by
  rintro rfl
  rw [zero_pow (mul_ne_zero (NeZero.ne N) (NeZero.ne N))] at hN
  exact zero_ne_one hN

end MurakamiOhtsukiOkada
