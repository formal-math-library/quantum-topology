import Canon.Lemmas.ComplementaryLemmas.SlTwoRMatrix.Sum
import Canon.Lemmas.YangBaxter.PartialTraceBasis

/-!
# Closing a strand of a crossing of quantum `sl₂`

Let `K` be the operator of the weights on the module `V(n)`, with `K e_a = v ^ (n - 1 - 2 * a) e_a`
and `v = X ^ 2`. If one inserts `K⁻¹` in the right strand of a crossing of two strands of colour
`n` and closes this strand, one obtains a multiple of the identity; this is what makes the trace of
a braid with `K⁻¹` inserted in each strand an invariant of the closed braid up to powers of `X`.
With `K` instead of `K⁻¹` this fails already for `n = 2`.

## Main results

* `ComplementaryLemmas.partialTraceRight_braiding`: the partial trace with `K⁻¹` is a power of `X`.
* `ComplementaryLemmas.partialTraceRight_braiding_two`: with `K` it is not a multiple of the identity.
* `ComplementaryLemmas.braiding_comp_map_diagonal`: `K⁻¹ ⊗ K⁻¹` commutes with the crossings.
-/

noncomputable section

open scoped TensorProduct

namespace ComplementaryLemmas

open QuantumSlTwo QBinomial

/-- The falling `q`-factorial of `j + k` of length `k`, read from its last factor. -/
theorem qFalling_add_self (j : ℤ) (k : ℕ) :
    qFalling (j + k) k = (-1) ^ k * qFalling (-j - 1) k := by
  have hk : (-1 : RatFunc ℚ) ^ k = ∏ _i ∈ Finset.range k, (-1 : RatFunc ℚ) := by simp
  rw [qFalling_natCast, qFalling_natCast, ← Finset.prod_range_reflect, hk,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [neg_one_mul, ← qBracket_neg]
  congr 1
  have := Finset.mem_range.1 hi
  omega

/-- The matrix of a crossing with diagonal operators inserted in the upper ends of its strands. -/
theorem toMatrix_braiding_comp_map (positive : Bool) (n₁ n₂ : ℕ) (d₁ : Fin n₁ → RatFunc ℚ)
    (d₂ : Fin n₂ → RatFunc ℚ) (i : Fin n₂ × Fin n₁) (j : Fin n₁ × Fin n₂) :
    LinearMap.toMatrix ((weightBasis _ n₁).tensorProduct (weightBasis _ n₂))
      ((weightBasis _ n₂).tensorProduct (weightBasis _ n₁))
      (braiding positive n₁ n₂ ∘ₗ TensorProduct.map
        (Matrix.toLin (weightBasis _ n₁) (weightBasis _ n₁) (Matrix.diagonal d₁))
        (Matrix.toLin (weightBasis _ n₂) (weightBasis _ n₂) (Matrix.diagonal d₂))) i j =
      braidingCoeff positive n₁ n₂ j.1 j.2 i.1 i.2 * (d₁ j.1 * d₂ j.2) := by
  rw [LinearMap.toMatrix_comp _ ((weightBasis _ n₁).tensorProduct (weightBasis _ n₂)), braiding,
    LinearMap.toMatrix_toLin, TensorProduct.toMatrix_map, LinearMap.toMatrix_toLin,
    LinearMap.toMatrix_toLin, Matrix.diagonal_kronecker_diagonal, Matrix.mul_diagonal,
    Matrix.of_apply]

/-- The matrix of a crossing with diagonal operators inserted in the lower ends of its strands. -/
theorem toMatrix_map_comp_braiding (positive : Bool) (n₁ n₂ : ℕ) (d₁ : Fin n₁ → RatFunc ℚ)
    (d₂ : Fin n₂ → RatFunc ℚ) (i : Fin n₂ × Fin n₁) (j : Fin n₁ × Fin n₂) :
    LinearMap.toMatrix ((weightBasis _ n₁).tensorProduct (weightBasis _ n₂))
      ((weightBasis _ n₂).tensorProduct (weightBasis _ n₁))
      (TensorProduct.map
        (Matrix.toLin (weightBasis _ n₂) (weightBasis _ n₂) (Matrix.diagonal d₂))
        (Matrix.toLin (weightBasis _ n₁) (weightBasis _ n₁) (Matrix.diagonal d₁)) ∘ₗ
          braiding positive n₁ n₂) i j =
      d₂ i.1 * d₁ i.2 * braidingCoeff positive n₁ n₂ j.1 j.2 i.1 i.2 := by
  rw [LinearMap.toMatrix_comp _ ((weightBasis _ n₂).tensorProduct (weightBasis _ n₁)), braiding,
    LinearMap.toMatrix_toLin, TensorProduct.toMatrix_map, LinearMap.toMatrix_toLin,
    LinearMap.toMatrix_toLin, Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_mul,
    Matrix.of_apply]

/-- The crossings respect the sum of the weights, so that `K⁻¹ ⊗ K⁻¹` commutes with them. -/
theorem braiding_comp_map_diagonal (positive : Bool) (n₁ n₂ : ℕ) :
    braiding positive n₁ n₂ ∘ₗ TensorProduct.map
        (Matrix.toLin (weightBasis _ n₁) (weightBasis _ n₁)
          (Matrix.diagonal fun a => RatFunc.X ^ (-(2 * ((n₁ : ℤ) - 1 - 2 * (a : ℤ))))))
        (Matrix.toLin (weightBasis _ n₂) (weightBasis _ n₂)
          (Matrix.diagonal fun a => RatFunc.X ^ (-(2 * ((n₂ : ℤ) - 1 - 2 * (a : ℤ)))))) =
      TensorProduct.map
        (Matrix.toLin (weightBasis _ n₂) (weightBasis _ n₂)
          (Matrix.diagonal fun a => RatFunc.X ^ (-(2 * ((n₂ : ℤ) - 1 - 2 * (a : ℤ))))))
        (Matrix.toLin (weightBasis _ n₁) (weightBasis _ n₁)
          (Matrix.diagonal fun a => RatFunc.X ^ (-(2 * ((n₁ : ℤ) - 1 - 2 * (a : ℤ)))))) ∘ₗ
      braiding positive n₁ n₂ := by
  apply (LinearMap.toMatrix ((weightBasis _ n₁).tensorProduct (weightBasis _ n₂))
    ((weightBasis _ n₂).tensorProduct (weightBasis _ n₁))).injective
  ext i j
  rw [toMatrix_braiding_comp_map, toMatrix_map_comp_braiding, mul_comm]
  by_cases h : (j.1 : ℕ) + j.2 = i.1 + i.2
  · rw [← zpow_add₀ RatFunc.X_ne_zero, ← zpow_add₀ RatFunc.X_ne_zero]
    congr 2
    zify at h
    linear_combination 4 * h
  · rw [braidingCoeff, if_neg h, mul_zero, mul_zero]

/-- The diagonal entries of a crossing of two strands of the same colour whose right strand is
closed with a diagonal operator `d` inserted; the other entries vanish. -/
theorem toMatrix_partialTraceRight_braiding (positive : Bool) (n : ℕ) (d : Fin n → RatFunc ℚ)
    (i j : Fin n) :
    LinearMap.toMatrix (weightBasis _ n) (weightBasis _ n)
      (YangBaxter.partialTraceRight (RatFunc ℚ) (WeightRep (RatFunc ℚ) n) (WeightRep (RatFunc ℚ) n)
        (braiding positive n n ∘ₗ LinearMap.lTensor (WeightRep (RatFunc ℚ) n)
          (Matrix.toLin (weightBasis _ n) (weightBasis _ n) (Matrix.diagonal d)))) i j =
      if i = j then ∑ b : Fin n, braidingCoeff positive n n i b i b * d b else 0 := by
  have hid : (LinearMap.id : WeightRep (RatFunc ℚ) n →ₗ[RatFunc ℚ] WeightRep (RatFunc ℚ) n) =
      Matrix.toLin (weightBasis _ n) (weightBasis _ n) (Matrix.diagonal fun _ => 1) := by
    rw [Matrix.diagonal_one, Matrix.toLin_one]
  rw [YangBaxter.toMatrix_partialTraceRight _ (weightBasis _ n), LinearMap.lTensor, hid]
  simp only [toMatrix_braiding_comp_map, one_mul]
  split_ifs with h
  · subst h
    rfl
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [braidingCoeff, if_neg (fun h' => h (Fin.ext (by omega))), zero_mul]

/-- One summand of the closure of a positive crossing. -/
theorem braidingCoeff_true_mul (n b k : ℕ) :
    braidingCoeff true n n (b + k) b (b + k) b * RatFunc.X ^ (-(2 * ((n : ℤ) - 1 - 2 * b))) =
      RatFunc.X ^ (-((n : ℤ) - 1 - 2 * (b + k)) ^ 2 - 2 * (n - 1 - 2 * (b + k))) *
        ((-((-1 : ℤ) : RatFunc ℚ)) ^ k *
          RatFunc.X ^ ((-1) * ((k : ℤ) * (k + 1) - 2 * ((b + k : ℕ) + (b + k - n)) * k)) *
            (qBinom (b + k : ℕ) k * qFalling (b + k - n) k)) := by
  have h := qFalling_add_self ((n : ℤ) - 1 - b - k) k
  have hX : RatFunc.X ^ (-(((n : ℤ) - 1 - 2 * (b + k)) * (n - 1 - 2 * b) + k * (k - 1))) *
      RatFunc.X ^ (-(2 * ((n : ℤ) - 1 - 2 * b))) =
      (RatFunc.X ^ (-((n : ℤ) - 1 - 2 * (b + k)) ^ 2 - 2 * (n - 1 - 2 * (b + k))) *
        RatFunc.X ^ ((-1) * ((k : ℤ) * (k + 1) - 2 * ((b + k : ℕ) + (b + k - n)) * k)) :
          RatFunc ℚ) := by
    rw [← zpow_add₀ RatFunc.X_ne_zero, ← zpow_add₀ RatFunc.X_ne_zero]
    congr 1
    push_cast
    ring
  have hs : (-1 : RatFunc ℚ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  rw [show (n : ℤ) - 1 - b - k + k = n - 1 - b by ring,
    show -((n : ℤ) - 1 - b - k) - 1 = b + k - n by ring] at h
  rw [braidingCoeff, if_pos rfl, if_pos rfl, fPlus,
    show ((b + k : ℕ) : ℤ) - b = k by push_cast; ring, zpow_natCast,
    show (n : ℤ) - 1 + k - (b + k : ℕ) = n - 1 - b by push_cast; ring, h]
  push_cast at hX ⊢
  rw [neg_neg, one_pow, one_mul]
  linear_combination (qBinom (b + k) k * qFalling (b + k - n) k) * hX +
    (qBinom (b + k) k * qFalling (b + k - n) k *
      RatFunc.X ^ (-(((n : ℤ) - 1 - 2 * (b + k)) * (n - 1 - 2 * b) + k * (k - 1))) *
      RatFunc.X ^ (-(2 * ((n : ℤ) - 1 - 2 * b)))) * hs

/-- One summand of the closure of a negative crossing. -/
theorem braidingCoeff_false_mul (a m k : ℕ) :
    braidingCoeff false (a + (m + 1)) (a + (m + 1)) a (a + k) a (a + k) *
        RatFunc.X ^ (-(2 * (((a + (m + 1) : ℕ) : ℤ) - 1 - 2 * (a + k : ℕ)))) =
      RatFunc.X ^ (((m : ℤ) - a) ^ 2 - 2 * (m - a)) *
        ((-((1 : ℤ) : RatFunc ℚ)) ^ k *
          RatFunc.X ^ (1 * ((k : ℤ) * (k + 1) - 2 * (m + (-a - 1)) * k)) *
            (qBinom m k * qFalling (-a - 1) k)) := by
  have h := qFalling_add_self a k
  have hX : RatFunc.X ^ (((m : ℤ) - a - 2 * k) * (m - a) + k * (k - 1)) *
      RatFunc.X ^ (-(2 * ((m : ℤ) - a - 2 * k))) =
      (RatFunc.X ^ (((m : ℤ) - a) ^ 2 - 2 * (m - a)) *
        RatFunc.X ^ (1 * ((k : ℤ) * (k + 1) - 2 * (m + (-a - 1)) * k)) : RatFunc ℚ) := by
    rw [← zpow_add₀ RatFunc.X_ne_zero, ← zpow_add₀ RatFunc.X_ne_zero]
    congr 1
    ring
  rw [braidingCoeff, if_pos rfl, if_neg Bool.false_ne_true, fMinus,
    show ((a + k : ℕ) : ℤ) - a = k by push_cast; ring,
    show ((a + (m + 1) : ℕ) : ℤ) - 1 + k - (a + k : ℕ) = m by push_cast; ring,
    show ((a + (m + 1) : ℕ) : ℤ) - 1 - 2 * a - 2 * k = m - a - 2 * k by push_cast; ring,
    show ((a + (m + 1) : ℕ) : ℤ) - 1 - 2 * (a + k : ℕ) + 2 * k = m - a by push_cast; ring,
    show ((a + (m + 1) : ℕ) : ℤ) - 1 - 2 * (a + k : ℕ) = m - a - 2 * k by push_cast; ring,
    qBinom, qBinom, h, Int.cast_one]
  linear_combination ((-1) ^ k * qFalling (-a - 1) k / qFalling k k * qFalling m k) * hX

/-- The sum over the closed strand of a positive crossing, with `K⁻¹` inserted. -/
theorem sum_braidingCoeff_true {n a : ℕ} (ha : a < n) :
    ∑ b ∈ Finset.range n, braidingCoeff true n n a b a b *
      RatFunc.X ^ (-(2 * ((n : ℤ) - 1 - 2 * b))) = RatFunc.X ^ (1 - (n : ℤ) ^ 2) := by
  have hsub : Finset.range (a + 1) ⊆ Finset.range n := by
    intro b hb
    rw [Finset.mem_range] at hb ⊢
    omega
  rw [← Finset.sum_subset hsub fun b _ hb => ?_, ← Finset.sum_range_reflect]
  · have hterm : ∀ k ∈ Finset.range (a + 1),
        braidingCoeff true n n a (a + 1 - 1 - k) a (a + 1 - 1 - k) *
          RatFunc.X ^ (-(2 * ((n : ℤ) - 1 - 2 * ((a + 1 - 1 - k : ℕ) : ℤ)))) =
        RatFunc.X ^ (-((n : ℤ) - 1 - 2 * a) ^ 2 - 2 * (n - 1 - 2 * a)) *
          ((-((-1 : ℤ) : RatFunc ℚ)) ^ k *
            RatFunc.X ^ ((-1) * ((k : ℤ) * (k + 1) - 2 * (a + (a - n)) * k)) *
              (qBinom a k * qFalling (a - n) k)) := by
      intro k hk
      obtain ⟨b, rfl⟩ : ∃ b, a = b + k := ⟨a - k, by have := Finset.mem_range.1 hk; omega⟩
      rw [show b + k + 1 - 1 - k = b by omega, braidingCoeff_true_mul]
      push_cast
      rfl
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_qBinom_mul_qFalling (Or.inr rfl),
      ← zpow_add₀ RatFunc.X_ne_zero]
    congr 1
    ring
  · rw [Finset.mem_range] at hb
    rw [braidingCoeff, if_pos rfl, if_pos rfl, fPlus, qBinom_of_neg (by omega)]
    simp

/-- The sum over the closed strand of a negative crossing, with `K⁻¹` inserted. -/
theorem sum_braidingCoeff_false {n a : ℕ} (ha : a < n) :
    ∑ b ∈ Finset.range n, braidingCoeff false n n a b a b *
      RatFunc.X ^ (-(2 * ((n : ℤ) - 1 - 2 * b))) = RatFunc.X ^ ((n : ℤ) ^ 2 - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = a + (m + 1) := ⟨n - a - 1, by omega⟩
  rw [Finset.sum_range_add, Finset.sum_eq_zero fun b hb => ?_, zero_add]
  · rw [Finset.sum_congr rfl fun k _ => braidingCoeff_false_mul a m k, ← Finset.mul_sum,
      sum_qBinom_mul_qFalling (Or.inl rfl), ← zpow_add₀ RatFunc.X_ne_zero]
    congr 1
    push_cast
    ring
  · rw [Finset.mem_range] at hb
    rw [braidingCoeff, if_pos rfl, if_neg Bool.false_ne_true, fMinus, qBinom_of_neg (by omega)]
    simp

/-- **Closing a strand.** If the right strand of a crossing of two strands of colour `n` is closed
with `K⁻¹` inserted, the result is `X ^ (1 - n ^ 2)` times the identity for a positive crossing and
`X ^ (n ^ 2 - 1)` times the identity for a negative one. -/
theorem partialTraceRight_braiding (positive : Bool) (n : ℕ) :
    YangBaxter.partialTraceRight (RatFunc ℚ) (WeightRep (RatFunc ℚ) n) (WeightRep (RatFunc ℚ) n)
      (braiding positive n n ∘ₗ LinearMap.lTensor (WeightRep (RatFunc ℚ) n)
        (Matrix.toLin (weightBasis _ n) (weightBasis _ n)
          (Matrix.diagonal fun a => RatFunc.X ^ (-(2 * ((n : ℤ) - 1 - 2 * (a : ℤ))))))) =
      (RatFunc.X ^ (if positive then 1 - (n : ℤ) ^ 2 else (n : ℤ) ^ 2 - 1) : RatFunc ℚ) • 1 := by
  apply (LinearMap.toMatrix (weightBasis _ n) (weightBasis _ n)).injective
  ext i j
  rw [toMatrix_partialTraceRight_braiding, map_smul, LinearMap.toMatrix_one, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun b : ℕ => braidingCoeff positive n n i b i b *
    RatFunc.X ^ (-(2 * ((n : ℤ) - 1 - 2 * b)))) n]
  cases positive
  · simpa using sum_braidingCoeff_false i.isLt
  · simpa using sum_braidingCoeff_true i.isLt

/-- With `K` instead of `K⁻¹` the closure of a crossing is not a multiple of the identity: this
fails for `n = 2`, for the positive and for the negative crossing. -/
theorem partialTraceRight_braiding_two (positive : Bool) (c : RatFunc ℚ) :
    YangBaxter.partialTraceRight (RatFunc ℚ) (WeightRep (RatFunc ℚ) 2) (WeightRep (RatFunc ℚ) 2)
      (braiding positive 2 2 ∘ₗ LinearMap.lTensor (WeightRep (RatFunc ℚ) 2)
        (Matrix.toLin (weightBasis _ 2) (weightBasis _ 2)
          (Matrix.diagonal fun a => RatFunc.X ^ (2 * ((2 : ℤ) - 1 - 2 * (a : ℤ)))))) ≠ c • 1 := by
  intro h
  have h2 := fun i => congrArg (fun f => LinearMap.toMatrix (weightBasis _ 2) (weightBasis _ 2) f
    i i) h
  simp only [toMatrix_partialTraceRight_braiding, map_smul, LinearMap.toMatrix_one,
    Matrix.smul_apply, Matrix.one_apply, if_true, smul_eq_mul, mul_one] at h2
  have h3 := (h2 0).trans (h2 1).symm
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hb : (RatFunc.X : RatFunc ℚ) ^ 2 - (RatFunc.X ^ 2)⁻¹ ≠ 0 := by
    simpa [qBracket, zpow_neg] using qBracket_ne_zero one_ne_zero
  refine X_pow_ne_one (show 0 < 8 by norm_num) ?_
  cases positive
  · simp [Fin.sum_univ_two, braidingCoeff, fMinus, qBinom, qFalling, qBracket, div_self hb] at h3
    field_simp at h3
    linear_combination h3
  · simp [Fin.sum_univ_two, braidingCoeff, fPlus, qBinom, qFalling, qBracket, div_self hb] at h3
    field_simp at h3
    linear_combination h3

end ComplementaryLemmas
