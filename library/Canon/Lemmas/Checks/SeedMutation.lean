import Canon.Cluster.SemifieldSeed

/-!
# Seed mutation with normalized coefficient pairs

The source of the definition of seed mutation keeps two coefficients `p⁺` and `p⁻` with
`p⁺ ⊕ p⁻ = 1` for each cluster variable, where the library keeps their ratio.

## Main result

* `Checks.SeedMutation.eq_mutate_iff`: a seed is the mutation of another one exactly if it has the
  entries that the source prescribes: the exchange relation with the two coefficients, the rule for
  their ratios in its three cases, and the mutated matrix.
-/

namespace Checks.SeedMutation

open Cluster ClusterAlgebra SemifieldSeed

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {ι : Type*}

/-- The two coefficients of a normalized pair, from their ratio. -/
theorem normalized_eq {p q y : P} (h : p + q = 1) (hy : p / q = y) :
    q = (y + 1)⁻¹ ∧ p = y * (y + 1)⁻¹ := by
  have hq : y + 1 = q⁻¹ := by
    rw [← hy]
    calc p / q + 1 = p * q⁻¹ + q * q⁻¹ := by rw [div_eq_mul_inv, mul_inv_cancel]
      _ = q⁻¹ := by rw [← CoefficientSemifield.add_mul, h, one_mul]
  rw [hq, inv_inv, ← hy, div_mul_cancel]
  exact ⟨rfl, rfl⟩

variable [Fintype ι]

/-- A product over the positive exponents, written with truncated exponents. -/
theorem prod_filter_pos (x : ι → F) (b : ι → ℤ) :
    ∏ i with 0 < b i, x i ^ b i = ∏ i, x i ^ (b i).toNat := by
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs with h
  · conv_lhs => rw [← Int.toNat_of_nonneg h.le, zpow_natCast]
  · rw [Int.toNat_of_nonpos (not_lt.1 h), pow_zero]

/-- The right-hand side of the exchange relation with the two coefficients of a normalized pair. -/
theorem exchange_eq (S : SemifieldSeed P F ι) (k : ι) {p q : P} (h : p + q = 1)
    (hy : p / q = S.y k) :
    coeff p * ∏ i with 0 < S.B i k, S.x i ^ S.B i k +
        coeff q * ∏ i with S.B i k < 0, S.x i ^ (-S.B i k) =
      S.x k * S.exchangeVariable k := by
  obtain ⟨rfl, rfl⟩ := normalized_eq h hy
  have hneg : ∏ i with S.B i k < 0, S.x i ^ (-S.B i k) = ∏ i, S.x i ^ (-S.B i k).toNat := by
    rw [← prod_filter_pos]
    exact Finset.prod_congr (Finset.filter_congr fun i _ => by omega) fun _ _ => rfl
  have h2 : (coeff (S.y k + 1) : F) ≠ 0 := ((Group.isUnit _).map coeff).ne_zero
  have h3 := S.algebraicIndependent.ne_zero k
  have hinv : (coeff (S.y k + 1)⁻¹ : F) = (coeff (S.y k + 1))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel, map_one])
  rw [prod_filter_pos, hneg, map_mul, hinv, exchangeVariable]
  field_simp

variable [DecidableEq ι]

/-- **Seed mutation in the form of the source.** Let `p`, `q` and `p'`, `q'` be the normalized
coefficients of the seeds `S` and `T`. Then `T` is the mutation of `S` in the direction `k` exactly
if the cluster variables other than the one at `k` agree, the two at `k` satisfy the exchange
relation, the ratios of the coefficients obey the three rules, and the matrix of `T` is the
mutated matrix. -/
theorem eq_mutate_iff (S T : SemifieldSeed P F ι) (k : ι) {p q p' q' : ι → P}
    (h : ∀ j, p j + q j = 1) (hy : ∀ j, p j / q j = S.y j)
    (hy' : ∀ j, p' j / q' j = T.y j) :
    T = S.mutate k ↔
      (∀ i, i ≠ k → T.x i = S.x i) ∧
      S.x k * T.x k = coeff (p k) * ∏ i with 0 < S.B i k, S.x i ^ S.B i k +
        coeff (q k) * ∏ i with S.B i k < 0, S.x i ^ (-S.B i k) ∧
      (p' k / q' k = q k / p k ∧ ∀ j, j ≠ k →
        (0 ≤ S.B k j → p' j / q' j = p k ^ S.B k j * (p j / q j)) ∧
          (S.B k j ≤ 0 → p' j / q' j = q k ^ S.B k j * (p j / q j))) ∧
      ∀ i j, (T.B i j : ℚ) = if i = k ∨ j = k then -(S.B i j : ℚ)
        else S.B i j + (|(S.B i k : ℚ)| * S.B k j + S.B i k * |(S.B k j : ℚ)|) / 2 := by
  have hx : S.x k * T.x k = S.x k * S.exchangeVariable k ↔ T.x k = S.exchangeVariable k :=
    mul_right_inj' (S.algebraicIndependent.ne_zero k)
  have hk := normalized_eq (h k) (hy k)
  have hB : ∀ i j, (T.B i j : ℚ) = (if i = k ∨ j = k then -(S.B i j : ℚ)
        else S.B i j + (|(S.B i k : ℚ)| * S.B k j + S.B i k * |(S.B k j : ℚ)|) / 2) ↔
      T.B i j = (S.mutate k).B i j := fun i j => by
    have hd := Int.cast_div (two_dvd_exchangeTerm (S.B i k) (S.B k j)) (two_ne_zero (α := ℚ))
    rw [← Int.cast_inj (α := ℚ)]
    refine Eq.congr_right ?_
    simp only [mutate, matrixMutation, Matrix.of_apply, id_eq]
    split_ifs
    · push_cast
      rfl
    · push_cast at hd ⊢
      rw [hd]
  have hyk : p' k / q' k = q k / p k ↔ T.y k = (S.mutate k).y k := by
    have e : (S.mutate k).y k = (S.y k)⁻¹ := if_pos rfl
    rw [hy', ← inv_div, hy, e]
  have hyj : ∀ j, j ≠ k → (((0 ≤ S.B k j → p' j / q' j = p k ^ S.B k j * (p j / q j)) ∧
      (S.B k j ≤ 0 → p' j / q' j = q k ^ S.B k j * (p j / q j))) ↔
        T.y j = (S.mutate k).y j) := fun j hj => by
    have e : (S.mutate k).y j = S.y j * S.y k ^ max (S.B k j) 0 * (S.y k + 1) ^ (-S.B k j) :=
      if_neg hj
    rw [hy', hy, e, hk.1, hk.2, mul_zpow, inv_zpow, ← zpow_neg]
    rcases le_total 0 (S.B k j) with hb | hb
    · rw [max_eq_left hb]
      refine ⟨fun h' => (h'.1 hb).trans (by rw [mul_comm, mul_assoc]),
        fun h' => ⟨fun _ => ?_, fun hb' => ?_⟩⟩
      · rw [h', mul_comm _ (S.y j), mul_assoc]
      · have : S.B k j = 0 := le_antisymm hb' hb
        simp [h', this]
    · rw [max_eq_right hb, zpow_zero, mul_one]
      refine ⟨fun h' => (h'.2 hb).trans (mul_comm _ _), fun h' => ⟨fun hb' => ?_, fun _ => ?_⟩⟩
      · have : S.B k j = 0 := le_antisymm hb hb'
        simp [h', this]
      · rw [h', mul_comm]
  have hxk : (S.mutate k).x k = S.exchangeVariable k := Function.update_self _ _ _
  rw [exchange_eq S k (h k) (hy k), hx, hyk, ← hxk]
  simp only [hB]
  constructor
  · rintro rfl
    exact ⟨fun i hi => Function.update_of_ne hi _ _, rfl,
      ⟨rfl, fun j hj => (hyj j hj).2 rfl⟩, fun _ _ => rfl⟩
  · rintro ⟨h1, h2, ⟨h3, h4⟩, h5⟩
    refine SemifieldSeed.ext (funext fun i => ?_) (funext fun i => ?_) (Matrix.ext h5)
    · rcases eq_or_ne i k with rfl | hi
      · exact h2
      · exact (h1 i hi).trans (Function.update_of_ne hi _ _).symm
    · rcases eq_or_ne i k with rfl | hi
      · exact h3
      · exact (hyj i hi).1 (h4 i hi)

end Checks.SeedMutation
