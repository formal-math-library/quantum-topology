/-
The norms of the Macdonald polynomials as products over boxes.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Norm

/-!
# The norms of the Macdonald polynomials as products over boxes

For `t = q^β` the norm of the Macdonald polynomial of `μ`, divided by that of `1`, is a product over
the pairs of rows and also a product over the boxes of `μ`.  The second form comes from the first by
telescoping along the rows.

## Main results

* `DAHA.TypeA.macdonaldNormRatio_ne_zero_of_pow_ne_one`: the norm is not zero.
* `DAHA.TypeA.macdonaldNormRatio_eq_prod_cells`: the norm as a product over the boxes.
-/

noncomputable section

open Finset

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n β : ℕ} {q : Kˣ}

/-- The products of a row over its boxes and over the rows below it. -/
theorem prod_row_mul_upperFactors (q : Kˣ) (β : ℕ) (s : ℤ) (μ : YoungDiagram) {i N : ℕ}
    (hN : μ.colLen 0 ≤ N) :
    (∏ c ∈ range (μ.rowLen i), (1 - ((q ^ (s + c + (β : ℤ) * ((N : ℤ) - i)) : Kˣ) : K))) *
        ∏ j ∈ Ico (i + 1) N, upperFactors q β (s + pairExponent β ⊥ i j) =
      (∏ c ∈ range (μ.rowLen i), (1 - ((q ^ (s + ((μ.rowLen i : ℤ) - c - 1) +
          (β : ℤ) * ((μ.colLen c : ℤ) - i)) : Kˣ) : K))) *
        ∏ j ∈ Ico (i + 1) N, upperFactors q β (s + pairExponent β μ i j) := by
  set e : ℕ → ℕ → ℤ := fun c j =>
    s + ((μ.rowLen i : ℤ) - c - (μ.rowLen j - c : ℕ)) + (β : ℤ) * ((j : ℤ) - i) with he
  have hstep : ∀ c < μ.rowLen i, (1 - ((q ^ (s + ((μ.rowLen i : ℤ) - c - 1) +
        (β : ℤ) * ((μ.colLen c : ℤ) - i)) : Kˣ) : K)) *
        ∏ j ∈ Ico (i + 1) N, upperFactors q β (e c j) =
      (1 - ((q ^ (s + ((μ.rowLen i : ℤ) - c - 1) + (β : ℤ) * ((N : ℤ) - i)) : Kˣ) : K)) *
        ∏ j ∈ Ico (i + 1) N, upperFactors q β (e (c + 1) j) := fun c hc => by
    have h1 : i + 1 ≤ μ.colLen c :=
      YoungDiagram.mem_iff_lt_colLen.1 (YoungDiagram.mem_iff_lt_rowLen.2 hc)
    have h2 : μ.colLen c ≤ N := (μ.colLen_anti 0 c (Nat.zero_le c)).trans hN
    rw [← prod_Ico_consecutive _ h1 h2, ← prod_Ico_consecutive _ h1 h2]
    have hsame : ∀ j ∈ Ico (i + 1) (μ.colLen c),
        upperFactors q β (e (c + 1) j) = upperFactors q β (e c j) := fun j hj => by
      have : c < μ.rowLen j := YoungDiagram.mem_iff_lt_rowLen.1
        (YoungDiagram.mem_iff_lt_colLen.2 (mem_Ico.1 hj).2)
      refine congrArg _ ?_
      simp only [he]
      omega
    have hzero : ∀ j ∈ Ico (μ.colLen c) N, μ.rowLen j ≤ c := fun j hj => by
      by_contra hne
      have := YoungDiagram.mem_iff_lt_colLen.1
        (YoungDiagram.mem_iff_lt_rowLen.2 (not_le.1 hne) : (j, c) ∈ μ)
      have := (mem_Ico.1 hj).1
      omega
    have h3 : ∀ j ∈ Ico (μ.colLen c) N, upperFactors q β (e c j) =
        upperFactors q β (s + ((μ.rowLen i : ℤ) - c - 1) + (β : ℤ) * ((j : ℤ) - i) + 1) :=
      fun j hj => by
        have := hzero j hj
        refine congrArg _ ?_
        simp only [he]
        omega
    have h4 : ∀ j ∈ Ico (μ.colLen c) N, upperFactors q β (e (c + 1) j) =
        upperFactors q β (s + ((μ.rowLen i : ℤ) - c - 1) + (β : ℤ) * ((j : ℤ) - i)) :=
      fun j hj => by
        have := hzero j hj
        refine congrArg _ ?_
        simp only [he]
        omega
    rw [prod_congr rfl hsame, prod_congr rfl h3, prod_congr rfl h4]
    linear_combination (∏ j ∈ Ico (i + 1) (μ.colLen c), upperFactors q β (e c j)) *
      prod_upperFactors_add_one q β (s + ((μ.rowLen i : ℤ) - c - 1)) i h2
  have hind : ∀ m ≤ μ.rowLen i, (∏ c ∈ range m, (1 - ((q ^ (s + ((μ.rowLen i : ℤ) - c - 1) +
        (β : ℤ) * ((μ.colLen c : ℤ) - i)) : Kˣ) : K))) *
        ∏ j ∈ Ico (i + 1) N, upperFactors q β (e 0 j) =
      (∏ c ∈ range m, (1 - ((q ^ (s + ((μ.rowLen i : ℤ) - c - 1) +
        (β : ℤ) * ((N : ℤ) - i)) : Kˣ) : K))) * ∏ j ∈ Ico (i + 1) N, upperFactors q β (e m j) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [prod_range_succ, prod_range_succ]
      linear_combination (1 - ((q ^ (s + ((μ.rowLen i : ℤ) - m - 1) +
        (β : ℤ) * ((μ.colLen m : ℤ) - i)) : Kˣ) : K)) * ih (by omega) +
        (∏ c ∈ range m, (1 - ((q ^ (s + ((μ.rowLen i : ℤ) - c - 1) +
          (β : ℤ) * ((N : ℤ) - i)) : Kˣ) : K))) * hstep m (by omega)
  have h := hind _ le_rfl
  have h0 : ∀ j ∈ Ico (i + 1) N,
      upperFactors q β (e 0 j) = upperFactors q β (s + pairExponent β μ i j) := fun j _ => by
    refine congrArg _ ?_
    simp only [he, pairExponent]
    omega
  have h1 : ∀ j ∈ Ico (i + 1) N,
      upperFactors q β (e (μ.rowLen i) j) = upperFactors q β (s + pairExponent β ⊥ i j) :=
    fun j hj => by
      have := μ.rowLen_anti i j (by have := (mem_Ico.1 hj).1; omega)
      refine congrArg _ ?_
      simp only [he, pairExponent, rowLen_bot]
      omega
  rw [prod_congr rfl h0, prod_congr rfl h1] at h
  rw [h, ← prod_range_reflect]
  refine congrArg (· * _) (prod_congr rfl fun c hc => ?_)
  have := mem_range.1 hc
  congr 3
  push_cast [Nat.cast_sub (show c ≤ μ.rowLen i - 1 by omega),
    Nat.cast_sub (show 1 ≤ μ.rowLen i by omega)]
  ring

/-- The lower product as an upper product. -/
theorem lowerFactors_eq_upperFactors (q : Kˣ) (β : ℕ) (d : ℤ) :
    (lowerFactors q β d : K) = upperFactors q β (1 - β + d) := by
  rw [lowerFactors, upperFactors, ← prod_range_reflect]
  refine prod_congr rfl fun m hm => ?_
  have := mem_range.1 hm
  congr 3
  push_cast [Nat.cast_sub (show m ≤ β - 1 by omega), Nat.cast_sub (show 1 ≤ β by omega)]
  ring

/-- A power of small exponent is not `1`. -/
theorem one_sub_zpow_ne_zero_of_pow_ne_one {M : ℕ} (hq : ∀ d : ℕ, 0 < d → d < M → q ^ d ≠ 1)
    {z : ℤ} (h0 : 0 < z) (h1 : z < M) : (1 : K) - ((q ^ z : Kˣ) : K) ≠ 0 := fun h => by
  rw [sub_eq_zero, eq_comm, Units.val_eq_one] at h
  lift z to ℕ using h0.le
  exact hq z (by omega) (by omega) (by simpa using h)

/-- The upper and lower products of the pairs are not zero. -/
theorem prod_factors_ne_zero {μ : YoungDiagram} {M : ℕ} (hM : μ.rowLen 0 + β * (n + 1) ≤ M)
    (hq : ∀ d : ℕ, 0 < d → d < M → q ^ d ≠ 1) :
    ∏ x ∈ indexPairs n, upperFactors q β (pairExponent β μ x.1 x.2) ≠ (0 : K) ∧
      ∏ x ∈ indexPairs n, lowerFactors q β (pairExponent β μ x.1 x.2) ≠ (0 : K) := by
  refine ⟨prod_ne_zero_iff.2 fun x hx => prod_ne_zero_iff.2 fun m hm => ?_,
    prod_ne_zero_iff.2 fun x hx => prod_ne_zero_iff.2 fun m hm => ?_⟩
  all_goals
    rw [mem_range] at hm
    have h := pairExponent_mem_range (β := β) (μ := μ) (M := M) (by omega) hx
    exact one_sub_zpow_ne_zero_of_pow_ne_one hq (by omega) (by omega)

/-- **The norm is not zero** if `q` is not a root of unity of small order. -/
theorem macdonaldNormRatio_ne_zero_of_pow_ne_one {μ : YoungDiagram}
    (hq : ∀ d : ℕ, 0 < d → d < μ.rowLen 0 + β * (n + 1) → q ^ d ≠ 1) :
    macdonaldNormRatio n β q μ ≠ 0 := by
  have h := prod_factors_ne_zero (K := K) le_rfl hq
  have h0 := prod_factors_ne_zero (K := K) (n := n) (β := β) (μ := ⊥) (by simp [rowLen_bot]) hq
  rw [macdonaldNormRatio_eq]
  exact div_ne_zero (mul_ne_zero h.1 h0.2) (mul_ne_zero h.2 h0.1)

/-- **The norm as a product over the boxes.** -/
theorem macdonaldNormRatio_eq_prod_cells {μ : YoungDiagram} (hβ : 0 < β) (hn : μ.colLen 0 ≤ n + 1)
    (hq : ∀ d : ℕ, 0 < d → d < μ.rowLen 0 + β * (n + 1) → q ^ d ≠ 1) :
    macdonaldNormRatio n β q μ = ∏ b ∈ μ.cells,
      ((1 - ((q : K) ^ β) ^ (μ.colLen b.2 - b.1 - 1) * (q : K) ^ (μ.rowLen b.1 - b.2)) /
        (1 - ((q : K) ^ β) ^ (μ.colLen b.2 - b.1) * (q : K) ^ (μ.rowLen b.1 - b.2 - 1)) *
        ((1 - ((q : K) ^ β) ^ (n + 1 - b.1) * (q : K) ^ b.2) /
          (1 - ((q : K) ^ β) ^ (n - b.1) * (q : K) ^ (b.2 + 1)))) := by
  have hrow : ∀ s : ℤ, (∏ b ∈ μ.cells, (1 - ((q ^ (s + b.2 +
        (β : ℤ) * (((n + 1 : ℕ) : ℤ) - b.1)) : Kˣ) : K))) *
        ∏ x ∈ indexPairs n, upperFactors q β (s + pairExponent β ⊥ x.1 x.2) =
      (∏ b ∈ μ.cells, (1 - ((q ^ (s + ((μ.rowLen b.1 : ℤ) - b.2 - 1) +
        (β : ℤ) * ((μ.colLen b.2 : ℤ) - b.1)) : Kˣ) : K))) *
        ∏ x ∈ indexPairs n, upperFactors q β (s + pairExponent β μ x.1 x.2) := fun s => by
    rw [prod_indexPairs_eq n fun i j => upperFactors q β (s + pairExponent β ⊥ i j),
      prod_indexPairs_eq n fun i j => upperFactors q β (s + pairExponent β μ i j),
      prod_cells_eq μ hn fun i j => (1 : K) - ((q ^ (s + j +
        (β : ℤ) * (((n + 1 : ℕ) : ℤ) - i)) : Kˣ) : K),
      prod_cells_eq μ hn fun i j => (1 : K) - ((q ^ (s + ((μ.rowLen i : ℤ) - j - 1) +
        (β : ℤ) * ((μ.colLen j : ℤ) - i)) : Kˣ) : K), ← prod_mul_distrib, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => prod_row_mul_upperFactors q β s μ hn
  have h0 := hrow 0
  have h1 := hrow (1 - β)
  simp only [zero_add] at h0
  simp only [← lowerFactors_eq_upperFactors] at h1
  have hpow : ∀ (k l : ℕ) (z : ℤ), (β : ℤ) * k + l = z →
      ((q : K) ^ β) ^ k * (q : K) ^ l = ((q ^ z : Kˣ) : K) := fun k l z h => by
    rw [← h, ← pow_mul, ← pow_add, ← Units.val_pow_eq_pow_val, ← zpow_natCast]
    push_cast
    rfl
  have hμ : ∀ b ∈ μ.cells, b.1 < μ.colLen b.2 ∧ b.2 < μ.rowLen b.1 ∧ b.1 < n + 1 ∧
      μ.colLen b.2 ≤ n + 1 ∧ μ.rowLen b.1 ≤ μ.rowLen 0 := fun b hb => by
    have h := YoungDiagram.mem_iff_lt_colLen.1 ((YoungDiagram.mem_cells _).1 hb)
    have h' := (μ.colLen_anti 0 b.2 (Nat.zero_le _)).trans hn
    exact ⟨h, YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 hb), by omega, h',
      μ.rowLen_anti 0 b.1 (Nat.zero_le _)⟩
  have hcell : ∀ b ∈ μ.cells,
      ((1 - ((q : K) ^ β) ^ (μ.colLen b.2 - b.1 - 1) * (q : K) ^ (μ.rowLen b.1 - b.2)) /
        (1 - ((q : K) ^ β) ^ (μ.colLen b.2 - b.1) * (q : K) ^ (μ.rowLen b.1 - b.2 - 1)) *
        ((1 - ((q : K) ^ β) ^ (n + 1 - b.1) * (q : K) ^ b.2) /
          (1 - ((q : K) ^ β) ^ (n - b.1) * (q : K) ^ (b.2 + 1)))) =
      (1 - ((q ^ (1 - (β : ℤ) + ((μ.rowLen b.1 : ℤ) - b.2 - 1) +
          (β : ℤ) * ((μ.colLen b.2 : ℤ) - b.1)) : Kˣ) : K)) /
        (1 - ((q ^ ((μ.rowLen b.1 : ℤ) - b.2 - 1 +
          (β : ℤ) * ((μ.colLen b.2 : ℤ) - b.1)) : Kˣ) : K)) *
        ((1 - ((q ^ ((b.2 : ℤ) + (β : ℤ) * (((n + 1 : ℕ) : ℤ) - b.1)) : Kˣ) : K)) /
          (1 - ((q ^ (1 - (β : ℤ) + b.2 +
            (β : ℤ) * (((n + 1 : ℕ) : ℤ) - b.1)) : Kˣ) : K))) := fun b hb => by
    obtain ⟨h2, h3, h4, -⟩ := hμ b hb
    rw [hpow _ _ _ ?_, hpow _ _ _ ?_, hpow _ _ _ ?_, hpow _ _ _ ?_] <;>
      push_cast [Nat.cast_sub h2.le, Nat.cast_sub h3.le, Nat.cast_sub h4.le,
        Nat.cast_sub (show b.1 ≤ n by omega), Nat.cast_sub (show 1 ≤ μ.colLen b.2 - b.1 by omega),
        Nat.cast_sub (show 1 ≤ μ.rowLen b.1 - b.2 by omega)] <;>
      ring
  rw [prod_congr rfl hcell, prod_mul_distrib, prod_div_distrib, prod_div_distrib,
    macdonaldNormRatio_eq, div_mul_div_comm, div_eq_div_iff]
  · linear_combination (∏ b ∈ μ.cells, (1 - ((q ^ (((μ.rowLen b.1 : ℤ) - b.2 - 1) +
        (β : ℤ) * ((μ.colLen b.2 : ℤ) - b.1)) : Kˣ) : K))) *
        (∏ x ∈ indexPairs n, upperFactors q β (pairExponent β μ x.1 x.2)) * h1 -
      (∏ b ∈ μ.cells, (1 - ((q ^ (1 - (β : ℤ) + ((μ.rowLen b.1 : ℤ) - b.2 - 1) +
        (β : ℤ) * ((μ.colLen b.2 : ℤ) - b.1)) : Kˣ) : K))) *
        (∏ x ∈ indexPairs n, lowerFactors q β (pairExponent β μ x.1 x.2)) * h0
  · exact mul_ne_zero (prod_factors_ne_zero le_rfl hq).2
      (prod_factors_ne_zero (μ := ⊥) (by simp [rowLen_bot]) hq).1
  · refine mul_ne_zero (prod_ne_zero_iff.2 fun b hb => ?_) (prod_ne_zero_iff.2 fun b hb => ?_) <;>
      obtain ⟨h2, h3, h4, h5, h6⟩ := hμ b hb <;>
      zify at hβ h2 h3 h4 h5 h6 <;>
      refine one_sub_zpow_ne_zero_of_pow_ne_one hq ?_ ?_ <;>
      push_cast <;>
      linarith [mul_nonneg hβ.le (sub_nonneg.2 (Int.add_one_le_iff.2 h2)),
        mul_nonneg hβ.le (sub_nonneg.2 (Int.lt_add_one_iff.1 h4)),
        mul_nonneg hβ.le (sub_nonneg.2 h5), mul_nonneg hβ.le (Int.natCast_nonneg b.1)]

end DAHA.TypeA

end
