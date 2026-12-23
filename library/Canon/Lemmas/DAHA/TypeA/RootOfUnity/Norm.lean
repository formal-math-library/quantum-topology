/-
The norms of the specialised Macdonald polynomials at roots of unity.
-/
import Canon.DAHA.TypeA.KnotOperator
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Alcove
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.WeightOrders
import Mathlib.Order.Interval.Finset.Fin

/-!
# The norm of a Macdonald polynomial is a weight

For a partition `μ` of the closed alcove the weight of the set of residues of its point, times the
norm of `P_μ` over that of `1`, is the weight of `t^(-ρ)` times the square of `P_μ(t^(-ρ))`.

## Main results

* `DAHA.TypeA.evalRho_mul_upperFactors_eq`: the value at `t^(-ρ)` as a product over the pairs.
* `DAHA.TypeA.macdonaldNormRatio_ne_zero`: the norm is not zero.
* `DAHA.TypeA.setWeight_mul_macdonaldNormRatio`, `DAHA.TypeA.setWeight_div_evalRho`: the weight
  of a set.
-/

noncomputable section

open Finset

namespace DAHA.TypeA

variable {K₀ K : Type*} [Field K₀] [Field K] {n M β : ℕ} {q v c : Kˣ} {c₀ v₀ : K₀ˣ}

/-- The exponent `μ_a - μ_b + β (b - a)` of a pair of indices. -/
def pairExponent (β : ℕ) (μ : YoungDiagram) (a b : ℕ) : ℤ :=
  (μ.rowLen a : ℤ) - μ.rowLen b + (β : ℤ) * ((b : ℤ) - a)

/-- The product over a row telescopes. -/
theorem prod_upperFactors_add_one (q : Kˣ) (β : ℕ) (a : ℤ) (i : ℕ) {L N : ℕ} (hLN : L ≤ N) :
    (1 - ((q ^ (a + (β : ℤ) * ((L : ℤ) - i)) : Kˣ) : K)) *
        ∏ j ∈ Ico L N, upperFactors q β (a + (β : ℤ) * ((j : ℤ) - i) + 1) =
      (1 - ((q ^ (a + (β : ℤ) * ((N : ℤ) - i)) : Kˣ) : K)) *
        ∏ j ∈ Ico L N, upperFactors q β (a + (β : ℤ) * ((j : ℤ) - i)) := by
  induction N, hLN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [prod_Ico_succ_top hN, prod_Ico_succ_top hN,
      show a + (β : ℤ) * (((N + 1 : ℕ) : ℤ) - i) = a + (β : ℤ) * ((N : ℤ) - i) + β by
        push_cast; ring]
    have h := upperFactors_add_one q β (a + (β : ℤ) * ((N : ℤ) - i))
    linear_combination upperFactors q β (a + (β : ℤ) * ((N : ℤ) - i) + 1) * ih +
      (∏ j ∈ Ico L N, upperFactors q β (a + (β : ℤ) * ((j : ℤ) - i))) * h

/-- The upper products of a row without its box in the first column. -/
theorem prod_upperFactors_removeColumn (q : Kˣ) (β : ℕ) (μ : YoungDiagram) {i N : ℕ}
    (hi : i < μ.colLen 0) (hN : μ.colLen 0 ≤ N) :
    (1 - ((q ^ ((μ.rowLen i : ℤ) - 1 + (β : ℤ) * ((μ.colLen 0 : ℤ) - i)) : Kˣ) : K)) *
        ∏ j ∈ Ico (i + 1) N, upperFactors q β (pairExponent β μ i j) =
      (1 - ((q ^ ((μ.rowLen i : ℤ) - 1 + (β : ℤ) * ((N : ℤ) - i)) : Kˣ) : K)) *
        ∏ j ∈ Ico (i + 1) N, upperFactors q β (pairExponent β (removeColumn μ) i j) := by
  have hpos := rowLen_pos_of_lt hi
  rw [← prod_Ico_consecutive _ (show i + 1 ≤ μ.colLen 0 by omega) hN,
    ← prod_Ico_consecutive _ (show i + 1 ≤ μ.colLen 0 by omega) hN]
  have hsame : ∀ j ∈ Ico (i + 1) (μ.colLen 0),
      upperFactors q β (pairExponent β (removeColumn μ) i j) =
        upperFactors q β (pairExponent β μ i j) := fun j hj => by
    have := rowLen_pos_of_lt (μ := μ) (mem_Ico.1 hj).2
    refine congrArg _ ?_
    simp only [pairExponent, rowLen_removeColumn]
    omega
  have hzero : ∀ j ∈ Ico (μ.colLen 0) N, μ.rowLen j = 0 := fun j hj => by
    by_contra hne
    have := YoungDiagram.mem_iff_lt_colLen.1
      (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne) : (j, 0) ∈ μ)
    have := (mem_Ico.1 hj).1
    omega
  have h1 : ∀ j ∈ Ico (μ.colLen 0) N, upperFactors q β (pairExponent β μ i j) =
      upperFactors q β ((μ.rowLen i : ℤ) - 1 + (β : ℤ) * ((j : ℤ) - i) + 1) := fun j hj => by
    refine congrArg _ ?_
    simp only [pairExponent, hzero j hj]
    ring
  have h2 : ∀ j ∈ Ico (μ.colLen 0) N, upperFactors q β (pairExponent β (removeColumn μ) i j) =
      upperFactors q β ((μ.rowLen i : ℤ) - 1 + (β : ℤ) * ((j : ℤ) - i)) := fun j hj => by
    refine congrArg _ ?_
    simp only [pairExponent, rowLen_removeColumn, hzero j hj, Nat.cast_sub hpos]
    simp
  rw [prod_congr rfl hsame, prod_congr rfl h1, prod_congr rfl h2]
  linear_combination (∏ j ∈ Ico (i + 1) (μ.colLen 0), upperFactors q β (pairExponent β μ i j)) *
    prod_upperFactors_add_one q β ((μ.rowLen i : ℤ) - 1) i hN

/-- The products over the boxes against the products over the pairs. -/
theorem boxValue_mul_upperFactors (hβ : v ^ 2 = q ^ β) {N : ℕ} :
    ∀ μ : YoungDiagram, μ.colLen 0 ≤ N →
      (boxValue q v μ).eval (((v : K) ^ 2) ^ N) *
          ∏ i ∈ range N, ∏ j ∈ Ico (i + 1) N, upperFactors q β (pairExponent β ⊥ i j) =
        (∏ i ∈ range N, (((v : K) ^ 2) ^ i) ^ μ.rowLen i) * boxNorm q v μ *
          ∏ i ∈ range N, ∏ j ∈ Ico (i + 1) N, upperFactors q β (pairExponent β μ i j) := by
  intro μ
  induction hm : μ.card using Nat.strong_induction_on generalizing μ with
  | _ m ih =>
    intro hN
    rcases Nat.eq_zero_or_pos (μ.colLen 0) with h0 | hpos
    · obtain rfl := eq_bot_of_colLen_eq_zero h0
      simp [boxValue, boxNorm, rowLen_bot]
    · subst hm
      set L := μ.colLen 0
      set ν := removeColumn μ
      have hcard := card_eq_colLen_add μ
      have hν := ih ν.card (show ν.card < μ.card by simp only [ν]; omega) ν rfl
        ((colLen_removeColumn_le μ).trans hN)
      set f : ℕ → K := fun i =>
        1 - ((q ^ ((μ.rowLen i : ℤ) - 1 + (β : ℤ) * ((N : ℤ) - i)) : Kˣ) : K)
      set g : ℕ → K := fun i =>
        1 - ((q ^ ((μ.rowLen i : ℤ) - 1 + (β : ℤ) * ((L : ℤ) - i)) : Kˣ) : K)
      set e : ℕ → K := fun i => ((q ^ (-((μ.rowLen i : ℤ) - 1)) : Kˣ) : K)
      have hv : ∀ l : ℕ, ((v : K) ^ 2) ^ l = ((q ^ ((β : ℤ) * l) : Kˣ) : K) := fun l => by
        rw [← Units.val_pow_eq_pow_val, hβ, ← Units.val_pow_eq_pow_val, ← pow_mul,
          ← zpow_natCast q (β * l)]
        norm_cast
      have hzero : ∀ i, L ≤ i → μ.rowLen i = 0 := fun i hi => by
        by_contra hne
        have := YoungDiagram.mem_iff_lt_colLen.1
          (YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hne) : (i, 0) ∈ μ)
        omega
      have hA : (boxValue q v μ).eval (((v : K) ^ 2) ^ N) =
          (boxValue q v ν).eval (((v : K) ^ 2) ^ N) *
            ∏ i ∈ range L, e i * (((v : K) ^ 2) ^ i * f i) := by
        rw [eval_boxValue_eq μ le_rfl, eval_boxValue_eq ν (colLen_removeColumn_le μ),
          ← prod_mul_distrib]
        refine prod_congr rfl fun i hi => ?_
        have := rowLen_pos_of_lt (mem_range.1 hi)
        obtain ⟨a, ha⟩ : ∃ a, μ.rowLen i = a + 1 := ⟨μ.rowLen i - 1, by omega⟩
        simp only [ν, rowLen_removeColumn, ha, Nat.add_sub_cancel, prod_range_succ, e, f]
        congr 1
        rw [hv, hv, ← mul_assoc, mul_sub, mul_one]
        refine congrArg₂ (· - ·) (congrArg (· * _) ?_) ?_
        · push_cast
          ring_nf
        · rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
          congr 2
          push_cast
          ring
      have hB : boxNorm q v μ = boxNorm q v ν * ∏ i ∈ range L, e i * g i := by
        rw [boxNorm_removeColumn, mul_comm]
        refine congrArg₂ (· * ·) rfl (prod_congr rfl fun i hi => ?_)
        have hi' := mem_range.1 hi
        simp only [e, g]
        rw [mul_sub, mul_one, hv, ← Units.val_mul, ← zpow_add, Nat.cast_sub hi'.le]
        congr 3
        ring
      have hsplit : ∀ F : ℕ → K, ∏ i ∈ range N, F i =
          (∏ i ∈ range L, F i) * ∏ i ∈ Ico L N, F i := fun F =>
        (prod_range_mul_prod_Ico F hN).symm
      have hT : (∏ i ∈ range N, (((v : K) ^ 2) ^ i) ^ μ.rowLen i) =
          (∏ i ∈ range N, (((v : K) ^ 2) ^ i) ^ ν.rowLen i) * ∏ i ∈ range L, ((v : K) ^ 2) ^ i := by
        rw [hsplit, hsplit fun i => (((v : K) ^ 2) ^ i) ^ ν.rowLen i, mul_right_comm,
          ← prod_mul_distrib]
        refine congrArg₂ (· * ·) (prod_congr rfl fun i hi => ?_) (prod_congr rfl fun i hi => ?_)
        · have := rowLen_pos_of_lt (mem_range.1 hi)
          rw [rowLen_removeColumn, ← pow_succ, Nat.sub_add_cancel this]
        · rw [rowLen_removeColumn, hzero i (mem_Ico.1 hi).1]
      have hH : (∏ i ∈ range L, f i) *
            ∏ i ∈ range N, ∏ j ∈ Ico (i + 1) N, upperFactors q β (pairExponent β ν i j) =
          (∏ i ∈ range L, g i) *
            ∏ i ∈ range N, ∏ j ∈ Ico (i + 1) N, upperFactors q β (pairExponent β μ i j) := by
        rw [hsplit, hsplit fun i => ∏ j ∈ Ico (i + 1) N, upperFactors q β (pairExponent β μ i j),
          ← mul_assoc, ← mul_assoc, ← prod_mul_distrib, ← prod_mul_distrib]
        refine congrArg₂ (· * ·) (prod_congr rfl fun i hi => ?_) (prod_congr rfl fun i hi => ?_)
        · exact (prod_upperFactors_removeColumn q β μ (mem_range.1 hi) hN).symm
        · refine prod_congr rfl fun j hj => congrArg _ ?_
          have h1 := hzero i (mem_Ico.1 hi).1
          have h2 := hzero j ((mem_Ico.1 hi).1.trans (by have := (mem_Ico.1 hj).1; omega))
          simp [pairExponent, ν, rowLen_removeColumn, h1, h2]
      rw [hA, hB, hT]
      simp only [prod_mul_distrib]
      linear_combination ((∏ i ∈ range L, e i) * (∏ i ∈ range L, ((v : K) ^ 2) ^ i) *
          ∏ i ∈ range L, f i) * hν +
        ((∏ i ∈ range L, e i) * (∏ i ∈ range L, ((v : K) ^ 2) ^ i) *
          (∏ i ∈ range N, (((v : K) ^ 2) ^ i) ^ ν.rowLen i) * boxNorm q v ν) * hH

/-- A product over the pairs of indices, row by row. -/
theorem prod_indexPairs_eq (n : ℕ) (f : ℕ → ℕ → K) :
    ∏ x ∈ indexPairs n, f x.1 x.2 =
      ∏ i ∈ range (n + 1), ∏ j ∈ Ico (i + 1) (n + 1), f i j := by
  rw [prod_finset_product (indexPairs n) univ Ioi (fun p => by simp [indexPairs]),
    ← Fin.prod_univ_eq_prod_range (fun i => ∏ j ∈ Ico (i + 1) (n + 1), f i j)]
  refine prod_congr rfl fun a _ => prod_nbij' (fun b => (b : ℕ))
    (fun j => if h : j < n + 1 then ⟨j, h⟩ else 0) (fun b hb => ?_) (fun j hj => ?_)
    (fun b _ => by simp [b.2]) (fun j hj => ?_) (fun b _ => rfl)
  · rw [mem_Ioi, Fin.lt_def] at hb
    exact mem_Ico.2 ⟨hb, b.2⟩
  · rw [mem_Ico] at hj
    simp only [dif_pos hj.2, mem_Ioi, Fin.lt_def]
    omega
  · simp only [dif_pos (mem_Ico.1 hj).2]

/-- The total difference of the parts over the pairs. -/
theorem sum_indexPairs_sub (n : ℕ) (f : Fin (n + 1) → ℤ) :
    ∑ x ∈ indexPairs n, (f x.1 - f x.2) = ∑ j : Fin (n + 1), ((n : ℤ) - 2 * (j : ℕ)) * f j := by
  rw [sum_sub_distrib,
    sum_finset_product (indexPairs n) univ Ioi (fun p => by simp [indexPairs]),
    sum_finset_product_right (indexPairs n) univ Iio (fun p => by simp [indexPairs])
      (f := fun x => f x.2), ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [sum_const, Fin.card_Ioi, Fin.card_Iio, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

/-- The value at `t^(-ρ)` of the product of all variables is `1`. -/
theorem evalRho_leadingProd_all (v : Kˣ) : evalRho v (leadingProd K n (n + 1)) = 1 := by
  have h : ∑ j : Fin (n + 1), (2 * (j : ℤ) - n) * 1 = 0 := by
    simp only [mul_one, sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun j => (j : ℤ))]
    have hs := sum_range_id_mul_two (n + 1)
    rw [Nat.add_sub_cancel] at hs
    have hs' := congrArg (Nat.cast : ℕ → ℤ) hs
    push_cast at hs'
    push_cast
    linarith
  rw [leadingProd_all_eq_mon]
  simp only [mul_one] at h
  simp [evalRho, mon, rhoScalar, h]

/-- The value at `t^(-ρ)` of a specialised Macdonald polynomial does not depend on the lift. -/
theorem specialised_macdonald_unique (h : IndependentParameters c₀ v₀) {μ : YoungDiagram}
    {P₀ P₀' : Laurent K₀ n} {P P' : Laurent K n} {d₀ d₀' : K₀} {d d' : K}
    (hP₀ : IsMacdonaldPolynomial (c₀ ^ 2) v₀ μ P₀)
    (hd : (d₀, d) ∈ parameterPairs c₀ v₀ c v) (hd0 : d ≠ 0)
    (hlift : LaurentLifts (parameterPairs c₀ v₀ c v) (d₀ • P₀) (d • P))
    (hP₀' : IsMacdonaldPolynomial (c₀ ^ 2) v₀ μ P₀')
    (hd' : (d₀', d') ∈ parameterPairs c₀ v₀ c v) (hd0' : d' ≠ 0)
    (hlift' : LaurentLifts (parameterPairs c₀ v₀ c v) (d₀' • P₀') (d' • P')) : P = P' := by
  obtain rfl := hP₀.unique h.sq hP₀'
  have h1 := hlift.smul hd'
  have h2 := hlift'.smul hd
  rw [smul_comm d₀' d₀] at h1
  have h3 := LaurentLifts.unique h h1 h2
  rw [smul_comm d' d, smul_right_inj hd0] at h3
  exact (smul_right_inj hd0').1 h3

/-- **The value at `t^(-ρ)` as a product over the pairs.** -/
theorem evalRho_mul_upperFactors_eq (h : IndependentParameters c₀ v₀) (hβ : 0 < β)
    (hq : IsPrimitiveRoot (c ^ 2) M) (ht : v ^ 2 = (c ^ 2) ^ β) :
    ∀ μ : YoungDiagram, μ.colLen 0 ≤ n + 1 → μ.rowLen 0 + β * (n + 1) ≤ M + μ.rowLen n →
      ∀ (P₀ : Laurent K₀ n) (P : Laurent K n) (d₀ : K₀) (d : K),
        IsMacdonaldPolynomial (c₀ ^ 2) v₀ μ P₀ → (d₀, d) ∈ parameterPairs c₀ v₀ c v → d ≠ 0 →
        LaurentLifts (parameterPairs c₀ v₀ c v) (d₀ • P₀) (d • P) →
        evalRho v P *
            ((v ^ (∑ x ∈ indexPairs n, ((μ.rowLen x.1 : ℤ) - μ.rowLen x.2)) : Kˣ) : K) *
            ∏ x ∈ indexPairs n, upperFactors (c ^ 2) β (pairExponent β ⊥ x.1 x.2) =
          ∏ x ∈ indexPairs n, upperFactors (c ^ 2) β (pairExponent β μ x.1 x.2) := by
  intro μ hn hk
  induction hm : μ.rowLen n generalizing μ with
  | zero =>
    intro P₀ P d₀ d hP₀ hd hd0 hlift
    obtain ⟨J₀, J, hJ, hJmac, -, -, -, hval, -, -⟩ :=
      exists_specialised_integralForm h c v μ hn
    have hne : boxNorm (c ^ 2) v μ ≠ 0 :=
      boxNorm_ne_zero_of_isPrimitiveRoot hβ hq ht (by
        have := Nat.mul_le_mul_left β hn
        omega)
    have hne₀ : boxNorm (c₀ ^ 2) v₀ μ ≠ 0 := fun h0 => by
      have := hJmac.monic
      simp [h0] at this
    obtain rfl : P = (boxNorm (c ^ 2) v μ)⁻¹ • J :=
      specialised_macdonald_unique h hP₀ hd hd0 hlift hJmac
        (boxNorm_mem_parameterPairs c₀ v₀ c v μ) hne
        (by rwa [smul_inv_smul₀ hne₀, smul_inv_smul₀ hne])
    have key := boxValue_mul_upperFactors (q := c ^ 2) ht μ hn
    rw [← prod_indexPairs_eq n fun i j => upperFactors (c ^ 2) β (pairExponent β ⊥ i j),
      ← prod_indexPairs_eq n fun i j => upperFactors (c ^ 2) β (pairExponent β μ i j)] at key
    have hw : ((v ^ (-((n : ℤ) * μ.card)) : Kˣ) : K) *
        ((v ^ (∑ x ∈ indexPairs n, ((μ.rowLen x.1 : ℤ) - μ.rowLen x.2)) : Kˣ) : K) *
        (∏ i ∈ range (n + 1), (((v : K) ^ 2) ^ i) ^ μ.rowLen i) = 1 := by
      have hc : μ.card = ∑ i ∈ range (n + 1), μ.rowLen i := by
        have h' := congrArg Multiplicative.toAdd (prod_cells_eq (M := Multiplicative ℕ) μ hn
          fun _ _ => Multiplicative.ofAdd 1)
        simpa using h'
      rw [prod_congr rfl fun i (_ : i ∈ range (n + 1)) =>
          show (((v : K) ^ 2) ^ i) ^ μ.rowLen i = (v : K) ^ (2 * (i * μ.rowLen i)) by
            rw [← pow_mul, ← pow_mul],
        prod_pow_eq_pow_sum, ← Units.val_pow_eq_pow_val, ← zpow_natCast v, ← Units.val_mul,
        ← Units.val_mul, ← zpow_add, ← zpow_add,
        sum_indexPairs_sub n fun j => (μ.rowLen j : ℤ),
        Fin.sum_univ_eq_sum_range (fun i => ((n : ℤ) - 2 * i) * μ.rowLen i), hc]
      convert Units.val_one (α := K)
      convert zpow_zero v
      push_cast
      rw [mul_sum, ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_eq_zero fun i _ => by ring
    rw [map_smul, hval, smul_eq_mul]
    refine mul_left_cancel₀ hne ?_
    linear_combination ((v ^ (-((n : ℤ) * μ.card)) : Kˣ) : K) *
        ((v ^ (∑ x ∈ indexPairs n, ((μ.rowLen x.1 : ℤ) - μ.rowLen x.2)) : Kˣ) : K) * key +
      (boxNorm (c ^ 2) v μ *
        ∏ x ∈ indexPairs n, upperFactors (c ^ 2) β (pairExponent β μ x.1 x.2)) * hw +
      (((v ^ (-((n : ℤ) * μ.card)) : Kˣ) : K) *
        (boxValue (c ^ 2) v μ).eval (((v : K) ^ 2) ^ (n + 1)) *
        ((v ^ (∑ x ∈ indexPairs n, ((μ.rowLen x.1 : ℤ) - μ.rowLen x.2)) : Kˣ) : K) *
        ∏ x ∈ indexPairs n, upperFactors (c ^ 2) β (pairExponent β ⊥ x.1 x.2)) *
        mul_inv_cancel₀ hne
  | succ m ih =>
    intro P₀ P d₀ d hP₀ hd hd0 hlift
    have hrow : ∀ j : Fin (n + 1), μ.rowLen j = (removeColumn μ).rowLen j + 1 := fun j => by
      have := μ.rowLen_anti j n j.is_le
      rw [rowLen_removeColumn]
      omega
    have hn' := (colLen_removeColumn_le μ).trans hn
    have hk' : (removeColumn μ).rowLen 0 + β * (n + 1) ≤ M + (removeColumn μ).rowLen n := by
      have := μ.rowLen_anti 0 n (Nat.zero_le n)
      rw [rowLen_removeColumn, rowLen_removeColumn]
      omega
    obtain ⟨Q₀, Q, e₀, e, hQ₀, he, he0, hQlift, -⟩ :=
      exists_specialised_macdonald h hβ hq ht (removeColumn μ) hn' hk'
    have hmac : IsMacdonaldPolynomial (c₀ ^ 2) v₀ μ (leadingProd K₀ n (n + 1) * Q₀) := by
      refine isMacdonaldPolynomial_of_eigen h.sq hn
        (fun i => by rw [map_mul, hQ₀.symmetric, simpleSwap_leadingProd_all]) ?_ ?_
      · have hpe : partitionExponent n μ =
            (fun _ => (1 : ℤ)) + partitionExponent n (removeColumn μ) := by
          funext j
          simp [partitionExponent, hrow, add_comm]
        rw [leadingProd_all_eq_mon, hpe, mon, AddMonoidAlgebra.coeff_single_mul_add, one_mul,
          hQ₀.monic]
      · rw [macdonaldOperator_leadingProd_mul, hQ₀.eigen, mul_smul_comm, smul_smul,
          macdonaldEigenvalue, macdonaldEigenvalue, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hrow, ← Units.val_mul, ← mul_assoc, ← pow_succ']
    obtain rfl : P = leadingProd K n (n + 1) * Q :=
      specialised_macdonald_unique h hP₀ hd hd0 hlift hmac he he0 (by
        rw [← mul_smul_comm e₀, ← mul_smul_comm e, leadingProd_all_eq_mon, leadingProd_all_eq_mon]
        exact (laurentLifts_mon _).mul hQlift)
    have hih := ih (removeColumn μ) hn' hk' (by rw [rowLen_removeColumn, hm, Nat.add_sub_cancel])
      Q₀ Q e₀ e hQ₀ he he0 hQlift
    have hd' : ∀ x : Fin (n + 1) × Fin (n + 1), ((removeColumn μ).rowLen x.1 : ℤ) -
        (removeColumn μ).rowLen x.2 = (μ.rowLen x.1 : ℤ) - μ.rowLen x.2 := fun x => by
      rw [hrow x.1, hrow x.2]
      push_cast
      ring
    simp only [pairExponent, hd'] at hih ⊢
    rwa [map_mul, evalRho_leadingProd_all, one_mul]

/-- The norm as quotients of upper and lower products. -/
theorem macdonaldNormRatio_eq (n β : ℕ) (q : Kˣ) (μ : YoungDiagram) :
    macdonaldNormRatio n β q μ =
      ((∏ x ∈ indexPairs n, upperFactors q β (pairExponent β μ x.1 x.2)) *
          ∏ x ∈ indexPairs n, lowerFactors q β (pairExponent β ⊥ x.1 x.2)) /
        ((∏ x ∈ indexPairs n, lowerFactors q β (pairExponent β μ x.1 x.2)) *
          ∏ x ∈ indexPairs n, upperFactors q β (pairExponent β ⊥ x.1 x.2)) := by
  rw [macdonaldNormRatio, ← prod_finset_product' (indexPairs n) univ Ioi
    (fun p => by simp [indexPairs]), ← prod_mul_distrib, ← prod_mul_distrib, ← prod_div_distrib]
  refine prod_congr rfl fun x _ => ?_
  simp [upperFactors, lowerFactors, pairExponent, rowLen_bot, prod_mul_distrib]

/-- The exponents of the pairs of a partition of the closed alcove lie inside the period. -/
theorem pairExponent_mem_range {μ : YoungDiagram}
    (hk : μ.rowLen 0 + β * (n + 1) ≤ M + μ.rowLen n) {x : Fin (n + 1) × Fin (n + 1)}
    (hx : x ∈ indexPairs n) :
    (β : ℤ) ≤ pairExponent β μ x.1 x.2 ∧ pairExponent β μ x.1 x.2 + β ≤ M := by
  have hx' : (x.1 : ℕ) < x.2 := (mem_filter.1 hx).2
  have h0 := μ.rowLen_anti 0 x.1 (Nat.zero_le _)
  have h1 := μ.rowLen_anti x.1 x.2 hx'.le
  have h2 := μ.rowLen_anti x.2 n x.2.is_le
  have h3 : (β : ℤ) * 1 ≤ (β : ℤ) * (((x.2 : ℕ) : ℤ) - (x.1 : ℕ)) :=
    mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg β)
  have h4 : (β : ℤ) * (((x.2 : ℕ) : ℤ) - (x.1 : ℕ)) ≤ (β : ℤ) * n :=
    mul_le_mul_of_nonneg_left (by have := x.2.is_le; omega) (Int.natCast_nonneg β)
  zify at hk h0 h1 h2
  rw [pairExponent]
  constructor <;> linarith

/-- **The norm is not zero on the closed alcove.** -/
theorem macdonaldNormRatio_ne_zero (hq : IsPrimitiveRoot q M) (hM : β * (n + 1) < M)
    {μ : YoungDiagram} (hk : μ.rowLen 0 + β * (n + 1) ≤ M + μ.rowLen n) :
    macdonaldNormRatio n β q μ ≠ 0 := by
  have h0 : (⊥ : YoungDiagram).rowLen 0 + β * (n + 1) ≤ M + (⊥ : YoungDiagram).rowLen n := by
    simp only [rowLen_bot]
    omega
  rw [macdonaldNormRatio_eq]
  refine div_ne_zero (mul_ne_zero ?_ ?_) (mul_ne_zero ?_ ?_) <;>
    refine prod_ne_zero_iff.2 fun x hx => ?_
  · exact upperFactors_ne_zero hq (pairExponent_mem_range hk hx).1 (pairExponent_mem_range hk hx).2
  · exact lowerFactors_ne_zero hq (pairExponent_mem_range h0 hx).1 (pairExponent_mem_range h0 hx).2
  · exact lowerFactors_ne_zero hq (pairExponent_mem_range hk hx).1 (pairExponent_mem_range hk hx).2
  · exact upperFactors_ne_zero hq (pairExponent_mem_range h0 hx).1 (pairExponent_mem_range h0 hx).2

/-- The partition with no part gives the point of `t^(-ρ)`. -/
theorem image_intCast_bot (n M β : ℕ) :
    (univ.image fun j : Fin (n + 1) =>
      (((β : ℤ) * (j : ℕ) - (⊥ : YoungDiagram).rowLen j : ℤ) : ZMod M)) =
      univ.image (rhoPoint n M β) := by
  refine image_congr fun j _ => ?_
  simp [rhoPoint, rowLen_bot]

/-- **The weight of the set of a partition times its norm.** -/
theorem setWeight_mul_macdonaldNormRatio [NeZero M] (h : IndependentParameters c₀ v₀) (hβ : 0 < β)
    (hq : IsPrimitiveRoot (c ^ 2) M) (ht : v ^ 2 = (c ^ 2) ^ β) (hM : β * (n + 1) < M)
    {μ : YoungDiagram} (hn : μ.colLen 0 ≤ n + 1)
    (hk : μ.rowLen 0 + β * (n + 1) ≤ M + μ.rowLen n) {P₀ : Laurent K₀ n} {P : Laurent K n}
    {d₀ : K₀} {d : K} (hP₀ : IsMacdonaldPolynomial (c₀ ^ 2) v₀ μ P₀)
    (hd : (d₀, d) ∈ parameterPairs c₀ v₀ c v) (hd0 : d ≠ 0)
    (hlift : LaurentLifts (parameterPairs c₀ v₀ c v) (d₀ • P₀) (d • P)) :
    setWeight (c ^ 2) β n (univ.image (partitionPoint n M β μ)) *
        macdonaldNormRatio n β (c ^ 2) μ =
      pointWeight (c ^ 2) β (rhoPoint n M β) * evalRho v P ^ 2 := by
  have hβM : β < M := lt_of_le_of_lt (Nat.le_mul_of_pos_right β (Nat.succ_pos n)) hM
  obtain ⟨C, hC⟩ := exists_setWeight_eq (q := c ^ 2) hq hβ hβM n
  set q := c ^ 2
  have h0 : (⊥ : YoungDiagram).rowLen 0 + β * (n + 1) ≤ M + (⊥ : YoungDiagram).rowLen n := by
    simp only [rowLen_bot]
    omega
  have hW : ∀ ν : YoungDiagram, ν.rowLen 0 + β * (n + 1) ≤ M + ν.rowLen n →
      setWeight q β n (univ.image (partitionPoint n M β ν)) =
        C * (((q ^ (-(β : ℤ) * ∑ x ∈ indexPairs n, pairExponent β ν x.1 x.2) : Kˣ) : K) *
          ((∏ x ∈ indexPairs n, upperFactors q β (pairExponent β ν x.1 x.2)) *
            ∏ x ∈ indexPairs n, lowerFactors q β (pairExponent β ν x.1 x.2))) := fun ν hν => by
    obtain ⟨σ, hσ⟩ := exists_perm_isAdmissiblePoint_partitionPoint hM hν
    rw [show partitionPoint n M β ν =
      fun j : Fin (n + 1) => (((β : ℤ) * (j : ℕ) - ν.rowLen j : ℤ) : ZMod M) from rfl, hC]
    · congr 1
      rw [← prod_mul_distrib, show ((q ^ (-(β : ℤ) * ∑ x ∈ indexPairs n,
          pairExponent β ν x.1 x.2) : Kˣ) : K) = ∏ x ∈ indexPairs n,
            ((q ^ (-(β : ℤ) * pairExponent β ν x.1 x.2) : Kˣ) : K) by
        rw [← Units.coe_prod, Finset.mul_sum]
        congr 1
        induction (indexPairs n) using Finset.induction with
        | empty => simp
        | insert a s ha ih => rw [sum_insert ha, prod_insert ha, zpow_add, ih],
        ← prod_mul_distrib]
      refine prod_congr rfl fun x _ => ?_
      rw [symmetricFactor, show (β : ℤ) * (x.2 : ℕ) - ν.rowLen x.2 -
        ((β : ℤ) * (x.1 : ℕ) - ν.rowLen x.1) = pairExponent β ν x.1 x.2 by rw [pairExponent]; ring]
    · intro a b hab
      have := hσ.le_val_sub (a := σ.symm a) (b := σ.symm b) fun e => hab (σ.symm.injective e)
      simpa [partitionPoint] using this
  have hbot : univ.image (partitionPoint n M β ⊥) = univ.image (rhoPoint n M β) :=
    image_intCast_bot n M β
  rw [← setWeight_rhoPoint hβ hM, ← hbot, hW μ hk, hW ⊥ h0, macdonaldNormRatio_eq]
  have key := evalRho_mul_upperFactors_eq h hβ hq ht μ hn hk P₀ P d₀ d hP₀ hd hd0 hlift
  set Hμ := ∏ x ∈ indexPairs n, upperFactors q β (pairExponent β μ x.1 x.2)
  set H₀ := ∏ x ∈ indexPairs n, upperFactors q β (pairExponent β ⊥ x.1 x.2) with hH₀
  set Lμ := ∏ x ∈ indexPairs n, lowerFactors q β (pairExponent β μ x.1 x.2) with hLμ
  set L₀ := ∏ x ∈ indexPairs n, lowerFactors q β (pairExponent β ⊥ x.1 x.2)
  set δ := ∑ x ∈ indexPairs n, ((μ.rowLen x.1 : ℤ) - μ.rowLen x.2) with hδ
  set σ₀ := ∑ x ∈ indexPairs n, pairExponent β ⊥ x.1 x.2 with hσ₀
  have hsum : ∑ x ∈ indexPairs n, pairExponent β μ x.1 x.2 = δ + σ₀ := by
    rw [hδ, hσ₀, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by simp [pairExponent, rowLen_bot]
  have hH0ne : H₀ ≠ 0 := prod_ne_zero_iff.2 fun x hx =>
    upperFactors_ne_zero hq (pairExponent_mem_range h0 hx).1 (pairExponent_mem_range h0 hx).2
  have hLne : Lμ ≠ 0 := prod_ne_zero_iff.2 fun x hx =>
    lowerFactors_ne_zero hq (pairExponent_mem_range hk hx).1 (pairExponent_mem_range hk hx).2
  have hvq : ((q ^ (-(β : ℤ) * (δ + σ₀)) : Kˣ) : K) * ((v ^ δ : Kˣ) : K) ^ 2 =
      ((q ^ (-(β : ℤ) * σ₀) : Kˣ) : K) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast (v ^ δ), zpow_comm,
      zpow_natCast v 2, ht, ← zpow_natCast q β, ← zpow_mul, ← zpow_add]
    congr 2
    ring
  rw [hsum, ← mul_div_assoc, eq_comm, eq_div_iff (mul_ne_zero hLne hH0ne), ← key]
  linear_combination -(C * evalRho v P ^ 2 * H₀ ^ 2 * Lμ * L₀) * hvq

/-- **The weight of the set of a partition over the value at `t^(-ρ)`.** -/
theorem setWeight_div_evalRho [NeZero M] (h : IndependentParameters c₀ v₀) (hβ : 0 < β)
    (hq : IsPrimitiveRoot (c ^ 2) M) (ht : v ^ 2 = (c ^ 2) ^ β) (hM : β * (n + 1) < M)
    {μ : YoungDiagram} (hn : μ.colLen 0 ≤ n + 1)
    (hk : μ.rowLen 0 + β * (n + 1) ≤ M + μ.rowLen n) {P₀ : Laurent K₀ n} {P : Laurent K n}
    {d₀ : K₀} {d : K} (hP₀ : IsMacdonaldPolynomial (c₀ ^ 2) v₀ μ P₀)
    (hd : (d₀, d) ∈ parameterPairs c₀ v₀ c v) (hd0 : d ≠ 0)
    (hlift : LaurentLifts (parameterPairs c₀ v₀ c v) (d₀ • P₀) (d • P)) (hP : evalRho v P ≠ 0) :
    setWeight (c ^ 2) β n (univ.image (partitionPoint n M β μ)) / evalRho v P =
      pointWeight (c ^ 2) β (rhoPoint n M β) *
        (evalRho v P / macdonaldNormRatio n β (c ^ 2) μ) := by
  rw [div_eq_iff hP, mul_div_assoc', div_mul_eq_mul_div,
    eq_div_iff (macdonaldNormRatio_ne_zero hq hM hk), mul_assoc, ← sq]
  exact setWeight_mul_macdonaldNormRatio h hβ hq ht hM hn hk hP₀ hd hd0 hlift

end DAHA.TypeA

end
