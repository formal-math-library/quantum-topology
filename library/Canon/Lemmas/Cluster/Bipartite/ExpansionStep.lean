/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.LogCanonical
import Canon.Lemmas.Cluster.ExchangeType
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Mutation of a bipartite block

A set `J` of exchangeable labels is a bipartite block of an exchange matrix `B` for signs `ε`
when the neighbours in `J` of each `k ∈ J` occur with positive exponent in `u_k = ∏ X l ^ (ε k B l k)`
and have the opposite sign.  Mutating at all members of sign `1` keeps the block, reverses the
signs, and changes the `u_k` by the rule proved here.

## Main definitions

* `Cluster.mutateAlong`: the mutations along a list of labels.
* `Cluster.IsBipartiteBlock`, `Cluster.bipartiteVar`.
* `Cluster.IsPositiveFamily`: a family at which no subtraction-free polynomial vanishes.

## Main statements

* `Cluster.IsBipartiteBlock.mutateAlong_spec`.
* `Cluster.IsPositiveFamily.mutateAlong`.
-/

noncomputable section

namespace Cluster

open SkewSymmetrizableSeed Finset

variable {F : Type*} [Field F] {m : ℕ} {ex : Finset (Fin m)}

/-- The other members do not change in a mutation. -/
theorem mutationAt_fst_of_ne (k : ex) (X : Fin m → F) (B : Matrix (Fin m) ex ℤ) {l : Fin m}
    (h : l ≠ k) : (mutationAt k X B).1 l = X l :=
  Function.update_of_ne h _ _

/-- The matrix of a mutation. -/
theorem mutationAt_snd (k : ex) (X : Fin m → F) (B : Matrix (Fin m) ex ℤ) :
    (mutationAt k X B).2 = matrixMutation (fun j : ex => (j : Fin m)) B k :=
  rfl

/-- The mutations at the members of a list, from the first one on. -/
def mutateAlong (ks : List ex) (S : (Fin m → F) × Matrix (Fin m) ex ℤ) :
    (Fin m → F) × Matrix (Fin m) ex ℤ :=
  ks.foldl (fun U k => mutationAt k U.1 U.2) S

/-- No mutations. -/
@[simp]
theorem mutateAlong_nil (S : (Fin m → F) × Matrix (Fin m) ex ℤ) : mutateAlong [] S = S :=
  rfl

/-- One more mutation at the end. -/
@[simp]
theorem mutateAlong_concat (ks : List ex) (k : ex) (S : (Fin m → F) × Matrix (Fin m) ex ℤ) :
    mutateAlong (ks ++ [k]) S = mutationAt k (mutateAlong ks S).1 (mutateAlong ks S).2 := by
  simp [mutateAlong]

/-- Two lists in succession. -/
theorem mutateAlong_append (ks ls : List ex) (S : (Fin m → F) × Matrix (Fin m) ex ℤ) :
    mutateAlong (ks ++ ls) S = mutateAlong ls (mutateAlong ks S) :=
  List.foldl_append

/-- A list of mutations leads to a reachable pair. -/
theorem labelledReachable_mutateAlong (ks : List ex) (S : (Fin m → F) × Matrix (Fin m) ex ℤ) :
    LabelledReachable S (mutateAlong ks S) := by
  induction ks using List.reverseRecOn with
  | nil => exact .refl
  | append_singleton ks k ih =>
    rw [mutateAlong_concat]
    exact ih.tail ⟨k, rfl⟩

/-- The members at the labels that are not mutated stay. -/
theorem mutateAlong_fst_of_notMem {ks : List ex} (S : (Fin m → F) × Matrix (Fin m) ex ℤ)
    {l : Fin m} (h : ∀ k ∈ ks, (k : Fin m) ≠ l) : (mutateAlong ks S).1 l = S.1 l := by
  induction ks using List.reverseRecOn with
  | nil => rfl
  | append_singleton ks k ih =>
    rw [mutateAlong_concat, mutationAt_fst_of_ne _ _ _ (h k (by simp)).symm,
      ih fun i hi => h i (by simp [hi])]

/-- The product `∏ X l ^ (ε k * B l k)`. -/
def bipartiteVar (ε : ex → ℤ) (S : (Fin m → F) × Matrix (Fin m) ex ℤ) (k : ex) : F :=
  ∏ l, S.1 l ^ (ε k * S.2 l k)

/-- The opposite signs give the inverse product. -/
theorem bipartiteVar_neg (ε : ex → ℤ) (S : (Fin m → F) × Matrix (Fin m) ex ℤ) (k : ex) :
    bipartiteVar (-ε) S k = (bipartiteVar ε S k)⁻¹ := by
  simp [bipartiteVar, ← Finset.prod_inv_distrib, ← zpow_neg]

/-- The monomial of the negative exponents of `bipartiteVar`. -/
def coefficientPart (ε : ex → ℤ) (S : (Fin m → F) × Matrix (Fin m) ex ℤ) (k : ex) : F :=
  ∏ l, S.1 l ^ (-(ε k * S.2 l k)).toNat

/-- The labels of `J` form a bipartite block for the signs `ε` and the multiplicities `a`. -/
structure IsBipartiteBlock (a : ex → ex → ℕ) (J : Finset ex) (ε : ex → ℤ)
    (B : Matrix (Fin m) ex ℤ) : Prop where
  /-- The signs. -/
  sign : ∀ k ∈ J, ε k = 1 ∨ ε k = -1
  /-- The neighbours in the block occur positively. -/
  entry : ∀ k ∈ J, ∀ l ∈ J, ε k * B l k = a l k
  /-- The multiplicities are symmetric. -/
  symm : ∀ k ∈ J, ∀ l ∈ J, a l k = a k l
  /-- Neighbours have opposite signs. -/
  opposite : ∀ k ∈ J, ∀ l ∈ J, a l k ≠ 0 → ε l = -ε k

namespace IsBipartiteBlock

variable {a : ex → ex → ℕ} {J : Finset ex} {ε : ex → ℤ} {B : Matrix (Fin m) ex ℤ}

/-- A smaller set is a block. -/
theorem mono (h : IsBipartiteBlock a J ε B) {J' : Finset ex} (hJ : J' ⊆ J) :
    IsBipartiteBlock a J' ε B :=
  ⟨fun k hk => h.sign k (hJ hk), fun k hk l hl => h.entry k (hJ hk) l (hJ hl),
    fun k hk l hl => h.symm k (hJ hk) l (hJ hl),
    fun k hk l hl => h.opposite k (hJ hk) l (hJ hl)⟩

/-- Labels of the same sign are not joined. -/
theorem eq_zero_of_sign_eq (h : IsBipartiteBlock a J ε B) {k l : ex} (hk : k ∈ J) (hl : l ∈ J)
    (he : ε l = ε k) : a l k = 0 := by
  by_contra h0
  have := h.opposite k hk l hl h0
  rcases h.sign k hk with h1 | h1 <;> omega

/-- The entries of the block. -/
theorem apply_eq (h : IsBipartiteBlock a J ε B) {k l : ex} (hk : k ∈ J) (hl : l ∈ J) :
    B l k = ε k * a l k := by
  rw [← h.entry k hk l hl, ← mul_assoc]
  rcases h.sign k hk with h1 | h1 <;> rw [h1] <;> ring

/-- The entries between labels of the same sign vanish. -/
theorem apply_eq_zero (h : IsBipartiteBlock a J ε B) {k l : ex} (hk : k ∈ J) (hl : l ∈ J)
    (he : ε l = ε k) : B l k = 0 := by
  rw [h.apply_eq hk hl, h.eq_zero_of_sign_eq hk hl he, Nat.cast_zero, mul_zero]

end IsBipartiteBlock

/-! ### One mutation -/

section Step

variable (X : Fin m → F) (B : Matrix (Fin m) ex ℤ) (ε : ex → ℤ) {i k : ex}

/-- A column with a zero in the row of the mutated label does not change. -/
theorem matrixMutation_col_of_eq_zero (hki : k ≠ i) (h0 : B i k = 0) (l : Fin m) :
    (mutationAt i X B).2 l k = B l k := by
  rw [mutationAt_snd]
  rcases eq_or_ne l (i : Fin m) with rfl | hl
  · rw [matrixMutation_of_eq _ B i _ k (Or.inl rfl), h0, neg_zero]
  · rw [matrixMutation_of_ne _ B i l k hl hki, h0]
    simp

/-- The product of a column with a zero in the row of the mutated label does not change. -/
theorem bipartiteVar_mutationAt_of_eq_zero (hki : k ≠ i) (h0 : B i k = 0) :
    bipartiteVar ε (mutationAt i X B) k = bipartiteVar ε (X, B) k := by
  refine prod_congr rfl fun l _ => ?_
  rw [matrixMutation_col_of_eq_zero X B hki h0 l]
  rcases eq_or_ne l (i : Fin m) with rfl | hl
  · simp [h0]
  · rw [mutationAt_fst_of_ne _ _ _ hl]

/-- The product of the mutated label is inverted. -/
theorem bipartiteVar_mutationAt_self (h0 : B i i = 0) :
    bipartiteVar ε (mutationAt i X B) i = (bipartiteVar ε (X, B) i)⁻¹ := by
  rw [bipartiteVar, bipartiteVar, ← Finset.prod_inv_distrib]
  refine prod_congr rfl fun l _ => ?_
  rw [mutationAt_snd, matrixMutation_of_eq _ B i l i (Or.inr rfl), mul_neg]
  rcases eq_or_ne l (i : Fin m) with rfl | hl
  · simp [h0]
  · rw [mutationAt_fst_of_ne _ _ _ hl, zpow_neg]

variable {X B ε}

/-- The new member in terms of the product of the mutated label. -/
theorem mutationAt_fst_self (hX : ∀ l, X l ≠ 0) (hε : ε i = 1 ∨ ε i = -1) :
    (mutationAt i X B).1 i = coefficientPart ε (X, B) i * (1 + bipartiteVar ε (X, B) i) / X i := by
  rw [mutationAt]
  dsimp only
  rw [Function.update_self, coefficientPart, bipartiteVar, mul_add, mul_one, ← prod_mul_distrib]
  congr 1
  rcases hε with h | h
  · rw [h, add_comm]
    congr 1
    · exact prod_congr rfl fun l _ => by simp
    · refine prod_congr rfl fun l _ => ?_
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hX l)]
      congr 1
      simp only [one_mul]
      omega
  · rw [h]
    congr 1
    · exact prod_congr rfl fun l _ => by simp
    · refine prod_congr rfl fun l _ => ?_
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hX l)]
      congr 1
      simp only [neg_mul, one_mul, neg_neg]
      omega

/-- The product of a neighbour of opposite sign. -/
theorem bipartiteVar_mutationAt (hX : ∀ l, X l ≠ 0) (hε : ε i = 1 ∨ ε i = -1)
    (hopp : ε k = -ε i) (hki : k ≠ i) (h0 : B i i = 0) {c : ℕ} (hc : ε k * B i k = c)
    (hu : 1 + bipartiteVar ε (X, B) i ≠ 0) :
    bipartiteVar ε (mutationAt i X B) k =
      bipartiteVar ε (X, B) k / (1 + bipartiteVar ε (X, B) i) ^ c := by
  have hk : ε k = 1 ∨ ε k = -1 := by omega
  have hb : B i k = ε k * c := by
    rw [← hc, ← mul_assoc]
    rcases hk with h | h <;> rw [h] <;> ring
  set D := coefficientPart ε (X, B) i with hD
  have hne : D ≠ 0 := prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hX l)
  have hDc : D ^ c = ∏ l ∈ univ.erase (i : Fin m), X l ^ ((c : ℤ) * (-(ε i * B l i)).toNat) := by
    rw [hD, coefficientPart,
      ← Finset.prod_erase univ (f := fun l => X l ^ (-(ε i * B l i)).toNat) (a := (i : Fin m))
        (by simp [h0]), ← prod_pow]
    exact prod_congr rfl fun l _ => by rw [← pow_mul, ← zpow_natCast, mul_comm]; norm_cast
  rw [bipartiteVar, bipartiteVar, ← mul_prod_erase univ _ (mem_univ (i : Fin m)),
    mutationAt_fst_self hX hε, ← hD,
    ← mul_prod_erase univ (fun l => X l ^ (ε k * B l k)) (mem_univ (i : Fin m))]
  have hrow : ε k * (mutationAt i X B).2 i k = -(c : ℤ) := by
    rw [mutationAt_snd, matrixMutation_of_eq _ B i _ k (Or.inl rfl), mul_neg, hc]
  have hrest : ∀ l ∈ univ.erase (i : Fin m), (mutationAt i X B).1 l ^
      (ε k * (mutationAt i X B).2 l k) =
      X l ^ (ε k * B l k) * X l ^ ((c : ℤ) * (-(ε i * B l i)).toNat) := by
    intro l hl
    rw [← zpow_add₀ (hX l), mutationAt_snd, mutationAt_fst_of_ne _ _ _ (ne_of_mem_erase hl),
      matrixMutation_of_ne _ B i l k (ne_of_mem_erase hl) hki]
    congr 1
    rw [Int.toNat_eq_max, hb]
    rcases hk with h | h
    · have hi : ε i = -1 := by omega
      rw [h, hi, max_eq_right (a := -(1 * (c : ℤ))) (by omega)]
      ring_nf
    · have hi : ε i = 1 := by omega
      rw [h, hi, max_eq_left (a := -(-1 * (c : ℤ))) (by omega)]
      have := max_zero_sub_max_neg_zero (B l i)
      linear_combination (norm := (ring_nf)) (c : ℤ) * this
  rw [prod_congr rfl hrest, prod_mul_distrib, ← hDc, hrow, hc, zpow_neg, zpow_natCast,
    zpow_natCast, div_pow, mul_pow]
  have := hX (i : Fin m)
  field_simp

end Step

/-! ### Mutation at all members of sign one -/

/-- The members of sign one of a block. -/
def plusPart (J : Finset ex) (ε : ex → ℤ) : Finset ex :=
  J.filter fun k => ε k = 1

/-- The invariant of the mutations at some of the members of sign one. -/
theorem IsBipartiteBlock.mutateAlong_spec {a : ex → ex → ℕ} {J : Finset ex} {ε : ex → ℤ}
    {B : Matrix (Fin m) ex ℤ} (h : IsBipartiteBlock a J ε B) {X : Fin m → F} (hX : ∀ l, X l ≠ 0)
    (hu : ∀ k ∈ J, 1 + bipartiteVar ε (X, B) k ≠ 0) {w : List ex} (hw : w.Nodup)
    (hwT : ∀ k ∈ w, k ∈ plusPart J ε) :
    (∀ k ∈ J, ∀ l ∈ J, (mutateAlong w (X, B)).2 l k = if l ∈ w ∨ k ∈ w then -B l k else B l k) ∧
    (∀ k ∈ plusPart J ε, k ∉ w → ∀ l, (mutateAlong w (X, B)).2 l k = B l k) ∧
    (∀ k ∈ J, bipartiteVar ε (mutateAlong w (X, B)) k = if k ∈ w then (bipartiteVar ε (X, B) k)⁻¹
      else bipartiteVar ε (X, B) k / ∏ i ∈ w.toFinset, (1 + bipartiteVar ε (X, B) i) ^ a i k) ∧
    (∀ k ∈ w, (mutateAlong w (X, B)).1 k =
      coefficientPart ε (X, B) k * (1 + bipartiteVar ε (X, B) k) / X k) ∧
    ∀ l, (mutateAlong w (X, B)).1 l ≠ 0 := by
  induction w using List.reverseRecOn with
  | nil => simp [hX]
  | append_singleton w i ih =>
    rw [List.nodup_append] at hw
    have hiw : i ∉ w := fun hi => hw.2.2 i hi i (by simp) rfl
    have hiT : i ∈ plusPart J ε := hwT i (by simp)
    obtain ⟨hiJ, hie⟩ := mem_filter.1 hiT
    have hwT' : ∀ k ∈ w, k ∈ plusPart J ε := fun k hk => hwT k (by simp [hk])
    obtain ⟨hA, hB, hC, hD, hne⟩ := ih hw.1 hwT'
    set S := mutateAlong w (X, B) with hS
    rw [mutateAlong_concat, ← hS]
    have hwa : ∀ k ∈ w, a k i = 0 ∧ a i k = 0 ∧ k ∈ J ∧ B k i = 0 := fun k hk => by
      obtain ⟨hkJ, hke⟩ := mem_filter.1 (hwT' k hk)
      exact ⟨h.eq_zero_of_sign_eq hiJ hkJ (hke.trans hie.symm),
        h.eq_zero_of_sign_eq hkJ hiJ (hie.trans hke.symm), hkJ,
        h.apply_eq_zero hiJ hkJ (hke.trans hie.symm)⟩
    have hii : S.2 i i = 0 := by rw [hB i hiT hiw, h.apply_eq_zero hiJ hiJ rfl]
    have hui : bipartiteVar ε S i = bipartiteVar ε (X, B) i := by
      rw [hC i hiJ, if_neg hiw, prod_eq_one fun k hk => by
        rw [(hwa k (List.mem_toFinset.1 hk)).1, pow_zero], div_one]
    have hDi : coefficientPart ε S i = coefficientPart ε (X, B) i := by
      refine prod_congr rfl fun l _ => ?_
      rw [hB i hiT hiw l]
      by_cases hl : ∃ k ∈ w, (k : Fin m) = l
      · obtain ⟨k, hk, rfl⟩ := hl
        simp [(hwa k hk).2.2.2]
      · rw [hS, mutateAlong_fst_of_notMem _ (ks := w) fun k hk e => hl ⟨k, hk, e⟩]
    have hrow : ∀ k ∈ J, k ∉ w → S.2 i k = B i k := fun k hk hkw => by
      rw [hA k hk i hiJ, if_neg (not_or.2 ⟨hiw, hkw⟩)]
    refine ⟨fun k hk l hl => ?_, fun k hk hkw l => ?_, fun k hk => ?_, fun k hk => ?_, fun l => ?_⟩
    · simp only [List.mem_append, List.mem_singleton]
      rcases eq_or_ne l i with rfl | hli
      · rw [mutationAt_snd, matrixMutation_of_eq _ S.2 l _ k (Or.inl rfl), hA k hk l hl]
        by_cases hkw : k ∈ w
        · rw [if_pos (Or.inr hkw), if_pos (Or.inl (Or.inr rfl)), (hwa k hkw).2.1 |> fun e =>
            show B l k = 0 by rw [h.apply_eq hk hl, e]; simp]
          simp
        · rw [if_neg (not_or.2 ⟨hiw, hkw⟩), if_pos (Or.inl (Or.inr rfl))]
      rcases eq_or_ne k i with rfl | hki
      · rw [mutationAt_snd, matrixMutation_of_eq _ S.2 k _ k (Or.inr rfl), hB k hiT hiw,
          if_pos (Or.inr (Or.inr rfl))]
      rw [mutationAt_snd, matrixMutation_of_ne _ S.2 i _ k (Subtype.coe_injective.ne hli) hki,
        hB i hiT hiw, show S.2 i k = if k ∈ w then -B i k else B i k by
          rw [hA k hk i hiJ]; simp [hiw], hA k hk l hl]
      simp only [hli, hki, or_false]
      rw [add_assoc, add_eq_left]
      by_cases hkT : ε k = 1
      · have : B i k = 0 := h.apply_eq_zero hk hiJ (hie.trans hkT.symm)
        simp [this]
      by_cases hlT : ε l = 1
      · have : B l i = 0 := h.apply_eq_zero hiJ hl (hlT.trans hie.symm)
        simp [this]
      have hkw : k ∉ w := fun hkw => hkT (mem_filter.1 (hwT' k hkw)).2
      have hke : ε k = -1 := (h.sign k hk).resolve_left hkT
      rw [if_neg hkw, h.apply_eq hiJ hl, h.apply_eq hk hiJ, hie, hke, one_mul, neg_one_mul,
        neg_neg, max_eq_left (Nat.cast_nonneg _), max_eq_left (Nat.cast_nonneg _)]
      ring
    · simp only [List.mem_append, List.mem_singleton, not_or] at hkw
      obtain ⟨hkJ, hke⟩ := mem_filter.1 hk
      rw [matrixMutation_col_of_eq_zero _ _ hkw.2 (by
        rw [hB k hk hkw.1, h.apply_eq_zero hkJ hiJ (hie.trans hke.symm)]) l, hB k hk hkw.1 l]
    · simp only [List.mem_append, List.mem_singleton]
      rcases eq_or_ne k i with rfl | hki
      · rw [if_pos (Or.inr rfl), bipartiteVar_mutationAt_self _ _ _ hii, Prod.mk.eta, hui]
      by_cases hkw : k ∈ w
      · rw [if_pos (Or.inl hkw), bipartiteVar_mutationAt_of_eq_zero _ _ _ hki, Prod.mk.eta,
          hC k hk, if_pos hkw]
        rw [hA k hk i hiJ, if_pos (Or.inr hkw), h.apply_eq hk hiJ, (hwa k hkw).2.1]
        simp
      rw [if_neg (by simp [hkw, hki]), List.toFinset_append, prod_union (by simp [hiw]),
        show ([i] : List ex).toFinset = {i} from rfl, prod_singleton, ← div_div]
      by_cases ha : a i k = 0
      · rw [ha, pow_zero, div_one, bipartiteVar_mutationAt_of_eq_zero _ _ _ hki, Prod.mk.eta,
          hC k hk, if_neg hkw]
        rw [hrow k hk hkw, h.apply_eq hk hiJ, ha]
        simp
      · have hopp := h.opposite k hk i hiJ ha
        rw [bipartiteVar_mutationAt hne (Or.inl hie) (by omega) hki hii
          (by rw [hrow k hk hkw, h.entry k hk i hiJ]) (by rw [Prod.mk.eta, hui]; exact hu i hiJ),
          Prod.mk.eta, hui, hC k hk, if_neg hkw]
    · rcases eq_or_ne k i with rfl | hki
      · rw [mutationAt_fst_self hne (Or.inl hie), Prod.mk.eta, hui, hDi, hS,
          mutateAlong_fst_of_notMem _ fun j hj e => hiw (by rwa [Subtype.coe_injective e] at hj)]
      · rw [mutationAt_fst_of_ne _ _ _ (Subtype.coe_injective.ne hki)]
        exact hD k (by simpa [hki] using hk)
    · rcases eq_or_ne l (i : Fin m) with rfl | hl
      · rw [mutationAt_fst_self hne (Or.inl hie), Prod.mk.eta, hui, hDi]
        exact div_ne_zero (mul_ne_zero (prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hX l))
          (hu i hiJ)) (hne i)
      · rw [mutationAt_fst_of_ne _ _ _ hl]
        exact hne l

/-! ### Families at which no subtraction-free polynomial vanishes -/

/-- No non-zero polynomial with natural coefficients vanishes at the family. -/
def IsPositiveFamily (X : Fin m → F) : Prop :=
  ∀ p : MvPolynomial (Fin m) ℕ, p ≠ 0 → MvPolynomial.aeval X p ≠ 0

/-- The quotients of two such polynomials at the family. -/
private def IsPositiveAt (X : Fin m → F) (z : F) : Prop :=
  ∃ p q : MvPolynomial (Fin m) ℕ, p ≠ 0 ∧ q ≠ 0 ∧
    z * MvPolynomial.aeval X q = MvPolynomial.aeval X p

namespace IsPositiveFamily

open MvPolynomial

variable {X : Fin m → F}

/-- The members are not zero. -/
theorem ne_zero (h : IsPositiveFamily X) (l : Fin m) : X l ≠ 0 := by
  simpa using h (MvPolynomial.X l) (MvPolynomial.X_ne_zero l)

private theorem add_ne {p q : MvPolynomial (Fin m) ℕ} (hp : p ≠ 0) : p + q ≠ 0 := by
  intro h0
  refine hp (MvPolynomial.ext _ _ fun d => ?_)
  have hd := congrArg (coeff d) h0
  rw [coeff_add, coeff_zero] at hd
  rw [coeff_zero]
  omega

/-- One plus a Laurent monomial is not zero. -/
theorem one_add_prod_zpow_ne_zero (h : IsPositiveFamily X) (e : Fin m → ℤ) :
    1 + ∏ l, X l ^ e l ≠ 0 := by
  intro h0
  refine h ((∏ l, MvPolynomial.X l ^ (-e l).toNat) + ∏ l, MvPolynomial.X l ^ (e l).toNat)
    (add_ne (prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (X_ne_zero l))) ?_
  have hsplit : ∏ l, X l ^ (e l).toNat = (∏ l, X l ^ (-e l).toNat) * ∏ l, X l ^ e l := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun l _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (h.ne_zero l)]
    congr 1
    omega
  simp only [map_add, map_prod, map_pow, aeval_X]
  rw [hsplit]
  linear_combination (∏ l, X l ^ (-e l).toNat) * h0

private theorem positiveAt_mul {z z' : F} (hz : IsPositiveAt X z) (hz' : IsPositiveAt X z') :
    IsPositiveAt X (z * z') := by
  obtain ⟨p, q, hp, hq, e⟩ := hz
  obtain ⟨p', q', hp', hq', e'⟩ := hz'
  exact ⟨p * p', q * q', mul_ne_zero hp hp', mul_ne_zero hq hq',
    by rw [map_mul, map_mul, ← e, ← e']; ring⟩

private theorem positiveAt_pow {z : F} (hz : IsPositiveAt X z) (n : ℕ) :
    IsPositiveAt X (z ^ n) := by
  induction n with
  | zero => exact ⟨1, 1, one_ne_zero, one_ne_zero, by simp⟩
  | succ n ih =>
    rw [pow_succ]
    exact positiveAt_mul ih hz

private theorem positiveAt_aeval {Y : Fin m → F} (hY : ∀ l, IsPositiveAt X (Y l))
    (p : MvPolynomial (Fin m) ℕ) (hp : p ≠ 0) : IsPositiveAt X (aeval Y p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [aeval_monomial, eq_natCast]
    refine positiveAt_mul ⟨C c, 1, fun h0 => hp ?_, one_ne_zero, by simp⟩ ?_
    · rw [← MvPolynomial.C_0] at h0
      rw [MvPolynomial.C_injective _ _ h0, map_zero]
    · exact prod_induction _ (IsPositiveAt X) (fun _ _ => positiveAt_mul)
        ⟨1, 1, one_ne_zero, one_ne_zero, by simp⟩ fun l _ => positiveAt_pow (hY l) _
  | add p q ihp ihq =>
    rcases eq_or_ne p 0 with rfl | hp0
    · rw [zero_add] at hp ⊢
      exact ihq hp
    rcases eq_or_ne q 0 with rfl | hq0
    · rw [add_zero] at hp ⊢
      exact ihp hp
    obtain ⟨p₁, q₁, hp₁, hq₁, e⟩ := ihp hp0
    obtain ⟨p₂, q₂, hp₂, hq₂, e'⟩ := ihq hq0
    exact ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, add_ne (mul_ne_zero hp₁ hq₂), mul_ne_zero hq₁ hq₂, by
      rw [map_add, map_add, map_mul, map_mul, map_mul, ← e, ← e']; ring⟩

/-- Mutation keeps the family positive. -/
theorem mutationAt (h : IsPositiveFamily X) (B : Matrix (Fin m) ex ℤ) (k : ex) :
    IsPositiveFamily (SkewSymmetrizableSeed.mutationAt k X B).1 := by
  intro p hp h0
  have hY : ∀ l, IsPositiveAt X ((SkewSymmetrizableSeed.mutationAt k X B).1 l) := by
    intro l
    rcases eq_or_ne l (k : Fin m) with rfl | hl
    · refine ⟨(∏ i, MvPolynomial.X i ^ (B i k).toNat) + ∏ i, MvPolynomial.X i ^ (-B i k).toNat,
        MvPolynomial.X (k : Fin m),
        add_ne (prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (X_ne_zero l)), X_ne_zero _, ?_⟩
      simp only [SkewSymmetrizableSeed.mutationAt, Function.update_self, map_add, map_prod,
        map_pow, aeval_X]
      exact div_mul_cancel₀ _ (h.ne_zero _)
    · exact ⟨MvPolynomial.X l, 1, X_ne_zero l, one_ne_zero,
        by simp [SkewSymmetrizableSeed.mutationAt, hl]⟩
  obtain ⟨p', q', hp', -, e⟩ := positiveAt_aeval hY p hp
  rw [h0, zero_mul] at e
  exact h p' hp' e.symm

/-- Mutations keep the family positive. -/
theorem mutateAlong (h : IsPositiveFamily X) (B : Matrix (Fin m) ex ℤ) (ks : List ex) :
    IsPositiveFamily (Cluster.mutateAlong ks (X, B)).1 := by
  induction ks using List.reverseRecOn with
  | nil => exact h
  | append_singleton ks k ih =>
    rw [mutateAlong_concat]
    exact ih.mutationAt _ k

end IsPositiveFamily

end Cluster
