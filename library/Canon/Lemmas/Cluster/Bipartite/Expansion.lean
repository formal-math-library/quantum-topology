/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Bipartite.ExpansionOrbit
import Canon.Lemmas.Cluster.Bipartite.ExpansionStep
import Canon.Lemmas.Cluster.TropicalValue
import Mathlib.Data.Fintype.Pi

/-!
# Expansions at a bipartite block are monomials in a reached cluster

Let numbers `g γ β` obey the rule that changes them under the reflection at one part of a
bipartite block.  Then for every definite block `J` the sum `∑ g γ β ∏ u k ^ β k`, times
`∏ X k ^ (-γ k)`, is a Laurent monomial in a cluster reached by mutations inside `J`, with
non-negative exponents on `J`.

## Main definitions

* `Cluster.expansionBox`, `Cluster.blockExpansion`.
* `Cluster.IsExpansionRule`: the rule.

## Main statements

* `Cluster.exists_blockExpansion_eq_prod_zpow`.
* `Cluster.exists_expansion_eq_prod_zpow`: the case of all exchangeable labels.
-/

noncomputable section

namespace Cluster

open SkewSymmetrizableSeed Finset

variable {m : ℕ} {ex : Finset (Fin m)}

/-- The numbers `β k ≤ γ k` on `J` and `0` elsewhere. -/
def expansionBox (J : Finset ex) (γ : ex → ℤ) : Finset (ex → ℕ) :=
  Fintype.piFinset fun k => if k ∈ J then range ((γ k).toNat + 1) else {0}

/-- Membership in the box. -/
theorem mem_expansionBox {J : Finset ex} {γ : ex → ℤ} {β : ex → ℕ} :
    β ∈ expansionBox J γ ↔ ∀ k, if k ∈ J then β k ≤ (γ k).toNat else β k = 0 := by
  refine Fintype.mem_piFinset.trans (forall_congr' fun k => ?_)
  by_cases hk : k ∈ J <;> simp [hk]

/-- Zero is in the box. -/
theorem zero_mem_expansionBox (J : Finset ex) (γ : ex → ℤ) : 0 ∈ expansionBox J γ :=
  mem_expansionBox.2 fun k => by split_ifs <;> simp

/-- The expansion `∏ X k ^ (-γ k) * ∑ g γ β ∏ u k ^ β k` of a block. -/
def blockExpansion {F : Type*} [Field F] (g : (ex → ℤ) → (ex → ℕ) → ℕ) (J : Finset ex)
    (γ : ex → ℤ) (ε : ex → ℤ) (S : (Fin m → F) × Matrix (Fin m) ex ℤ) : F :=
  (∏ k ∈ J, S.1 k ^ (-γ k)) *
    ∑ β ∈ expansionBox J γ, (g γ β : F) * ∏ k ∈ J, bipartiteVar ε S k ^ β k

/-- The numbers `g γ β` are one at `β = 0`, and change by the rule below under the reflection
`γ'` at a part `T`, the other part being `U` and all `γ k` being positive there. -/
structure IsExpansionRule (a : ex → ex → ℕ) (g : (ex → ℤ) → (ex → ℕ) → ℕ) : Prop where
  /-- The constant term. -/
  zero : ∀ γ, g γ 0 = 1
  /-- The rule of a reflection. -/
  move : ∀ (T U : Finset ex) (γ γ' : ex → ℤ), Disjoint T U →
    (∀ k ∈ T, ∀ l ∈ T, a k l = 0) → (∀ k ∈ U, ∀ l ∈ U, a k l = 0) →
    (∀ k ∈ T ∪ U, 0 < γ k) →
    (∀ j ∈ T, γ' j = (∑ k ∈ U, (a k j : ℤ) * γ k) - γ j) → (∀ j ∉ T, γ' j = γ j) →
    ∀ μ ∈ expansionBox U γ,
      (∏ j ∈ T, (1 + MvPolynomial.X j : MvPolynomial ex ℕ) ^ ∑ k ∈ U, a k j * μ k) *
          ∑ ν ∈ expansionBox T γ, (g γ (μ + ν) : MvPolynomial ex ℕ) *
            ∏ j ∈ T, MvPolynomial.X j ^ ν j =
        (∏ j ∈ T, (1 + MvPolynomial.X j) ^ (γ j).toNat) *
          ∑ ν ∈ expansionBox T γ',
            (g γ' ((fun k => if k ∈ U then (γ k).toNat - μ k else 0) + ν) : MvPolynomial ex ℕ) *
              ∏ j ∈ T, MvPolynomial.X j ^ ν j

/-- The matrix after mutations along a list. -/
def matrixAlong (ks : List ex) (B : Matrix (Fin m) ex ℤ) : Matrix (Fin m) ex ℤ :=
  ks.foldl (fun B k => matrixMutation (fun j : ex => (j : Fin m)) B k) B

/-- The matrix after mutations does not depend on the family. -/
theorem mutateAlong_snd {F : Type*} [Field F] (ks : List ex) (X : Fin m → F)
    (B : Matrix (Fin m) ex ℤ) : (mutateAlong ks (X, B)).2 = matrixAlong ks B := by
  induction ks using List.reverseRecOn with
  | nil => rfl
  | append_singleton ks k ih =>
    rw [mutateAlong_concat, mutationAt_snd, ih, matrixAlong, matrixAlong, List.foldl_append]
    rfl

/-- The indeterminates form a positive family. -/
theorem isPositiveFamily_X : IsPositiveFamily (F := FractionRing (MvPolynomial (Fin m) ℚ))
    fun i => algebraMap (MvPolynomial (Fin m) ℚ) _ (MvPolynomial.X i) := by
  intro p hp h0
  have h : MvPolynomial.eval₂Hom (Nat.castRingHom _) (fun i =>
      algebraMap (MvPolynomial (Fin m) ℚ) (FractionRing (MvPolynomial (Fin m) ℚ))
        (MvPolynomial.X i)) = natFractionHom (Fin m) :=
    MvPolynomial.ringHom_ext (fun r => by simp [natFractionHom]) fun i => by simp [natFractionHom]
  refine hp (natFractionHom_injective _ (Eq.trans ?_ (map_zero _).symm))
  rw [← h, MvPolynomial.coe_eval₂Hom]
  exact h0

variable {a : ex → ex → ℕ} {g : (ex → ℤ) → (ex → ℕ) → ℕ} {J : Finset ex} {ε : ex → ℤ}
  {B : Matrix (Fin m) ex ℤ} {γ : ex → ℤ}

/-- A power with a sum in the exponent. -/
private theorem zpow_sum_eq_prod {F ι : Type*} [Field F] {x : F} (hx : x ≠ 0) (s : Finset ι)
    (f : ι → ℤ) : x ^ ∑ i ∈ s, f i = ∏ i ∈ s, x ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, zpow_add₀ hx, ih]

/-- A sum over the box of a disjoint union. -/
theorem sum_expansionBox_union {M : Type*} [AddCommMonoid M] {T U : Finset ex} (h : Disjoint T U)
    (f : (ex → ℕ) → M) :
    ∑ β ∈ expansionBox (T ∪ U) γ, f β =
      ∑ μ ∈ expansionBox U γ, ∑ ν ∈ expansionBox T γ, f (μ + ν) := by
  rw [← sum_product (f := fun x => f (x.1 + x.2))]
  refine sum_nbij' (fun β => (fun k => if k ∈ U then β k else 0, fun k => if k ∈ T then β k else 0))
    (fun x => x.1 + x.2) ?_ ?_ ?_ ?_ ?_
  · intro β hβ
    rw [mem_expansionBox] at hβ
    rw [mem_product, mem_expansionBox, mem_expansionBox]
    constructor <;> intro k <;> have := hβ k <;> split_ifs at this ⊢ <;>
      simp_all [mem_union]
  · intro x hx
    rw [mem_product, mem_expansionBox, mem_expansionBox] at hx
    rw [mem_expansionBox]
    intro k
    have h1 := hx.1 k
    have h2 := hx.2 k
    have h3 : k ∈ T → k ∉ U := fun hk => disjoint_left.1 h hk
    by_cases hT : k ∈ T
    · simp_all
    · by_cases hU : k ∈ U <;> simp_all
  · intro β hβ
    rw [mem_expansionBox] at hβ
    funext k
    have := hβ k
    have h3 : k ∈ T → k ∉ U := fun hk => disjoint_left.1 h hk
    by_cases hT : k ∈ T
    · simp_all
    · by_cases hU : k ∈ U <;> simp_all
  · intro x hx
    rw [mem_product, mem_expansionBox, mem_expansionBox] at hx
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> have h1 := hx.1 k <;>
      have h2 := hx.2 k <;> have h3 : k ∈ T → k ∉ U := fun hk => disjoint_left.1 h hk
    all_goals
      by_cases hT : k ∈ T
      · simp_all
      · by_cases hU : k ∈ U <;> simp_all
  · intro β hβ
    rw [mem_expansionBox] at hβ
    refine congrArg f (funext fun k => ?_)
    have := hβ k
    have h3 : k ∈ T → k ∉ U := fun hk => disjoint_left.1 h hk
    by_cases hT : k ∈ T
    · simp_all
    · by_cases hU : k ∈ U <;> simp_all

/-- **One reflection.** -/
theorem exists_blockExpansion_move (hg : IsExpansionRule a g) (hB : IsBipartiteBlock a J ε B)
    (hγ : ∀ k ∈ J, 0 < γ k) :
    ∃ e : Fin m → ℤ, (∀ k ∈ J, e k = 0) ∧
      IsBipartiteBlock a J (-ε) (matrixAlong (plusPart J ε).toList B) ∧
      ∀ (F : Type) [Field F] (X : Fin m → F), IsPositiveFamily X →
        blockExpansion g J γ ε (X, B) = (∏ l, X l ^ e l) *
          blockExpansion g J (blockReflect a J ε γ) (-ε)
            (mutateAlong (plusPart J ε).toList (X, B)) := by
  set T := plusPart J ε with hT
  set U := J.filter fun k => ε k ≠ 1 with hU
  have hTU : Disjoint T U := disjoint_filter_filter_not J J fun k => ε k = 1
  have hJ : T ∪ U = J := filter_union_filter_not_eq (fun k => ε k = 1) J
  have hTJ : ∀ k ∈ T, k ∈ J ∧ ε k = 1 := fun k hk => mem_filter.1 hk
  have hUJ : ∀ k ∈ U, k ∈ J ∧ ε k = -1 := fun k hk =>
    ⟨(mem_filter.1 hk).1, (hB.sign k (mem_filter.1 hk).1).resolve_left (mem_filter.1 hk).2⟩
  have hTT : ∀ k ∈ T, ∀ l ∈ T, a k l = 0 := fun k hk l hl =>
    hB.eq_zero_of_sign_eq (hTJ l hl).1 (hTJ k hk).1 ((hTJ k hk).2.trans (hTJ l hl).2.symm)
  have hUU : ∀ k ∈ U, ∀ l ∈ U, a k l = 0 := fun k hk l hl =>
    hB.eq_zero_of_sign_eq (hUJ l hl).1 (hUJ k hk).1 ((hUJ k hk).2.trans (hUJ l hl).2.symm)
  set γ' := blockReflect a J ε γ with hγ'
  have hγT : ∀ j ∈ T, γ' j = (∑ k ∈ U, (a k j : ℤ) * γ k) - γ j := fun j hj => by
    simp only [hγ', blockReflect, hTJ j hj, and_self, if_true]
    rw [← hJ, sum_union hTU, sum_eq_zero fun k hk => by simp [hTT k hk j hj], zero_add]
  have hγU : ∀ j ∉ T, γ' j = γ j := fun j hj => if_neg fun h => hj (mem_filter.2 h)
  set B' := matrixAlong T.toList B with hB'
  set f : Fin m → ℤ := fun l => ∑ k ∈ U, ε k * B' l k * γ k
  set e : Fin m → ℤ := fun l => if l ∈ J.image (Subtype.val : ex → Fin m) then 0
    else f l - ∑ j ∈ T, ((-(ε j * B l j)).toNat : ℤ) * γ j with he
  have hspec := fun (F : Type) [Field F] (X : Fin m → F) (hX : IsPositiveFamily X) =>
    hB.mutateAlong_spec hX.ne_zero (fun k _ => hX.one_add_prod_zpow_ne_zero _) T.nodup_toList
      fun k hk => mem_toList.1 hk
  have hentry : ∀ k ∈ J, ∀ l ∈ J, B' l k = if l ∈ T ∨ k ∈ T then -B l k else B l k := by
    intro k hk l hl
    have h := (hspec _ _ isPositiveFamily_X).1 k hk l hl
    rw [mutateAlong_snd] at h
    simpa only [mem_toList] using h
  refine ⟨e, fun k hk => if_pos (mem_image_of_mem _ hk),
    ⟨fun k hk => by rcases hB.sign k hk with h | h <;> simp [h], fun k hk l hl => ?_, hB.symm,
      fun k hk l hl h => by simp [hB.opposite k hk l hl h]⟩, fun F _ X hX => ?_⟩
  · rw [hentry k hk l hl, Pi.neg_apply, ← hB.entry k hk l hl]
    split_ifs with hlk
    · ring
    · rw [not_or] at hlk
      rw [hB.apply_eq_zero hk hl]
      · simp
      · rw [(hUJ l (by simp [hU, hl]; exact fun h => hlk.1 (mem_filter.2 ⟨hl, h⟩))).2,
          (hUJ k (by simp [hU, hk]; exact fun h => hlk.2 (mem_filter.2 ⟨hk, h⟩))).2]
  obtain ⟨-, -, hvar, hnew, hne'⟩ := hspec F X hX
  set S' := mutateAlong T.toList (X, B) with hS'
  set u := bipartiteVar ε (X, B) with hu
  set v : ex → F := fun k => u k / ∏ j ∈ T, (1 + u j) ^ a j k with hv
  have hu0 : ∀ k, u k ≠ 0 := fun k =>
    prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (hX.ne_zero l)
  have h1u : ∀ k, 1 + u k ≠ 0 := fun k => hX.one_add_prod_zpow_ne_zero _
  have hv0 : ∀ k, v k ≠ 0 := fun k =>
    div_ne_zero (hu0 k) (prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (h1u j))
  have hvU : ∀ k ∈ U, bipartiteVar ε S' k = v k := fun k hk => by
    rw [hvar k (hUJ k hk).1, if_neg fun h => disjoint_left.1 hTU (mem_toList.1 h) hk,
      toList_toFinset]
  have hu'T : ∀ j ∈ T, bipartiteVar (-ε) S' j = u j := fun j hj => by
    rw [bipartiteVar_neg, hvar j (hTJ j hj).1, if_pos (mem_toList.2 hj), inv_inv]
  have hu'U : ∀ k ∈ U, bipartiteVar (-ε) S' k = (v k)⁻¹ := fun k hk => by
    rw [bipartiteVar_neg, hvU k hk]
  -- the inner sums
  have hinner : ∀ μ ∈ expansionBox U γ,
      (∏ k ∈ U, u k ^ μ k) * ∑ ν ∈ expansionBox T γ, (g γ (μ + ν) : F) * ∏ j ∈ T, u j ^ ν j =
        ((∏ j ∈ T, (1 + u j) ^ (γ j).toNat) * ∏ k ∈ U, v k ^ (γ k).toNat) *
          ((∏ k ∈ U, (v k)⁻¹ ^ ((γ k).toNat - μ k)) * ∑ ν ∈ expansionBox T γ',
            (g γ' ((fun k => if k ∈ U then (γ k).toNat - μ k else 0) + ν) : F) *
              ∏ j ∈ T, u j ^ ν j) := by
    intro μ hμ
    have h := congrArg (MvPolynomial.aeval u)
      (hg.move T U γ γ' hTU hTT hUU (by rwa [hJ]) hγT hγU μ hμ)
    simp only [map_mul, map_sum, map_prod, map_pow, map_add, map_one, map_natCast,
      MvPolynomial.aeval_X] at h
    have hM : ∏ k ∈ U, v k ^ μ k =
        (∏ k ∈ U, u k ^ μ k) / ∏ j ∈ T, (1 + u j) ^ ∑ k ∈ U, a k j * μ k := by
      simp only [hv, div_pow, prod_div_distrib, ← prod_pow, ← prod_pow_eq_pow_sum, ← pow_mul]
      rw [prod_comm]
      congr 1
      refine prod_congr rfl fun j hj => prod_congr rfl fun k hk => ?_
      rw [hB.symm j (hTJ j hj).1 k (hUJ k hk).1]
    have hsplit : (∏ k ∈ U, v k ^ (γ k).toNat) * ∏ k ∈ U, (v k)⁻¹ ^ ((γ k).toNat - μ k) =
        ∏ k ∈ U, v k ^ μ k := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun k hk => ?_
      have hle : μ k ≤ (γ k).toNat := by simpa [hk] using mem_expansionBox.1 hμ k
      nth_rw 1 [← Nat.sub_add_cancel hle]
      rw [pow_add, inv_pow, mul_right_comm, mul_inv_cancel₀ (pow_ne_zero _ (hv0 k)), one_mul]
    rw [← mul_assoc _ (∏ k ∈ U, (v k)⁻¹ ^ _), mul_assoc _ (∏ k ∈ U, v k ^ _), hsplit, hM,
      mul_div_assoc', div_mul_eq_mul_div, eq_div_iff (prod_ne_zero_iff.2 fun j _ =>
        pow_ne_zero _ (h1u j))]
    linear_combination (∏ k ∈ U, u k ^ μ k) * h
  -- the factor in front
  have hU' : ∀ k ∈ U, S'.1 k = X k := fun k hk =>
    mutateAlong_fst_of_notMem _ fun j hj e => disjoint_left.1 hTU (mem_toList.1 hj)
      (by rwa [Subtype.coe_injective e])
  have hpre : (∏ k ∈ J, X k ^ (-γ k)) *
      ((∏ j ∈ T, (1 + u j) ^ (γ j).toNat) * ∏ k ∈ U, v k ^ (γ k).toNat) =
      (∏ l, X l ^ e l) * ∏ k ∈ J, S'.1 k ^ (-γ' k) := by
    have hvf : ∏ k ∈ U, v k ^ (γ k).toNat = ∏ l, S'.1 l ^ f l := by
      have h2 : ∀ k ∈ U, v k ^ (γ k).toNat = ∏ l, S'.1 l ^ (ε k * B' l k * γ k) := fun k hk => by
        rw [← hvU k hk, bipartiteVar, ← prod_pow, hB', ← mutateAlong_snd _ X B]
        refine prod_congr rfl fun l _ => ?_
        rw [← zpow_natCast, ← zpow_mul, Int.toNat_of_nonneg (hγ k (hUJ k hk).1).le]
      rw [prod_congr rfl h2, prod_comm]
      exact prod_congr rfl fun l _ => (zpow_sum_eq_prod (hne' l) _ _).symm
    have hD : ∏ j ∈ T, coefficientPart ε (X, B) j ^ (γ j).toNat =
        ∏ l, X l ^ ∑ j ∈ T, ((-(ε j * B l j)).toNat : ℤ) * γ j := by
      simp only [coefficientPart, ← prod_pow]
      rw [prod_comm]
      refine prod_congr rfl fun l _ => ?_
      rw [zpow_sum_eq_prod (hX.ne_zero l)]
      refine prod_congr rfl fun j hj => ?_
      rw [← pow_mul, ← zpow_natCast, Nat.cast_mul, Int.toNat_of_nonneg (hγ j (hTJ j hj).1).le]
    have hdJ : ∀ l ∈ J, ∀ j ∈ T, (-(ε j * B l j)).toNat = 0 := fun l hl j hj => by
      rw [hB.entry j (hTJ j hj).1 l hl]
      simp
    have hfT : ∀ j ∈ T, f j = -∑ k ∈ U, (a k j : ℤ) * γ k := fun j hj => by
      simp only [f, ← sum_neg_distrib]
      refine sum_congr rfl fun k hk => ?_
      rw [hentry k (hUJ k hk).1 j (hTJ j hj).1, if_pos (Or.inl hj), mul_neg,
        hB.entry k (hUJ k hk).1 j (hTJ j hj).1, hB.symm k (hUJ k hk).1 j (hTJ j hj).1]
      ring
    have hfU : ∀ i ∈ U, f i = 0 := fun i hi => sum_eq_zero fun k hk => by
      rw [hentry k (hUJ k hk).1 i (hUJ i hi).1, if_neg (by
          rintro (h | h)
          · exact disjoint_left.1 hTU h hi
          · exact disjoint_left.1 hTU h hk),
        hB.entry k (hUJ k hk).1 i (hUJ i hi).1, hUU i hi k hk]
      simp
    have hprod : (∏ l, X l ^ ∑ j ∈ T, ((-(ε j * B l j)).toNat : ℤ) * γ j) *
        ((∏ l, X l ^ e l) * ∏ j ∈ T, S'.1 j ^ f j) = ∏ l, S'.1 l ^ f l := by
      rw [← mul_assoc, ← prod_mul_distrib, ← prod_image (f := fun l => S'.1 l ^ f l)
        Subtype.coe_injective.injOn, ← prod_filter_mul_prod_filter_not univ
        (fun l => l ∈ T.image (Subtype.val : ex → Fin m)) (fun l => S'.1 l ^ f l),
        filter_mem_eq_inter, univ_inter, mul_comm, prod_filter]
      congr 1
      refine prod_congr rfl fun l _ => ?_
      rw [← zpow_add₀ (hX.ne_zero l)]
      by_cases hlJ : l ∈ J.image (Subtype.val : ex → Fin m)
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hlJ
        rw [he]
        simp only [hlJ, if_true, add_zero]
        rw [sum_eq_zero fun j hj => by rw [hdJ i hi j hj, Nat.cast_zero, zero_mul], zpow_zero]
        by_cases hiT : (i : Fin m) ∈ T.image (Subtype.val : ex → Fin m)
        · rw [if_neg (not_not.2 hiT)]
        · have hiU : i ∈ U := mem_filter.2 ⟨hi, fun h => hiT (mem_image_of_mem _
            (mem_filter.2 ⟨hi, h⟩))⟩
          rw [if_pos hiT, hfU i hiU, zpow_zero]
      · rw [if_pos (fun h => hlJ (image_subset_image (fun _ hk => (hTJ _ hk).1) h)), he]
        simp only [hlJ, if_false, add_sub_cancel]
        rw [hS', mutateAlong_fst_of_notMem _ fun j hj e => hlJ
          (by rw [← e]; exact mem_image_of_mem _ (hTJ j (mem_toList.1 hj)).1)]
    have hTpart : ∀ j ∈ T, X j ^ (-γ j) * (1 + u j) ^ (γ j).toNat =
        S'.1 j ^ γ j / coefficientPart ε (X, B) j ^ (γ j).toNat := fun j hj => by
      have hD0 : coefficientPart ε (X, B) j ≠ 0 :=
        prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hX.ne_zero l)
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hγ j (hTJ j hj).1).le
      rw [hnew j (mem_toList.2 hj), hn, Int.toNat_natCast, zpow_neg, zpow_natCast, zpow_natCast,
        div_pow, mul_pow]
      have := hX.ne_zero (j : Fin m)
      field_simp
    rw [← hJ, prod_union hTU, prod_union hTU,
      show ∏ k ∈ U, S'.1 k ^ (-γ' k) = ∏ k ∈ U, X k ^ (-γ k) from prod_congr rfl fun k hk => by
        rw [hU' k hk, hγU k fun h => disjoint_left.1 hTU h hk],
      show ∏ j ∈ T, S'.1 j ^ (-γ' j) = (∏ j ∈ T, S'.1 j ^ γ j) * ∏ j ∈ T, S'.1 j ^ f j by
        rw [← prod_mul_distrib]
        refine prod_congr rfl fun j hj => ?_
        rw [← zpow_add₀ (hne' j), hγT j hj, hfT j hj]
        ring_nf,
      mul_mul_mul_comm, ← prod_mul_distrib, prod_congr rfl hTpart, prod_div_distrib, hD, hvf,
      ← hprod]
    have hDne : ∏ l, X l ^ ∑ j ∈ T, ((-(ε j * B l j)).toNat : ℤ) * γ j ≠ 0 :=
      prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (hX.ne_zero l)
    field_simp
  rw [blockExpansion, blockExpansion, ← mul_assoc, ← hpre, mul_assoc]
  refine congrArg _ ?_
  conv_lhs => rw [← hJ, sum_expansionBox_union hTU]
  conv_rhs => rw [← hJ, sum_expansionBox_union hTU, mul_sum]
  have hbox : expansionBox U γ' = expansionBox U γ := by
    ext μ
    simp only [mem_expansionBox]
    refine forall_congr' fun k => ?_
    by_cases hk : k ∈ U
    · rw [hγU k fun h => disjoint_left.1 hTU h hk]
    · simp [hk]
  rw [hbox]
  refine sum_nbij' (fun μ k => if k ∈ U then (γ k).toNat - μ k else 0)
    (fun μ k => if k ∈ U then (γ k).toNat - μ k else 0) ?_ ?_ ?_ ?_ fun μ hμ => ?_
  iterate 2
    intro μ _
    rw [mem_expansionBox]
    intro k
    split_ifs <;> simp
  iterate 2
    intro μ hμ
    funext k
    have := mem_expansionBox.1 hμ k
    dsimp only
    split_ifs at this ⊢ <;> omega
  have hsplit : ∀ (w : ex → F) (μ ν : ex → ℕ), (∀ k ∈ T, μ k = 0) → (∀ k ∈ U, ν k = 0) →
      ∏ k ∈ T ∪ U, w k ^ (μ + ν) k = (∏ j ∈ T, w j ^ ν j) * ∏ k ∈ U, w k ^ μ k := by
    intro w μ ν h1 h2
    rw [prod_union hTU]
    congr 1
    · exact prod_congr rfl fun k hk => by rw [Pi.add_apply, h1 k hk, zero_add]
    · exact prod_congr rfl fun k hk => by rw [Pi.add_apply, h2 k hk, add_zero]
  have hzero : ∀ {γ₀ : ex → ℤ} {W W' : Finset ex}, Disjoint W W' → ∀ ν ∈ expansionBox W' γ₀,
      ∀ k ∈ W, ν k = 0 := fun hW ν hν k hk => by
    simpa [disjoint_left.1 hW hk] using mem_expansionBox.1 hν k
  have hpull : ∀ (γ₀ : ex → ℤ) (w : ex → F) (μ : ex → ℕ) (c : (ex → ℕ) → F), (∀ k ∈ T, μ k = 0) →
      ∑ ν ∈ expansionBox T γ₀, c ν * ∏ k ∈ T ∪ U, w k ^ (μ + ν) k =
        (∏ k ∈ U, w k ^ μ k) * ∑ ν ∈ expansionBox T γ₀, c ν * ∏ j ∈ T, w j ^ ν j := by
    intro γ₀ w μ c h1
    rw [mul_sum]
    refine sum_congr rfl fun ν hν => ?_
    rw [hsplit _ μ ν h1 (hzero hTU.symm ν hν)]
    ring
  rw [hpull γ u μ (fun ν => (g γ (μ + ν) : F)) (hzero hTU μ hμ), hinner μ hμ,
    hpull γ' (bipartiteVar (-ε) S') _ (fun ν =>
      (g γ' ((fun k => if k ∈ U then (γ k).toNat - μ k else 0) + ν) : F))
      fun k hk => if_neg (disjoint_left.1 hTU hk)]
  refine congrArg _ (congrArg₂ _ (prod_congr rfl fun k hk => ?_) (sum_congr rfl fun ν _ => ?_))
  · simp only [hk, if_true, hu'U k hk]
  · exact congrArg _ (prod_congr rfl fun j hj => by rw [hu'T j hj])

/-- A coordinate that is not positive is dropped. -/
theorem blockExpansion_erase {F : Type*} [Field F] {k : ex} (hk : k ∈ J) (hγ : γ k ≤ 0)
    (S : (Fin m → F) × Matrix (Fin m) ex ℤ) :
    blockExpansion g J γ ε S = S.1 k ^ (-γ k) * blockExpansion g (J.erase k) γ ε S := by
  have hbox : expansionBox J γ = expansionBox (J.erase k) γ := by
    ext β
    simp only [mem_expansionBox]
    refine forall_congr' fun l => ?_
    rcases eq_or_ne l k with rfl | hl
    · simp [hk, Int.toNat_of_nonpos hγ]
    · simp [hl]
  rw [blockExpansion, blockExpansion, ← mul_prod_erase J _ hk, hbox, mul_assoc]
  refine congrArg _ (congrArg _ (sum_congr rfl fun β hβ => ?_))
  rw [← mul_prod_erase J _ hk, show β k = 0 by simpa using mem_expansionBox.1 hβ k, pow_zero,
    one_mul]

open MvPolynomial in
/-- **The expansion of a definite block is a monomial in a reached cluster.** -/
theorem exists_blockExpansion_eq_prod_zpow (hg : IsExpansionRule a g) (J : Finset ex) :
    ∀ (ε : ex → ℤ) (B : Matrix (Fin m) ex ℤ) (γ : ex → ℤ), IsBipartiteBlock a J ε B →
      IsDefiniteBlock a J → ∃ (w : List ex) (e : Fin m → ℤ), (∀ k ∈ w, k ∈ J) ∧
        (∀ k ∈ J, 0 ≤ e k) ∧ ∀ (F : Type) [Field F] (X : Fin m → F), IsPositiveFamily X →
          blockExpansion g J γ ε (X, B) = ∏ l, (mutateAlong w (X, B)).1 l ^ e l := by
  induction J using Finset.strongInduction with
  | _ J ih =>
  intro ε B γ hB hdef
  rcases J.eq_empty_or_nonempty with rfl | hne
  · exact ⟨[], 0, by simp, by simp, fun F _ X _ => by
      simp [blockExpansion, expansionBox, Fintype.piFinset_singleton]
      rw [show (fun _ : ex => (0 : ℕ)) = 0 from rfl, hg.zero, Nat.cast_one]⟩
  obtain ⟨n, hn⟩ := exists_iterate_blockStep_nonpos (γ := γ) hne hB.sign hB.symm hB.opposite hdef
  clear hne
  have hzero' : ∀ (ε : ex → ℤ) (B : Matrix (Fin m) ex ℤ) (γ : ex → ℤ),
      IsBipartiteBlock a J ε B → (∃ k ∈ J, γ k ≤ 0) →
      ∃ (w : List ex) (e : Fin m → ℤ), (∀ k ∈ w, k ∈ J) ∧
        (∀ k ∈ J, 0 ≤ e k) ∧ ∀ (F : Type) [Field F] (X : Fin m → F), IsPositiveFamily X →
          blockExpansion g J γ ε (X, B) = ∏ l, (mutateAlong w (X, B)).1 l ^ e l := by
    intro ε B γ hB hn
    obtain ⟨k, hk, hγ⟩ := hn
    obtain ⟨w, e, hw, he, heq⟩ := ih (J.erase k) (erase_ssubset hk) ε B γ
      (hB.mono (erase_subset _ _)) (hdef.mono (erase_subset _ _))
    have hkw : ∀ i ∈ w, (i : Fin m) ≠ k := fun i hi e' =>
      ne_of_mem_erase (hw i hi) (Subtype.coe_injective e')
    -- the exponent of `X k` is zero, by its least exponent
    have hek : e k = 0 := by
      set x₀ : Fin m → FractionRing (MvPolynomial (Fin m) ℚ) := fun i =>
        algebraMap (MvPolynomial (Fin m) ℚ) _ (MvPolynomial.X i)
      have hX0 : ∀ i, HasTropicalValue (k : Fin m) (x₀ i) (if i = (k : Fin m) then 1 else 0) :=
        fun i => hasTropicalValue_X _ i
      have hfin : ∀ i, HasTropicalValue (k : Fin m) ((mutateAlong w (x₀, B)).1 i)
          (if i = (k : Fin m) then 1 else 0) := by
        clear heq hw
        induction w using List.reverseRecOn with
        | nil => exact hX0
        | append_singleton w i ihw =>
          intro l
          rw [mutateAlong_concat]
          exact hasTropicalValue_mutationAt (hkw i (by simp))
            (ihw fun j hj => hkw j (by simp [hj])) l
      have h1 := hasTropicalValue_prod_zpow univ e fun i _ => hfin i
      rw [← heq _ x₀ isPositiveFamily_X] at h1
      have hu : ∀ l ∈ J.erase k, HasTropicalValue (k : Fin m) (bipartiteVar ε (x₀, B) l)
          (a k l) := fun l hl => by
        have h := hasTropicalValue_prod_zpow univ (fun i => ε l * B i l) fun i _ => hX0 i
        simpa [bipartiteVar, hB.entry l (mem_of_mem_erase hl) k hk] using h
      have hterm : ∀ β : ex → ℕ, g γ β ≠ 0 → HasTropicalValue (k : Fin m)
          ((g γ β : FractionRing (MvPolynomial (Fin m) ℚ)) *
            ∏ l ∈ J.erase k, bipartiteVar ε (x₀, B) l ^ β l)
          (∑ l ∈ J.erase k, (β l : ℤ) * a k l) := fun β hβ => by
        have h := (hasTropicalValue_natCast (k : Fin m) hβ).mul
          (hasTropicalValue_prod_zpow (J.erase k) (fun l => (β l : ℤ)) hu)
        simpa using h
      have hP : HasTropicalValue (k : Fin m)
          (∏ l ∈ J.erase k, x₀ (l : Fin m) ^ (-γ l)) 0 := by
        have h := hasTropicalValue_prod_zpow (J.erase k) (fun l => -γ l) fun l _ => hX0 (l : Fin m)
        rwa [sum_eq_zero fun l hl => by
          rw [if_neg (Subtype.coe_injective.ne (ne_of_mem_erase hl)), mul_zero]] at h
      have hsum := hasTropicalValue_sum ((expansionBox (J.erase k) γ).filter fun β => g γ β ≠ 0)
        (fun β hβ => hterm β (mem_filter.1 hβ).2) (v := 0)
        (fun β _ => sum_nonneg fun l _ => by positivity)
        (i₀ := 0) (mem_filter.2 ⟨zero_mem_expansionBox _ _, by rw [hg.zero]; exact one_ne_zero⟩)
        (by simp)
      rw [sum_filter_of_ne fun β _ hβ => (show g γ β ≠ 0 from fun h0 => hβ (by
        rw [h0, Nat.cast_zero, zero_mul]))] at hsum
      have h2 := h1.unique (hP.mul hsum)
      simpa using h2
    refine ⟨w, e + Pi.single (k : Fin m) (-γ k), fun i hi => mem_of_mem_erase (hw i hi),
      fun i hi => ?_, fun F _ X hX => ?_⟩
    · rcases eq_or_ne i k with rfl | hik
      · simpa [hek] using hγ
      · simpa [hik] using he i (mem_erase.2 ⟨hik, hi⟩)
    · rw [blockExpansion_erase hk hγ, heq F X hX]
      simp only [Pi.add_apply]
      rw [prod_congr rfl fun l _ => zpow_add₀ ((hX.mutateAlong B w).ne_zero l) _ _,
        prod_mul_distrib, mul_comm]
      congr 1
      rw [prod_eq_single (k : Fin m) (fun l _ hl => by simp [hl]) (by simp), Pi.single_eq_same,
        mutateAlong_fst_of_notMem _ hkw]
  induction n generalizing ε B γ with
  | zero => exact hzero' ε B γ hB hn
  | succ n ihn =>
    by_cases h0 : ∃ k ∈ J, γ k ≤ 0
    · exact hzero' ε B γ hB h0
    push Not at h0
    obtain ⟨e, he0, hblock, heq⟩ := exists_blockExpansion_move hg hB h0
    rw [Function.iterate_succ_apply] at hn
    obtain ⟨w, e', hw, he', heq'⟩ := ihn (-ε) _ (blockReflect a J ε γ) hblock hn
    refine ⟨(plusPart J ε).toList ++ w, e + e', fun k hk => ?_, fun k hk => ?_,
      fun F _ X hX => ?_⟩
    · rcases List.mem_append.1 hk with h | h
      · exact (mem_filter.1 (mem_toList.1 h)).1
      · exact hw k h
    · simpa [he0 k hk] using he' k hk
    · set S := mutateAlong (plusPart J ε).toList (X, B) with hS
      have hS' : S = (S.1, matrixAlong (plusPart J ε).toList B) :=
        Prod.ext rfl (mutateAlong_snd _ _ _)
      have hpos : IsPositiveFamily S.1 := hX.mutateAlong _ _
      rw [heq F X hX, ← hS, hS', heq' F S.1 hpos, mutateAlong_append, ← hS, ← hS']
      simp only [Pi.add_apply]
      rw [prod_congr rfl fun l _ =>
        zpow_add₀ (a := (mutateAlong w S).1 l)
          (by rw [hS']; exact (hpos.mutateAlong _ w).ne_zero l) _ _, prod_mul_distrib]
      congr 1
      refine prod_congr rfl fun l _ => ?_
      by_cases hl : l ∈ J.image (Subtype.val : ex → Fin m)
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hl
        simp [he0 i hi]
      · rw [mutateAlong_fst_of_notMem _ (ks := w) fun i hi e' => hl (by
            rw [← e']; exact mem_image_of_mem _ (hw i hi)), hS,
          mutateAlong_fst_of_notMem _ fun i hi e' => hl (by
            rw [← e']; exact mem_image_of_mem _ (mem_filter.1 (mem_toList.1 hi)).1)]

/-- **The expansion at all exchangeable labels is a Laurent monomial in the frozen members times
a cluster monomial.** -/
theorem exists_expansion_eq_prod_zpow {F : Type} [Field F] (hg : IsExpansionRule a g)
    {X : Fin m → F} (hX : IsPositiveFamily X) (hB : IsBipartiteBlock a univ ε B)
    (hdef : IsDefiniteBlock a univ) (γ : ex → ℤ) :
    ∃ T, LabelledReachable (X, B) T ∧ ∃ e : Fin m → ℤ, (∀ l ∈ ex, 0 ≤ e l) ∧
      blockExpansion g univ γ ε (X, B) = ∏ l, T.1 l ^ e l := by
  obtain ⟨w, e, -, he, heq⟩ := exists_blockExpansion_eq_prod_zpow hg univ ε B γ hB hdef
  exact ⟨_, labelledReachable_mutateAlong w _, e, fun l hl => he ⟨l, hl⟩ (mem_univ _),
    heq F X hX⟩

end Cluster
