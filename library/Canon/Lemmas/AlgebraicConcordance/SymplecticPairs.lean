/-
Symplectic pairs of integer bilinear forms.
-/
import Canon.Knot.AlgebraicConcordance
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination

/-!
# Symplectic pairs and their squares

Vectors `a i`, `b i` are symplectic pairs for the skew part of an integer bilinear form `B`.  If an
even number of the products `B (a i) (a i) * B (b i) (b i)` is odd, the pairs can be changed so that
none is: two pairs with odd products cancel.  Then a metabolic form has pairs with the same squares,
and in the difference of the two forms the sums of the vectors have no squares.

## Main results

* `LinearMap.BilinForm.exists_even_pairs`: the pairs with even products.
* `LinearMap.BilinForm.exists_isMetabolic_pairs`: the metabolic form.
* `LinearMap.BilinForm.exists_isMetabolic_frame`: the frame whose second half has no squares.
-/

open Finset

namespace LinearMap.BilinForm

variable {V κ : Type*} [AddCommGroup V] [DecidableEq κ] [Fintype κ]

/-- **Pairs with even products.**  If the product of the squares of `a i` and `b i` is odd for an
even number of indices, there are other pairs for which all these products are even. -/
theorem exists_even_pairs (B : LinearMap.BilinForm ℤ V) (n : ℕ) : ∀ a b : κ → V,
    (∀ i j, B (a i) (a j) = B (a j) (a i)) → (∀ i j, B (b i) (b j) = B (b j) (b i)) →
    (∀ i j, B (a i) (b j) - B (b j) (a i) = if i = j then 1 else 0) →
    #{i | Odd (B (a i) (a i) * B (b i) (b i))} = 2 * n →
    ∃ a' b' : κ → V, (∀ i j, B (a' i) (a' j) = B (a' j) (a' i)) ∧
      (∀ i j, B (b' i) (b' j) = B (b' j) (b' i)) ∧
      (∀ i j, B (a' i) (b' j) - B (b' j) (a' i) = if i = j then 1 else 0) ∧
      ∀ i, Even (B (a' i) (a' i) * B (b' i) (b' i)) := by
  induction n with
  | zero =>
    intro a b haa hbb hab h0
    refine ⟨a, b, haa, hbb, hab, fun i => ?_⟩
    rw [mul_zero, card_eq_zero, filter_eq_empty_iff] at h0
    exact Int.not_odd_iff_even.1 (h0 (mem_univ i))
  | succ n ih =>
    intro a b haa hbb hab hn
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (show 1 < _ by rw [hn]; omega)
    have hi' := Int.odd_mul.1 (mem_filter.1 hi).2
    have hj' := Int.odd_mul.1 (mem_filter.1 hj).2
    -- `a i + a j` takes the place of `a i`, and `b j - b i` that of `b j`
    refine ih (Function.update a i (a i + a j)) (Function.update b j (b j - b i)) (fun k l => ?_)
      (fun k l => ?_) (fun k l => ?_) ?_
    · simp only [Function.update_apply]
      split_ifs <;> try simp only [map_add, LinearMap.add_apply]
      all_goals linarith [haa i j, haa i l, haa j l, haa k i, haa k j, haa k l]
    · simp only [Function.update_apply]
      split_ifs <;> try simp only [map_sub, LinearMap.sub_apply]
      all_goals linarith [hbb i j, hbb i l, hbb j l, hbb k i, hbb k j, hbb k l]
    · have h1 : ∀ k, B (a k) (b k) - B (b k) (a k) = 1 := fun k => by rw [hab, if_pos rfl]
      have h0 : ∀ k l, k ≠ l → B (a k) (b l) - B (b l) (a k) = 0 := fun k l h => by
        rw [hab, if_neg h]
      simp only [Function.update_apply]
      by_cases hk : k = i <;> by_cases hl : l = j
      · subst hk hl
        simp only [if_true, map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply, if_neg hij]
        linarith [h0 k l hij, h0 l k hij.symm, h1 k, h1 l]
      · subst hk
        simp only [if_true, map_add, LinearMap.add_apply, if_neg hl, ← hab k l]
        linarith [h0 j l (Ne.symm hl)]
      · subst hl
        simp only [if_true, map_sub, LinearMap.sub_apply, if_neg hk, ← hab k l]
        linarith [h0 k i hk]
      · simp only [if_neg hk, if_neg hl, hab]
    · have h2 : ({k | Odd (B (Function.update a i (a i + a j) k)
          (Function.update a i (a i + a j) k) * B (Function.update b j (b j - b i) k)
            (Function.update b j (b j - b i) k))} : Finset κ) =
              (({k | Odd (B (a k) (a k) * B (b k) (b k))} : Finset κ).erase i).erase j := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_erase, Function.update_apply]
        by_cases hk : k = i
        · subst hk
          simp only [if_true, ne_eq, not_true, false_and, and_false, iff_false, if_neg hij,
            map_add, LinearMap.add_apply, haa j k, Int.not_odd_iff_even]
          refine Even.mul_right ?_ _
          rw [show B (a k) (a k) + B (a k) (a j) + (B (a k) (a j) + B (a j) (a j)) =
            (B (a k) (a k) + B (a j) (a j)) + 2 * B (a k) (a j) by ring]
          exact (hi'.1.add_odd hj'.1).add (even_two_mul _)
        · by_cases hl : k = j
          · subst hl
            simp only [if_true, ne_eq, not_true, false_and, iff_false, if_neg hk, map_sub,
              LinearMap.sub_apply, hbb k i, Int.not_odd_iff_even]
            refine Even.mul_left ?_ _
            rw [show B (b k) (b k) - B (b i) (b k) - (B (b i) (b k) - B (b i) (b i)) =
              (B (b k) (b k) + B (b i) (b i)) - 2 * B (b i) (b k) by ring]
            exact (hj'.2.add_odd hi'.2).sub (even_two_mul _)
          · simp [hk, hl]
      rw [h2, card_erase_of_mem (mem_erase.2 ⟨hij.symm, hj⟩), card_erase_of_mem hi, hn]
      omega

/-- **A metabolic form with given squares.**  Integers `x i`, `y i` with even products are the
squares of symplectic pairs of a metabolic form. -/
theorem exists_isMetabolic_pairs (x y : κ → ℤ) (h : ∀ i, Even (x i * y i)) :
    ∃ (X : LinearMap.BilinForm ℤ ((κ → ℤ) × (κ → ℤ))) (α β : κ → (κ → ℤ) × (κ → ℤ)),
      X.IsMetabolic ∧ (∀ i j, X (α i) (α j) = X (α j) (α i)) ∧
      (∀ i j, X (β i) (β j) = X (β j) (β i)) ∧
      (∀ i j, X (α i) (β j) - X (β j) (α i) = if i = j then 1 else 0) ∧
      (∀ i, X (α i) (α i) = x i) ∧ ∀ i, X (β i) (β i) = y i := by
  choose k hk using h
  let X : LinearMap.BilinForm ℤ ((κ → ℤ) × (κ → ℤ)) := LinearMap.mk₂ ℤ
    (fun u v => ∑ i, ((1 - k i) * u.1 i * v.2 i - k i * u.2 i * v.1 i + y i * u.2 i * v.2 i))
    (fun u u' v => by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by simp; ring)
    (fun c u v => by
      rw [smul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ => by simp; ring)
    (fun u v v' => by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by simp; ring)
    (fun c u v => by
      rw [smul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ => by simp; ring)
  have hX : ∀ i j (a b c d : ℤ), X (Pi.single i a, Pi.single i b) (Pi.single j c, Pi.single j d) =
      if i = j then (1 - k i) * a * d - k i * b * c + y i * b * d else 0 := fun i j a b c d => by
    change ∑ l, _ = _
    rw [sum_eq_single i (fun l _ hl => by simp [hl]) (by simp)]
    split_ifs with hij
    · simp [hij]
    · simp [hij]
  refine ⟨X, fun i => (Pi.single i 1, Pi.single i (x i)),
    fun i => (Pi.single i 0, Pi.single i 1), ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_,
    fun i => ?_, fun i => ?_⟩
  · refine ⟨LinearMap.range (LinearMap.inl ℤ _ _), LinearMap.range (LinearMap.inr ℤ _ _),
      LinearMap.isCompl_range_inl_inr, ⟨(LinearEquiv.ofInjective _ LinearMap.inl_injective).symm ≪≫ₗ
        (LinearEquiv.ofInjective _ LinearMap.inr_injective)⟩, ?_⟩
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    exact sum_eq_zero fun i _ => by simp
  · rw [hX, hX]
    by_cases hij : i = j
    · rw [hij]
    · rw [if_neg hij, if_neg (Ne.symm hij)]
  · rw [hX, hX]
    by_cases hij : i = j
    · rw [hij]
    · rw [if_neg hij, if_neg (Ne.symm hij)]
  · rw [hX, hX]
    by_cases hij : i = j
    · subst hij
      simp only [if_true]
      ring
    · rw [if_neg hij, if_neg (Ne.symm hij), if_neg hij, sub_zero]
  · rw [hX, if_pos rfl]
    linear_combination x i * hk i
  · rw [hX, if_pos rfl]
    ring

/-- **A frame without squares.**  For symplectic pairs `a i`, `b i` of `B` whose squares have even
products there are a metabolic form `X` and a symplectic frame `u`, `v` of `B ⊕ -X` such that the
vectors `v p` have no squares. -/
theorem exists_isMetabolic_frame (B : LinearMap.BilinForm ℤ V) (a b : κ → V)
    (haa : ∀ i j, B (a i) (a j) = B (a j) (a i)) (hbb : ∀ i j, B (b i) (b j) = B (b j) (b i))
    (hab : ∀ i j, B (a i) (b j) - B (b j) (a i) = if i = j then 1 else 0)
    (h : ∀ i, Even (B (a i) (a i) * B (b i) (b i))) :
    ∃ (X : LinearMap.BilinForm ℤ ((κ → ℤ) × (κ → ℤ))) (u v : κ ⊕ κ → V × ((κ → ℤ) × (κ → ℤ))),
      X.IsMetabolic ∧
      (∀ p q, orthogonalSum B (-X) (u p) (u q) = orthogonalSum B (-X) (u q) (u p)) ∧
      (∀ p q, orthogonalSum B (-X) (v p) (v q) = orthogonalSum B (-X) (v q) (v p)) ∧
      (∀ p q, orthogonalSum B (-X) (u p) (v q) - orthogonalSum B (-X) (v q) (u p) =
        if p = q then 1 else 0) ∧ ∀ p, orthogonalSum B (-X) (v p) (v p) = 0 := by
  obtain ⟨X, α, β, hX, hαα, hββ, hαβ, hα, hβ⟩ := exists_isMetabolic_pairs _ _ h
  refine ⟨X, Sum.elim (fun i => (0, β i)) fun i => (a i, 0),
    Sum.elim (fun i => (a i, α i)) fun i => (b i, β i), hX, ?_, ?_, ?_, ?_⟩
  · rintro (i | i) (j | j) <;> simp [haa i j, hββ i j]
  · rintro (i | i) (j | j)
    · simp [haa i j, hαα i j]
    · simp only [orthogonalSum_apply, Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply]
      linarith [hab i j, hαβ i j]
    · simp only [orthogonalSum_apply, Sum.elim_inl, Sum.elim_inr, LinearMap.neg_apply]
      linarith [hab j i, hαβ j i]
    · simp [hbb i j, hββ i j]
  · rintro (i | i) (j | j)
    · simp only [orthogonalSum_apply, Sum.elim_inl, LinearMap.neg_apply, map_zero,
        LinearMap.zero_apply, Sum.inl.injEq, eq_comm (a := i), ← hαβ j i]
      ring
    · simp [hββ i j]
    · simp [haa i j]
    · simp [hab]
  · rintro (i | i) <;> simp [hα, hβ]

end LinearMap.BilinForm
