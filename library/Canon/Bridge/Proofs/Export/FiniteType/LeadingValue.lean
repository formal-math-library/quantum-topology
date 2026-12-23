import Canon.Other.Proofs.Lemmas.FiniteType.LMO.LeadingValue
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# The leading value of matched Y-graph configurations is one

The constant by which the part of degree `n` of the LMO invariant multiplies the graph of a
matching of the slots of `2 n` Y-graphs, rings linking their meridians `-1` times and paired
meridians once, is `1` for every `n`.

## Main results

* `Export.card_legPairing`: the number of pairings of `2 n` points.
* `Export.leadingValue_neg_one_one`: the constant is one.
-/

noncomputable section

namespace Export

open Canon.FiniteType Canon.FiniteType.LeggedGraph Canon.FiniteType.LMO

attribute [local instance] LegPairing.fintype

/-- The pairings in which `a` is paired with `b` are the pairings of the remaining points. -/
def pairingRestEquiv {J : Type} [DecidableEq J] {a b : J} (hab : a ≠ b) :
    {τ : LegPairing J // τ.1 a = b} ≃ LegPairing {x : J // x ≠ a ∧ x ≠ b} where
  toFun τ := ⟨τ.1.1.subtypePerm (p := fun x => x ≠ a ∧ x ≠ b) (fun x => by
      obtain ⟨⟨τ, hinv, hne⟩, hτ⟩ := τ
      simp only at hτ ⊢
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun h => h2 (by rw [h, hτ]), fun h => h1 (by rw [h, ← hinv a, hτ])⟩
      · rintro ⟨h1, h2⟩
        exact ⟨fun h => h2 (τ.injective (by rw [h, ← hτ, hinv a])),
          fun h => h1 (τ.injective (by rw [h, hτ]))⟩),
    fun x => Subtype.ext (τ.1.2.1 x.1), fun x h => τ.1.2.2 x.1 (congrArg Subtype.val h)⟩
  invFun σ :=
    have hq : ∀ x, (x = a ∧ (Equiv.swap a b * Equiv.Perm.ofSubtype σ.1) x = b) ∨
        (x = b ∧ (Equiv.swap a b * Equiv.Perm.ofSubtype σ.1) x = a) ∨
        ∃ hx : x ≠ a ∧ x ≠ b,
          (Equiv.swap a b * Equiv.Perm.ofSubtype σ.1) x = (σ.1 ⟨x, hx⟩ : J) := fun x => by
      by_cases hx : x ≠ a ∧ x ≠ b
      · refine Or.inr (Or.inr ⟨hx, ?_⟩)
        rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_mem σ.1 hx,
          Equiv.swap_apply_of_ne_of_ne (σ.1 ⟨x, hx⟩).2.1 (σ.1 ⟨x, hx⟩).2.2]
      · rw [Equiv.Perm.mul_apply,
          Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun y => y ≠ a ∧ y ≠ b) _ hx]
        by_cases hxa : x = a
        · exact Or.inl ⟨hxa, by rw [hxa, Equiv.swap_apply_left]⟩
        · obtain rfl : x = b := by tauto
          exact Or.inr (Or.inl ⟨rfl, Equiv.swap_apply_right _ _⟩)
    ⟨⟨Equiv.swap a b * Equiv.Perm.ofSubtype σ.1, fun x => by
        rcases hq x with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨hx, h⟩
        · rw [h]; rcases hq b with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨hb, -⟩
          · exact absurd h1.symm hab
          · exact h2
          · exact absurd rfl hb.2
        · rw [h]; rcases hq a with ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨ha, -⟩
          · exact h2
          · exact absurd h1 hab
          · exact absurd rfl ha.1
        · rw [h]; rcases hq (σ.1 ⟨x, hx⟩) with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨hy, h2⟩
          · exact absurd h1 (σ.1 ⟨x, hx⟩).2.1
          · exact absurd h1 (σ.1 ⟨x, hx⟩).2.2
          · rw [h2]; exact congrArg Subtype.val (σ.2.1 ⟨x, hx⟩), fun x e => by
        rcases hq x with ⟨h1, h⟩ | ⟨h1, h⟩ | ⟨hx, h⟩
        · exact hab (h1.symm.trans (e.symm.trans h))
        · exact hab (h.symm.trans (e.trans h1))
        · exact σ.2.2 ⟨x, hx⟩ (Subtype.ext (h.symm.trans e))⟩,
      by rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem σ.1 (by simp),
        Equiv.swap_apply_left]⟩
  left_inv τ := by
    obtain ⟨⟨τ, hinv, hne⟩, hτ⟩ := τ
    refine Subtype.ext (Subtype.ext (Equiv.ext fun x => ?_))
    simp only at hτ
    by_cases hx : x ≠ a ∧ x ≠ b
    · have h1 : τ x ≠ a := fun h => hx.2 (by rw [← hinv x, h, hτ])
      have h2 : τ x ≠ b := fun h => hx.1 (τ.injective (h.trans hτ.symm))
      simp [Equiv.Perm.ofSubtype_apply_of_mem, hx, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · simp only [Equiv.Perm.mul_apply,
        Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun y => y ≠ a ∧ y ≠ b) _ hx]
      by_cases hxa : x = a
      · rw [hxa, Equiv.swap_apply_left, hτ]
      · obtain rfl : x = b := by tauto
        rw [Equiv.swap_apply_right, ← hτ, hinv a]
  right_inv σ := by
    refine Subtype.ext (Equiv.ext fun x => Subtype.ext ?_)
    simp [Equiv.Perm.ofSubtype_apply_of_mem, x.2,
      Equiv.swap_apply_of_ne_of_ne (σ.1 x).2.1 (σ.1 x).2.2]

/-- There are `(2n - 1)‼` pairings of `2n` points. -/
theorem card_legPairing : ∀ (n : ℕ) (J : Type) [Fintype J], Fintype.card J = 2 * n →
    Fintype.card (LegPairing J) = Nat.doubleFactorial (2 * n - 1)
  | 0, J, _, h => by
    have : IsEmpty J := Fintype.card_eq_zero_iff.1 h
    rw [Fintype.card_eq_one_iff.2]
    · rfl
    · exact ⟨⟨1, fun x => isEmptyElim x, fun x => isEmptyElim x⟩,
        fun σ => Subtype.ext (Equiv.ext fun x => isEmptyElim x)⟩
  | n + 1, J, _, h => by
    classical
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (α := J) (by omega)
    rw [Fintype.card_congr (LegPairing.equivSigma hab), Fintype.card_prod,
      Fintype.card_congr (pairingRestEquiv hab), card_legPairing n _ (by
        rw [Fintype.card_subtype]
        rw [show (Finset.univ.filter fun x : J => x ≠ a ∧ x ≠ b) = Finset.univ \ {a, b} by
            ext x; simp,
          Finset.card_sdiff, Finset.inter_univ, Finset.card_pair hab, Finset.card_univ, h]
        omega),
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, h]
    rcases n with _ | n
    · rfl
    · rw [show 2 * (n + 1 + 1) - 1 = (2 * n + 1) + 2 by omega,
        show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
        Nat.doubleFactorial_add_two]
      rw [mul_comm]

/-- The leading value at the linking numbers `-1` and `1` is one. -/
theorem leadingValue_neg_one_one (n : ℕ) : leadingValue n (-1) 1 = 1 := by
  rw [leadingValue]
  split_ifs with hn
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hs := slotFactor_mul (R := ℚ) (-(2 * (m + 1 : ℕ) : ℚ)) (⟨0, by omega⟩ : Fin (2 * (m + 1)))
    rw [prod_neg_two_mul_add, card_legPairing (m + 1) _ (Fintype.card_fin _)] at hs
    have hf : (Nat.doubleFactorial (2 * (m + 1) - 1) : ℚ) * (2 ^ m * m.factorial) =
        ((2 * m + 1).factorial : ℕ) := by
      rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.factorial_eq_mul_doubleFactorial,
        Nat.doubleFactorial_two_mul]
      push_cast
      ring
    have hsq : slotFactor (-(2 * (m + 1 : ℕ) : ℚ)) (⟨0, by omega⟩ : Fin (2 * (m + 1))) ^ 2 =
        ((2 * m + 1).factorial : ℚ) ^ 2 := by
      have hne : (-(2 * (m + 1 : ℕ) : ℚ)) ≠ 0 := by
        simp only [ne_eq, neg_eq_zero, mul_eq_zero]
        push_cast
        rintro (h | h)
        · norm_num at h
        · linarith [Nat.cast_nonneg (α := ℚ) m]
      have : slotFactor (-(2 * (m + 1 : ℕ) : ℚ)) (⟨0, by omega⟩ : Fin (2 * (m + 1))) =
          (-1) ^ m * ((2 * m + 1).factorial : ℚ) := by
        apply mul_right_cancel₀ hne
        rw [hs, ← hf, Nat.factorial_succ]
        push_cast
        rw [show (-2 : ℚ) = -1 * 2 by norm_num, mul_pow]
        ring
      rw [this, mul_pow, ← pow_mul, mul_comm m 2, pow_mul]
      norm_num
    rw [leadingWeight, show 3 * (2 * (m + 1)) = 2 * (3 * (m + 1)) by ring, pow_mul
      (slotFactor _ _), hsq, ← pow_mul, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    rw [show (2 * m + 1) * (2 * (3 * (m + 1))) = 2 * ((2 * m + 1) * (3 * (m + 1))) by ring,
      pow_mul ((-1 : ℤ) : ℚ)]
    norm_num
    rw [inv_mul_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))]
  · rfl

end Export
