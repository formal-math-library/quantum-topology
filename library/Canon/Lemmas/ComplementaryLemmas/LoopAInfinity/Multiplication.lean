import Canon.Lemmas.ComplementaryLemmas.LoopAInfinity.Concatenation
import Canon.Lemmas.ComplementaryLemmas.LoopAInfinity.Widths

/-!
# Products of loops along bracketed words

For a word of `n` letters with brackets of lengths `k`, the loops `g 0, …, g (n - 1)` are run
through one after the other, with the widths of `LoopAInfinity.Widths`. This product is continuous
in the lengths and the loops (`continuous_product`). If a bracket has length one, then the product
is that of the outer word, in which the bracket is one letter, with the product of the bracket as
the loop of this letter (`product_eq`).
-/

noncomputable section

namespace ComplementaryLemmas.LoopAInfinity

open Finset

/-- The lengths of the brackets of a word. -/
abbrev Lengths : Type :=
  {k : ℕ → ℕ → ℝ // ∀ i j, k i j ∈ Set.Icc 0 1}

/-- The widths of the letters of a word of `n` letters. -/
def widths (n : ℕ) (k : Lengths) : Widths :=
  ⟨share k.1 0 n, share_pos k.2 0 n⟩

/-- The widths depend continuously on the lengths. -/
theorem continuous_widths (n : ℕ) : Continuous (widths n) :=
  continuous_induced_rng.2 (continuous_pi fun p => continuous_share (fun k : Lengths => k.2)
    (fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)) 0 n p)

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- The product of the loops `g 0, …, g (n - 1)` along a word with brackets of lengths `k`. -/
def product (n : ℕ) (k : Lengths) (g : ℕ → Path x x) : Path x x :=
  concat n (widths n k) g

/-- The product depends continuously on the lengths and on the loops. -/
theorem continuous_product (n : ℕ) :
    Continuous fun p : Lengths × (ℕ → Path x x) => product n p.1 p.2 :=
  (continuous_concat n).comp ((continuous_widths n).prodMap continuous_id)

/-- A word of two letters: the loops one after the other. -/
theorem product_two (k : Lengths) (g : ℕ → Path x x) : product 2 k g = (g 0).trans (g 1) := by
  refine concat_two _ _ ?_
  have (p : ℕ) (hp : p < 2) : share k.1 0 2 p = 1 := prod_eq_one fun e he => by
    have := mem_around.1 he
    rw [show e.2 = e.1 + 1 by omega, factor_succ]
  exact (this 0 (by omega)).trans (this 1 (by omega)).symm

/-- The places between the letters of a word in which the letters from `a` to `a + s` are taken as
one letter. -/
def place (a s q : ℕ) : ℕ :=
  if q ≤ a then q else q + s - 1

/-- These places keep their order. -/
theorem strictMono_place {a s : ℕ} (h : 2 ≤ s) : StrictMono (place a s) :=
  strictMono_nat_of_lt_succ fun q => by
    unfold place
    split_ifs <;> omega

/-- The widths in an interval of letters that is numbered from zero. -/
theorem share_shift {k k₂ : Lengths} {a l p : ℕ}
    (hk₂ : ∀ i j, i + 2 ≤ j → j ≤ l → j - i < l → k₂.1 i j = k.1 (a + i) (a + j)) (hl : 2 ≤ l) :
    share k.1 a (a + l) (a + p) = share k₂.1 0 l p := by
  by_cases hp : p < l
  · have H : IsBlockSequence k.1 (a + ·) l :=
      { strictMono := fun _ _ h => Nat.add_lt_add_left h a
        block := fun q _ => .inl rfl
        exists_eq := fun e h _ _ _ =>
          .inr ⟨e.1 - a, e.2 - a, by ext <;> dsimp only at * <;> omega⟩ }
    refine (H.share_eq k.2 hk₂ p.zero_le hp hl le_rfl le_rfl (a + p).lt_succ_self).trans ?_
    change share k.1 (a + p) (a + p + 1) (a + p) * factor k.1 (a + p) (a + p + 1) * _ = _
    rw [share_succ, factor_succ, one_mul, one_mul]
  · rw [share_of_le _ (by omega), share_of_le _ (by omega)]

/-- The product along a word in which the bracket `(a, a + s)` has length one. -/
theorem product_eq {k k₁ k₂ : Lengths} {a s n : ℕ} (hs : 2 ≤ s) (hb : a + s ≤ n) (hn : s < n)
    (h1 : k.1 a (a + s) = 1)
    (hk : ∀ i j, i < j → j ≤ n → k.1 i j ≠ 0 →
      a ≤ i ∧ j ≤ a + s ∨ i ≤ a ∧ a + s ≤ j ∨ j ≤ a ∨ a + s ≤ i)
    (hk₁ : ∀ i j, i + 2 ≤ j → j + s ≤ n + 1 → j - i + s < n + 1 →
      k₁.1 i j = k.1 (place a s i) (place a s j))
    (hk₂ : ∀ i j, i + 2 ≤ j → j ≤ s → j - i < s → k₂.1 i j = k.1 (a + i) (a + j))
    (g : ℕ → Path x x) :
    product n k g = product (n + 1 - s) k₁ fun q =>
      if q < a then g q else if q = a then product s k₂ fun p => g (a + p) else g (q + s - 1) := by
  have hφ := strictMono_place (a := a) hs
  have hφ0 : place a s 0 = 0 := if_pos a.zero_le
  have hφa : place a s a = a := if_pos le_rfl
  have hφb : place a s (a + 1) = a + s := by
    unfold place
    split_ifs <;> omega
  have hφm : place a s (n + 1 - s) = n := by
    unfold place
    split_ifs <;> omega
  have hφs {q : ℕ} (hq : q ≠ a) : place a s (q + 1) = place a s q + 1 := by
    unfold place
    split_ifs <;> omega
  have H : IsBlockSequence k.1 (place a s) (n + 1 - s) :=
    { strictMono := hφ
      block := fun q _ => by
        by_cases hq : q = a
        · exact .inr (by rw [hq, hφa, hφb, h1])
        · exact .inl (hφs hq)
      exists_eq := fun e _ he hen h0 => by
        have hout {i : ℕ} (hi : i ≤ a ∨ a + s ≤ i) : ∃ q, place a s q = i := by
          rcases hi with hi | hi
          · exact ⟨i, if_pos hi⟩
          · refine ⟨i + 1 - s, ?_⟩
            unfold place
            split_ifs <;> omega
        have key : e.1 ≤ a ∨ a + s ≤ e.1 → e.2 ≤ a ∨ a + s ≤ e.2 →
            ∃ i j, (place a s i, place a s j) = e :=
          fun h h' => (hout h).elim fun i hi => (hout h').elim fun j hj => ⟨i, j, Prod.ext hi hj⟩
        rcases hk e.1 e.2 he (hen.trans hφm.le) h0 with h | h | h | h
        · exact .inl ⟨a, by omega, hφa.trans_le h.1, h.2.trans hφb.ge⟩
        · exact .inr (key (.inl h.1) (.inr h.2))
        · exact .inr (key (.inl (by omega)) (.inl h))
        · exact .inr (key (.inr h) (.inr (by omega))) }
  have hshare {q p : ℕ} (hq : q < n + 1 - s) (hp : p < place a s (q + 1) - place a s q) :=
    H.share_eq k.2 (fun i j h h' h'' => hk₁ i j h (by omega) (by omega)) q.zero_le hq (by omega)
      le_rfl (Nat.le_add_right _ p) (by omega)
  rw [hφ0, hφm] at hshare
  have key := concat_blocks hφ.monotone hφ0 (by omega) (widths n k) (widths (n + 1 - s) k₁)
    (fun q hq => ?_) g (fun q => ⟨fun p => share k.1 (place a s q) (place a s (q + 1))
      (place a s q + p), fun p => share_pos k.2 _ _ _⟩)
    (fun q => factor k.1 (place a s q) (place a s (q + 1)) * share k₁.1 0 (n + 1 - s) q)
    fun q hq p hp => (hshare hq hp).trans (by ring)
  · rw [hφm] at key
    refine key.trans (congrArg (concat _ _) (funext fun q => ?_))
    by_cases hq : q = a
    · subst hq
      rw [if_neg (lt_irrefl q), if_pos rfl, hφa, hφb, Nat.add_sub_cancel_left]
      exact congrArg (concat s · _) (Subtype.ext (funext fun p => share_shift hk₂ hs))
    · rw [hφs hq, Nat.add_sub_cancel_left, concat_one, if_neg hq, add_zero]
      unfold place
      split_ifs <;> first | rfl | omega
  · refine Eq.trans ?_ (sum_congr rfl fun p hp => (hshare hq (mem_range.1 hp)).symm)
    rw [← sum_mul, ← sum_mul, ← sum_Ico_eq_sum_range]
    exact ((congrArg (· * _) (H.mass_mul_factor k.2 hq)).trans (one_mul _)).symm

end ComplementaryLemmas.LoopAInfinity
