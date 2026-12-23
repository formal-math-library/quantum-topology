import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Logic.Equiv.Fintype

/-!
# Cycles of a first-return permutation and of a product with a transposition

Two facts on the cycles of permutations, used for the faces of a combinatorial map after a move:
a permutation that is the first-return map of another one along an injection has the cycles that
the other cuts out on the image, and multiplying by the transposition of two points of different
cycles joins the two cycles.

## Main results

* `CombinatorialMapB.sameCycle_iff_of_firstReturn`
* `CombinatorialMapB.sameCycle_mul_swap_iff`
-/

namespace CombinatorialMapB

section Perm

variable {α β : Type*}

/-- A permutation `f'` of `β` that is the first-return map of a permutation `f` of `α` along an
injection `ι : β → α` (the image of `f' x` is the first of `f (ι x)`, `f (f (ι x))`, … that lies
in the image of `ι`) has the cycles that `f` cuts out on the image: two points lie in one
cycle of `f'` exactly when their images lie in one cycle of `f`. -/
theorem sameCycle_iff_of_firstReturn [Finite α] [Finite β] (f : Equiv.Perm α)
    (f' : Equiv.Perm β) (ι : β → α) (hι : Function.Injective ι)
    (h : ∀ x, ∃ n : ℕ, ι (f' x) = f^[n + 1] (ι x) ∧ ∀ m < n, f^[m + 1] (ι x) ∉ Set.range ι)
    (x y : β) : f'.SameCycle x y ↔ f.SameCycle (ι x) (ι y) := by
  constructor
  · intro hs
    obtain ⟨k, rfl⟩ := hs.exists_nat_pow_eq
    clear hs
    induction k with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ k ih =>
      refine ih.trans ?_
      obtain ⟨n, hn, -⟩ := h ((f' ^ k) x)
      refine ⟨(n + 1 : ℕ), ?_⟩
      rw [zpow_natCast, pow_succ' f', Equiv.Perm.mul_apply, hn, Equiv.Perm.iterate_eq_pow]
  · intro hs
    obtain ⟨k, hk⟩ := hs.exists_nat_pow_eq
    clear hs
    induction k using Nat.strong_induction_on generalizing x with
    | _ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · rw [pow_zero, Equiv.Perm.one_apply] at hk
        rw [hι hk]
      · obtain ⟨n, hn, hm⟩ := h x
        have hnk : n + 1 ≤ k := by
          by_contra hlt
          have h1 : k - 1 < n := by omega
          have h2 := hm (k - 1) h1
          rw [Nat.sub_add_cancel hpos, Equiv.Perm.iterate_eq_pow, hk] at h2
          exact h2 ⟨y, rfl⟩
        have h3 : (f ^ (k - (n + 1))) (ι (f' x)) = ι y := by
          rw [hn, Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.mul_apply, ← pow_add,
            Nat.sub_add_cancel hnk, hk]
        have h4 := ih (k - (n + 1)) (by omega) (f' x) h3
        exact (show f'.SameCycle x (f' x) from ⟨1, by simp⟩).trans h4

/-- If `a` and `b` lie in different cycles of a permutation `σ`, then in `σ * swap a b` the
cycle of `a` runs through the whole cycle of `b` in `σ`. -/
theorem sameCycle_mul_swap_of_sameCycle [Finite α] [DecidableEq α] (σ : Equiv.Perm α)
    {a b u : α} (hab : ¬ σ.SameCycle a b) (hu : σ.SameCycle b u) :
    (σ * Equiv.swap a b).SameCycle a u := by
  have hex : ∃ j : ℕ, 0 < j ∧ (σ ^ j) b = u := by
    obtain ⟨i, hi, -, hiu⟩ := hu.exists_pow_eq''
    exact ⟨i, hi, hiu⟩
  classical
  have hj := Nat.find_spec hex
  have hmin : ∀ i, 0 < i → i < Nat.find hex → (σ ^ i) b ≠ u := fun i hi hlt hiu =>
    Nat.find_min hex hlt ⟨hi, hiu⟩
  have key : ∀ i, 0 < i → i ≤ Nat.find hex → ((σ * Equiv.swap a b) ^ i) a = (σ ^ i) b := by
    intro i hi
    induction i with
    | zero => exact absurd hi (lt_irrefl 0)
    | succ i ih =>
      intro hle
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · simp
      · rw [pow_succ', Equiv.Perm.mul_apply, ih hipos (by omega), Equiv.Perm.mul_apply,
          pow_succ' σ, Equiv.Perm.mul_apply]
        congr 1
        refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
        · intro h
          exact hab (Equiv.Perm.SameCycle.symm ⟨(i : ℕ), by rw [zpow_natCast]; exact h⟩)
        · intro h
          refine hmin (Nat.find hex - i) (by omega) (by omega) ?_
          have h2 : (σ ^ (Nat.find hex - i)) ((σ ^ i) b) = u := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
            exact hj.2
          rwa [h] at h2
  exact ⟨(Nat.find hex : ℕ), by rw [zpow_natCast, key _ hj.1 le_rfl]; exact hj.2⟩

/-- Multiplying a permutation `σ` by the transposition of two points `a`, `b` of different
cycles joins the two cycles and leaves the other cycles as they are. -/
theorem sameCycle_mul_swap_iff [Finite α] [DecidableEq α] (σ : Equiv.Perm α) {a b : α}
    (hab : ¬ σ.SameCycle a b) (u w : α) :
    (σ * Equiv.swap a b).SameCycle u w ↔
      σ.SameCycle u w ∨ ((σ.SameCycle a u ∨ σ.SameCycle b u) ∧
        (σ.SameCycle a w ∨ σ.SameCycle b w)) := by
  have hba : ¬ σ.SameCycle b a := fun h => hab h.symm
  have hab' : (σ * Equiv.swap a b).SameCycle a b :=
    sameCycle_mul_swap_of_sameCycle σ hab (Equiv.Perm.SameCycle.refl _ _)
  have hK : ∀ u, (σ.SameCycle a u ∨ σ.SameCycle b u) → (σ * Equiv.swap a b).SameCycle a u := by
    rintro u (h | h)
    · have := sameCycle_mul_swap_of_sameCycle σ hba h
      rw [Equiv.swap_comm] at this
      exact hab'.trans this
    · exact sameCycle_mul_swap_of_sameCycle σ hab h
  constructor
  · intro hs
    obtain ⟨k, rfl⟩ := hs.exists_nat_pow_eq
    clear hs
    induction k with
    | zero => exact Or.inl (Equiv.Perm.SameCycle.refl _ _)
    | succ k ih =>
      have hstep : ∀ v, σ.SameCycle v ((σ * Equiv.swap a b) v) ∨
          ((σ.SameCycle a v ∨ σ.SameCycle b v) ∧
            (σ.SameCycle a ((σ * Equiv.swap a b) v) ∨
              σ.SameCycle b ((σ * Equiv.swap a b) v))) := by
        intro v
        rw [Equiv.Perm.mul_apply]
        by_cases hva : v = a
        · subst hva
          rw [Equiv.swap_apply_left]
          exact Or.inr ⟨Or.inl (Equiv.Perm.SameCycle.refl _ _), Or.inr ⟨1, by simp⟩⟩
        · by_cases hvb : v = b
          · subst hvb
            rw [Equiv.swap_apply_right]
            exact Or.inr ⟨Or.inr (Equiv.Perm.SameCycle.refl _ _), Or.inl ⟨1, by simp⟩⟩
          · rw [Equiv.swap_apply_of_ne_of_ne hva hvb]
            exact Or.inl ⟨1, by simp⟩
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with h1 | ⟨h1, h2⟩ <;> rcases hstep (((σ * Equiv.swap a b) ^ k) u)
        with h3 | ⟨h3, h4⟩
      · exact Or.inl (h1.trans h3)
      · refine Or.inr ⟨?_, h4⟩
        rcases h3 with h3 | h3
        · exact Or.inl (h3.trans h1.symm)
        · exact Or.inr (h3.trans h1.symm)
      · refine Or.inr ⟨h1, ?_⟩
        rcases h2 with h2 | h2
        · exact Or.inl (h2.trans h3)
        · exact Or.inr (h2.trans h3)
      · exact Or.inr ⟨h1, h4⟩
  · rintro (h | ⟨hu, hw⟩)
    · by_cases hKu : σ.SameCycle a u ∨ σ.SameCycle b u
      · refine ((hK u hKu).symm).trans (hK w ?_)
        rcases hKu with h1 | h1
        · exact Or.inl (h1.trans h)
        · exact Or.inr (h1.trans h)
      · obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
        refine ⟨(k : ℕ), ?_⟩
        rw [zpow_natCast]
        clear h
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.Perm.mul_apply, pow_succ' σ,
            Equiv.Perm.mul_apply]
          congr 1
          refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
          · intro h1
            exact hKu (Or.inl (Equiv.Perm.SameCycle.symm ⟨(k : ℕ), by rw [zpow_natCast]; exact h1⟩))
          · intro h1
            exact hKu (Or.inr (Equiv.Perm.SameCycle.symm ⟨(k : ℕ), by rw [zpow_natCast]; exact h1⟩))
    · exact ((hK u hu).symm).trans (hK w hw)

end Perm

end CombinatorialMapB
