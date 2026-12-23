/-
The permutation of a stabilised marked word has one cycle exactly when that of the word has.
-/
import Canon.Lemmas.Braid.MarkedWord.Realise

/-!
# Stabilisation and the cycles of the strands

The stabilisation of a marked word on `n` strands adds a strand and, at the end of the word, a
crossing between the last old strand and the new one. The permutation of the new word is the
permutation of the old one, extended by fixing the new slot, followed by the transposition of
the last old slot and the new slot: the new slot is inserted in the cycle just before the last
old slot. So the strands of the new word form one cycle exactly when those of the old word do.

## Main results

* `Braid.MarkedWord.sameCycle_swap_mul_castSucc`, `Braid.MarkedWord.sameCycle_of_swap_mul`: the
  cycles of a permutation of `Fin n` and of the permutation of `Fin (n + 1)` obtained by
  inserting the last point before a given point.
* `Braid.MarkedWord.perm_lift_castSucc`, `Braid.MarkedWord.perm_lift_last`: the permutation of a
  lifted word.
* `Braid.MarkedWord.exists_sameCycle_stab_iff`: the strands of a stabilised word form one cycle
  exactly when the strands of the word do.
-/

namespace Braid

namespace MarkedWord

variable {n k : ℕ}

/-! ### Inserting a point in a cycle -/

section Insert

variable {p : Equiv.Perm (Fin n)} {P : Equiv.Perm (Fin (n + 1))}

/-- Let `P` act on the first `n` points of `Fin (n + 1)` as `p` does and fix the last point.
Two points in one cycle of `p` lie in one cycle of `P` followed by the transposition of the
point `a` and the last point. -/
theorem sameCycle_swap_mul_castSucc (hP : ∀ x, P x.castSucc = (p x).castSucc)
    (hl : P (Fin.last n) = Fin.last n) (a : Fin n) {x y : Fin n} (h : p.SameCycle x y) :
    (Equiv.swap a.castSucc (Fin.last n) * P).SameCycle x.castSucc y.castSucc := by
  have hlast : (Equiv.swap a.castSucc (Fin.last n) * P) (Fin.last n) = a.castSucc := by
    rw [Equiv.Perm.mul_apply, hl, Equiv.swap_apply_right]
  have step : ∀ z : Fin n,
      (Equiv.swap a.castSucc (Fin.last n) * P).SameCycle z.castSucc (p z).castSucc := by
    intro z
    by_cases hz : p z = a
    · have h1 : (Equiv.swap a.castSucc (Fin.last n) * P) z.castSucc = Fin.last n := by
        rw [Equiv.Perm.mul_apply, hP, hz, Equiv.swap_apply_left]
      refine ⟨2, ?_⟩
      rw [zpow_ofNat, pow_two, Equiv.Perm.mul_apply, h1, hlast, hz]
    · have h1 : (Equiv.swap a.castSucc (Fin.last n) * P) z.castSucc = (p z).castSucc := by
        rw [Equiv.Perm.mul_apply, hP]
        exact Equiv.swap_apply_of_ne_of_ne (fun e => hz (Fin.castSucc_injective n e))
          (Fin.castSucc_lt_last _).ne
      rw [← h1]
      exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction i with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (step _)

/-- Let `P` act on the first `n` points of `Fin (n + 1)` as `p` does and fix the last point.
Two points in one cycle of `P` followed by the transposition of the point `a` and the last
point give, the last point being read as `a`, two points in one cycle of `p`. -/
theorem sameCycle_of_swap_mul (hP : ∀ x, P x.castSucc = (p x).castSucc)
    (hl : P (Fin.last n) = Fin.last n) (a : Fin n) {z w : Fin (n + 1)}
    (h : (Equiv.swap a.castSucc (Fin.last n) * P).SameCycle z w) :
    p.SameCycle (Fin.lastCases a (fun x => x) z) (Fin.lastCases a (fun x => x) w) := by
  have step : ∀ z : Fin (n + 1), p.SameCycle (Fin.lastCases a (fun x => x) z)
      (Fin.lastCases a (fun x => x) ((Equiv.swap a.castSucc (Fin.last n) * P) z)) := by
    intro z
    induction z using Fin.lastCases with
    | last =>
      rw [Equiv.Perm.mul_apply, hl, Equiv.swap_apply_right, Fin.lastCases_last,
        Fin.lastCases_castSucc]
    | cast x =>
      rw [Equiv.Perm.mul_apply, hP, Fin.lastCases_castSucc]
      by_cases hx : p x = a
      · rw [hx, Equiv.swap_apply_left, Fin.lastCases_last, ← hx]
        exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
      · rw [Equiv.swap_apply_of_ne_of_ne (fun e => hx (Fin.castSucc_injective n e))
          (Fin.castSucc_lt_last _).ne, Fin.lastCases_castSucc]
        exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction i with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (step _)

/-- Let `P` act on the first `n` points of `Fin (n + 1)` as `p` does and fix the last point.
Then `P` followed by the transposition of the point `a` and the last point has one cycle exactly
when `p` has one cycle. -/
theorem exists_sameCycle_swap_mul_iff (hP : ∀ x, P x.castSucc = (p x).castSucc)
    (hl : P (Fin.last n) = Fin.last n) (a : Fin n) :
    (∃ k₀ : Fin (n + 1), ∀ s, (Equiv.swap a.castSucc (Fin.last n) * P).SameCycle k₀ s) ↔
      ∃ k₀ : Fin n, ∀ s, p.SameCycle k₀ s := by
  constructor
  · rintro ⟨k₀, h⟩
    exact ⟨Fin.lastCases a (fun x => x) k₀, fun s => by
      have h1 := sameCycle_of_swap_mul hP hl a (h s.castSucc)
      rwa [Fin.lastCases_castSucc] at h1⟩
  · rintro ⟨k₀, h⟩
    refine ⟨k₀.castSucc, fun s => ?_⟩
    induction s using Fin.lastCases with
    | last =>
      have h1 : (Equiv.swap a.castSucc (Fin.last n) * P) (Fin.last n) = a.castSucc := by
        rw [Equiv.Perm.mul_apply, hl, Equiv.swap_apply_right]
      have h2 : (Equiv.swap a.castSucc (Fin.last n) * P).SameCycle k₀.castSucc
          ((Equiv.swap a.castSucc (Fin.last n) * P) (Fin.last n)) := by
        rw [h1]
        exact sameCycle_swap_mul_castSucc hP hl a (h a)
      exact Equiv.Perm.sameCycle_apply_right.1 h2
    | cast x => exact sameCycle_swap_mul_castSucc hP hl a (h x)

end Insert

/-! ### The permutation of a lifted word -/

/-- The transposition of two neighbours among the first `n` of `n + 1` points moves the first
`n` points as the transposition among `n` points does. -/
theorem adjSwap_succ_castSucc (i : Fin (n - 1)) (x : Fin n) :
    BraidGroup.adjSwap (n + 1) ⟨i.val, by have := i.isLt; omega⟩ x.castSucc =
      (BraidGroup.adjSwap n i x).castSucc := by
  have hi := i.isLt
  apply Fin.ext
  by_cases h1 : x.val = i.val
  · rw [adjSwap_val_left (n := n + 1) ⟨i.val, by omega⟩ (k := x.castSucc) h1, Fin.val_castSucc,
      adjSwap_val_left i h1]
  · by_cases h2 : x.val = i.val + 1
    · rw [adjSwap_val_right (n := n + 1) ⟨i.val, by omega⟩ (k := x.castSucc) h2,
        Fin.val_castSucc, adjSwap_val_right i h2]
    · rw [adjSwap_val_other (n := n + 1) ⟨i.val, by omega⟩ (k := x.castSucc) h1 h2,
        Fin.val_castSucc, Fin.val_castSucc, adjSwap_val_other i h1 h2]

/-- The transposition of two neighbours among the first `n` of `n + 1` points fixes the last
point. -/
theorem adjSwap_succ_last (i : Fin (n - 1)) :
    BraidGroup.adjSwap (n + 1) ⟨i.val, by have := i.isLt; omega⟩ (Fin.last n) = Fin.last n := by
  have hi := i.isLt
  apply Fin.ext
  rw [adjSwap_val_other (n := n + 1) ⟨i.val, by omega⟩ (k := Fin.last n) (by simp; omega)
    (by simp; omega)]

/-- The permutation of a lifted word moves the old slots as the permutation of the word does. -/
theorem perm_lift_castSucc (u : MarkedWord n k) (x : Fin n) :
    u.lift.perm x.castSucc = (u.perm x).castSucc := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    have h : lift (a :: u) = (⟨a.1.val, by have := a.1.isLt; omega⟩, a.2) :: lift u := rfl
    rw [h, perm_cons, perm_cons, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      adjSwap_succ_castSucc, ih]

/-- The permutation of a lifted word fixes the new slot. -/
theorem perm_lift_last (u : MarkedWord n k) : u.lift.perm (Fin.last n) = Fin.last n := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have h : lift (a :: u) = (⟨a.1.val, by have := a.1.isLt; omega⟩, a.2) :: lift u := rfl
    rw [h, perm_cons, Equiv.Perm.mul_apply, adjSwap_succ_last, ih]

/-! ### Stabilisation -/

/-- The permutation of a stabilised word: that of the lifted word, followed by the transposition
of the last old slot and the new slot. -/
theorem perm_lift_append_singleton (hn : 0 < n) (u : MarkedWord n k) (x : Bool ⊕ Fin k) :
    (u.lift ++ [(⟨n - 1, by omega⟩, x)] : MarkedWord (n + 1) k).perm =
      Equiv.swap (Fin.castSucc ⟨n - 1, by omega⟩) (Fin.last n) * u.lift.perm := by
  rw [perm_append, perm_cons, perm_nil, one_mul]
  congr 1
  unfold BraidGroup.adjSwap
  congr 1
  exact Fin.ext (by simp; omega)

/-- The strands of a stabilised marked word form one cycle exactly when the strands of the word
do. -/
theorem exists_sameCycle_stab_iff (hn : 0 < n) (u : MarkedWord n k) (b : Bool) :
    (∃ k₀ : Fin (n + 1), ∀ s,
        (u.lift ++ [(⟨n - 1, by omega⟩, Sum.inl b)] : MarkedWord (n + 1) k).perm.SameCycle k₀ s) ↔
      ∃ k₀ : Fin n, ∀ s, u.perm.SameCycle k₀ s := by
  rw [perm_lift_append_singleton hn]
  exact exists_sameCycle_swap_mul_iff (perm_lift_castSucc u) (perm_lift_last u) _

end MarkedWord

end Braid
