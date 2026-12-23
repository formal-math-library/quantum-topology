/-
Twists with a strand doubled.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.BraidDoubling
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ForgetStrands

/-!
# Twists with a strand doubled

The twist of two strands with a strand doubled is a twist, or the product of the twists of one
strand with the two copies of the other.

## Main results

* `FiniteTypeFoundations.PureBraid.doubled_A_of_ne`, `doubled_A_left`, `doubled_A_right`.
-/

noncomputable section

open Braid Braid.BraidGroup Braid.PureBraidGroup Braid.Combing

namespace FiniteTypeFoundations.PureBraid

variable {n : ℕ}

/-- The generator at `k` and `k + d + 1` with the strand at `p` doubled, in positions. -/
private theorem doubled_pureGen : ∀ (d k : ℕ) (p : Fin n), k + d + 1 < n →
    doubled p (pureGen (gen n) k d) =
      if (p : ℕ) < k then pureGen (gen (n + 1)) (k + 1) d
      else if (p : ℕ) = k then pureGen (gen (n + 1)) k (d + 1) * pureGen (gen (n + 1)) (k + 1) d
      else if (p : ℕ) < k + d + 1 then pureGen (gen (n + 1)) k (d + 1)
      else if (p : ℕ) = k + d + 1 then pureGen (gen (n + 1)) k d * pureGen (gen (n + 1)) k (d + 1)
      else pureGen (gen (n + 1)) k d := by
  intro d
  have hc := gen_commute (n + 1)
  have hb := gen_braid (n + 1)
  induction d with
  | zero =>
    intro k p h
    have hs : (toPerm n (gen n k)).symm p = toPerm n (gen n k) p := by
      rw [toPerm_gen (by omega : k < n - 1), Equiv.symm_swap]
    have hv : ((toPerm n (gen n k) p : Fin n) : ℕ) = natSwap k p := by
      rw [toPerm_gen (by omega : k < n - 1), Combing.val_swap_apply]; rfl
    rw [pureGen_zero, doubled_mul, hs, doubled_gen (by omega), doubled_gen (by omega), hv]
    simp only [pureGen_succ, pureGen_zero, Nat.zero_add, Nat.add_zero]
    rcases (by omega : (p : ℕ) < k ∨ (p : ℕ) = k ∨ (p : ℕ) = k + 1 ∨ k + 1 < (p : ℕ)) with
      e | e | e | e
    · rw [if_pos e, natSwap_of_ne (by omega) (by omega), doubledGen_of_lt e]
    · rw [if_neg (by omega), if_pos e, e, natSwap_left, doubledGen_left, doubledGen_right]
      group
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos e, e, natSwap_right,
        doubledGen_left, doubledGen_right]
      have h' := hb k (by omega)
      generalize gen (n + 1) k = a at h' ⊢
      generalize gen (n + 1) (k + 1) = b at h' ⊢
      have h₂ : a⁻¹ * b * a = b * a * b⁻¹ := by
        rw [show b * a * b⁻¹ = a⁻¹ * (a * b * a) * b⁻¹ by group, h']; group
      calc a * b * (b * a) = a * a * ((a⁻¹ * b * a) * (a⁻¹ * b * a)) := by group
        _ = _ := by rw [h₂]; group
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        natSwap_of_ne (by omega) (by omega), doubledGen_of_gt e]
  | succ d ih =>
    intro k p h
    set i := k + d + 1 with hi
    set q := toPerm n (gen n i) p with hqdef
    have hs : (toPerm n (gen n i)).symm p = q := by
      rw [hqdef, toPerm_gen (by omega : i < n - 1), Equiv.symm_swap]
    have hv : (q : ℕ) = natSwap i p := by
      rw [hqdef, toPerm_gen (by omega : i < n - 1), Combing.val_swap_apply]; rfl
    have hfix : (toPerm n (pureGen (gen n) k d)).symm q = q := by
      rw [show pureGen (gen n) k d = A (⟨k, by omega⟩ : Fin n) ⟨i, by omega⟩ from
        (A_eq_pureGen k d rfl (by simp [hi])).symm, show toPerm n (A (⟨k, by omega⟩ : Fin n)
          ⟨i, by omega⟩) = 1 from A_mem _ _]
      rfl
    rw [pureGen_succ, ← hi, mul_assoc, doubled_mul, hs, doubled_mul, hfix, doubled_inv,
      show toPerm n (gen n i) q = p by rw [← hs, Equiv.apply_symm_apply],
      doubled_gen (by omega), ih k q (by omega), hv]
    have e₁ : ∀ j e : ℕ, pureGen (gen (n + 1)) j (e + 1) =
        gen (n + 1) (j + e + 1) * pureGen (gen (n + 1)) j e * (gen (n + 1) (j + e + 1))⁻¹ :=
      fun j e => pureGen_succ _ _ _
    have up : gen (n + 1) (i + 1) * pureGen (gen (n + 1)) k (d + 1) * (gen (n + 1) (i + 1))⁻¹ =
        pureGen (gen (n + 1)) k (d + 2) := by
      rw [e₁ k (d + 1), show k + (d + 1) + 1 = i + 1 by omega]
    rcases (by omega : (p : ℕ) < k ∨ (p : ℕ) = k ∨ (k < (p : ℕ) ∧ (p : ℕ) < i) ∨ (p : ℕ) = i ∨
        (p : ℕ) = i + 1 ∨ i + 1 < (p : ℕ)) with e | e | e | e | e | e
    · rw [natSwap_of_ne (by omega) (by omega), doubledGen_of_lt (by omega), if_pos e, if_pos e,
        e₁ (k + 1) d, show k + 1 + d + 1 = i + 1 by omega]
      group
    · rw [natSwap_of_ne (by omega) (by omega), doubledGen_of_lt (by omega), if_neg (by omega),
        if_pos e, if_neg (by omega), if_pos e, ← up, e₁ (k + 1) d,
        show k + 1 + d + 1 = i + 1 by omega]
      group
    · rw [natSwap_of_ne (by omega) (by omega), doubledGen_of_lt e.2, if_neg (by omega),
        if_neg (by omega), if_pos e.2, if_neg (by omega), if_neg (by omega), if_pos (by omega),
        ← up]
      group
    · rw [e, natSwap_left, doubledGen_left, if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega), ← up, e₁ k d, ← hi]
      group
    · have hfar : gen (n + 1) (i + 1) * pureGen (gen (n + 1)) k d * (gen (n + 1) (i + 1))⁻¹ =
          pureGen (gen (n + 1)) k d := by
        rw [(commute_pureGen_of_gt hc d (by omega : k + d + 2 ≤ i + 1)).eq, mul_inv_cancel_right]
      have hmid : gen (n + 1) i * pureGen (gen (n + 1)) k (d + 2) * (gen (n + 1) i)⁻¹ =
          pureGen (gen (n + 1)) k (d + 2) := by
        rw [(commute_pureGen_mid hc hb (by omega : k < i) (by omega : i < k + (d + 2))
          (by omega)).eq, mul_inv_cancel_right]
      rw [e, natSwap_right, doubledGen_right, if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos hi, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega)]
      calc _ = gen (n + 1) i * ((gen (n + 1) (i + 1) * pureGen (gen (n + 1)) k d *
            (gen (n + 1) (i + 1))⁻¹) * (gen (n + 1) (i + 1) * pureGen (gen (n + 1)) k (d + 1) *
              (gen (n + 1) (i + 1))⁻¹)) * (gen (n + 1) i)⁻¹ := by group
        _ = gen (n + 1) i * pureGen (gen (n + 1)) k d * (gen (n + 1) i)⁻¹ *
            (gen (n + 1) i * pureGen (gen (n + 1)) k (d + 2) * (gen (n + 1) i)⁻¹) := by
          rw [hfar, up]; group
        _ = _ := by rw [hmid, e₁ k d, ← hi]
    · rw [natSwap_of_ne (by omega) (by omega), doubledGen_of_gt e, if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), e₁ k d, ← hi]
      group

/-- **The twist of two other strands.** -/
theorem doubled_A_of_ne (p : Fin n) {s t : Fin n} (hs : s ≠ p) (ht : t ≠ p) :
    doubled p (A s t) = A (p.castSucc.succAbove s) (p.castSucc.succAbove t) := by
  wlog hst : s < t generalizing s t
  · rcases (not_lt.1 hst).eq_or_lt with rfl | h
    · simp
    · rw [A_symm, this ht hs h, A_symm]
  obtain ⟨d, hd⟩ : ∃ d, t.val = s.val + d + 1 :=
    ⟨t.val - s.val - 1, by rw [Fin.lt_def] at hst; omega⟩
  rw [A_eq_pureGen s.val d rfl hd, doubled_pureGen d s.val p (hd ▸ t.isLt)]
  have hs' : (s : ℕ) ≠ p := fun e => hs (Fin.ext e)
  have ht' : (t : ℕ) ≠ p := fun e => ht (Fin.ext e)
  have hval : ∀ x : Fin n, ((p.castSucc.succAbove x : Fin (n + 1)) : ℕ) =
      if (x : ℕ) < p then (x : ℕ) else (x : ℕ) + 1 := fun x => by
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> simp
  rcases (by omega : (p : ℕ) < s ∨ ((s : ℕ) < p ∧ (p : ℕ) < t) ∨ (t : ℕ) < p) with e | e | e
  · rw [if_pos e, A_eq_pureGen (s.val + 1) d (by rw [hval, if_neg (by omega)])
      (by rw [hval, if_neg (by omega)]; omega)]
  · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
      A_eq_pureGen s.val (d + 1) (by rw [hval, if_pos e.1])
        (by rw [hval, if_neg (by omega)]; omega)]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      A_eq_pureGen s.val d (by rw [hval, if_pos (by omega)]) (by rw [hval, if_pos e]; omega)]

/-- **The twist of the doubled strand with a later one.** -/
theorem doubled_A_left {p t : Fin n} (h : p < t) :
    doubled p (A p t) = A p.castSucc t.succ * A p.succ t.succ := by
  obtain ⟨d, hd⟩ : ∃ d, t.val = p.val + d + 1 :=
    ⟨t.val - p.val - 1, by rw [Fin.lt_def] at h; omega⟩
  rw [A_eq_pureGen p.val d rfl hd, doubled_pureGen d p.val p (hd ▸ t.isLt), if_neg (by omega),
    if_pos rfl, A_eq_pureGen (s := p.castSucc) p.val (d + 1) rfl (by simp; omega),
    A_eq_pureGen (s := p.succ) (p.val + 1) d rfl (by simp; omega)]

/-- **The twist of the doubled strand with an earlier one.** -/
theorem doubled_A_right {p s : Fin n} (h : s < p) :
    doubled p (A s p) = A s.castSucc p.castSucc * A s.castSucc p.succ := by
  obtain ⟨d, hd⟩ : ∃ d, p.val = s.val + d + 1 :=
    ⟨p.val - s.val - 1, by rw [Fin.lt_def] at h; omega⟩
  rw [A_eq_pureGen s.val d rfl hd, doubled_pureGen d s.val p (hd ▸ p.isLt), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos hd,
    A_eq_pureGen (s := s.castSucc) (t := p.castSucc) s.val d rfl (by simp [hd]),
    A_eq_pureGen (s := s.castSucc) (t := p.succ) s.val (d + 1) rfl (by simp; omega)]

end FiniteTypeFoundations.PureBraid

end
