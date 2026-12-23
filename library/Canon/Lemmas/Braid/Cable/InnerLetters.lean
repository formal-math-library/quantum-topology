import Canon.Lemmas.Braid.Cable.Relations
import Canon.Lemmas.Braid.Cable.Holonomy

/-!
# A cabled braid carries the letters inside its cables along

A letter between two neighbouring strands of one cable at the start of a cabled braid is, read at
the end of the braid, the letter between the same two strands
(`Braid.σ_innerLetter_mul_cableBraid`): the positive braid of an exchange of slots passes an Artin
generator whose two points it keeps next to each other in the same order.

## Main definitions

* `Braid.innerLetter`: the index of the letter between the strands `j` and `j + 1` of a cable.
-/

noncomputable section

namespace Braid

open Garside.Perm

/-- The positive braid of a permutation passes a generator whose two points it sends to the two
neighbouring points of another one in their order. -/
theorem σ_mul_positivePermBraid {N : ℕ} (v : Equiv.Perm (Fin N)) {i j : Fin (N - 1)}
    (hlo : (v ⟨i.val, by omega⟩).val = j.val) (hhi : (v ⟨i.val + 1, by omega⟩).val = j.val + 1) :
    BraidGroup.σ j * Hecke.positivePermBraid v = Hecke.positivePermBraid v * BraidGroup.σ i := by
  obtain _ | m := N
  · exact absurd i.isLt (by simp)
  obtain ⟨a, ha⟩ : ∃ a : Fin m, a.val = i.val := ⟨⟨i.val, i.isLt⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin m, b.val = j.val := ⟨⟨j.val, j.isLt⟩, rfl⟩
  have hva : v a.castSucc = b.castSucc := Fin.ext (by
    rw [show a.castSucc = (⟨i.val, by omega⟩ : Fin (m + 1)) from Fin.ext ha]
    exact hlo.trans hb.symm)
  have hvb : v a.succ = b.succ := Fin.ext (by
    rw [show a.succ = (⟨i.val + 1, by omega⟩ : Fin (m + 1)) from Fin.ext (by simp [ha])]
    simp [hhi, hb])
  have hconj : v * adjSwap a = adjSwap b * v := by
    rw [adjSwap, adjSwap, ← hva, ← hvb]
    exact Equiv.mul_swap_eq_swap_mul v _ _
  have h₁ : invCount (v * adjSwap a) = invCount v + invCount (adjSwap a) := by
    rw [invCount_adjSwap]
    refine invCount_mul_adjSwap_of_lt ?_
    rw [hva, hvb]
    exact Fin.castSucc_lt_succ
  have h₂ : invCount (adjSwap b * v) = invCount (adjSwap b) + invCount v := by
    rw [invCount_adjSwap, Nat.add_comm 1]
    refine invCount_adjSwap_mul_of_lt ?_
    rw [← hva, ← hvb, Equiv.Perm.inv_def, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact Fin.castSucc_lt_succ
  have hi : BraidGroup.σ (n := m + 1) i = BraidGroup.σ (n := m + 1) a :=
    congrArg BraidGroup.σ (Fin.ext ha.symm)
  have hj : BraidGroup.σ (n := m + 1) j = BraidGroup.σ (n := m + 1) b :=
    congrArg BraidGroup.σ (Fin.ext hb.symm)
  rw [hi, hj]
  change _ * permBraid (fun l : Fin m => BraidGroup.σ (n := m + 1) l) v =
    permBraid (fun l : Fin m => BraidGroup.σ (n := m + 1) l) v * _
  conv_lhs => rw [← permBraid_adjSwap (braidRel_σ m) b, ← permBraid_mul (braidRel_σ m) h₂, ← hconj]
  rw [permBraid_mul (braidRel_σ m) h₁, permBraid_adjSwap (braidRel_σ m)]

variable {n : ℕ} (s : Fin n → ℕ) {N : ℕ} (hN : ∑ a, s a = N)

/-- The next strand of a cable stands in the next slot. -/
theorem val_cableSlot_succ (e : Fin n ≃ Fin n) (a : Fin n) {j : ℕ} (hj : j + 1 < s a) :
    (cableSlot s hN e ⟨a, ⟨j + 1, hj⟩⟩ : ℕ) = (cableSlot s hN e ⟨a, ⟨j, by omega⟩⟩ : ℕ) + 1 := by
  rw [cableSlot_val, cableSlot_val]
  simp only []
  omega

/-- The index of the Artin generator between the strands `j` and `j + 1` of a cable. -/
def innerLetter (e : Fin n ≃ Fin n) (a : Fin n) {j : ℕ} (hj : j + 1 < s a) : Fin (N - 1) :=
  ⟨(cableSlot s hN e ⟨a, ⟨j, by omega⟩⟩ : ℕ), by
    have h₁ := val_cableSlot_succ s hN e a hj
    have h₂ := (cableSlot s hN e ⟨a, ⟨j + 1, hj⟩⟩).isLt
    omega⟩

/-- An exchange of slots carries a letter inside a cable to the letter between the same strands. -/
theorem σ_innerLetter_mul_positivePermBraid (e e' : Fin n ≃ Fin n) (a : Fin n) {j : ℕ}
    (hj : j + 1 < s a) :
    BraidGroup.σ (innerLetter s hN e a hj) * Hecke.positivePermBraid (cableExchange s hN e e') =
      Hecke.positivePermBraid (cableExchange s hN e e') *
        BraidGroup.σ (innerLetter s hN e' a hj) := by
  refine σ_mul_positivePermBraid _ ?_ ?_
  · rw [show (⟨(innerLetter s hN e' a hj).val, by omega⟩ : Fin N) =
      cableSlot s hN e' ⟨a, ⟨j, by omega⟩⟩ from Fin.ext rfl]
    simp [cableExchange, innerLetter]
  · rw [show (⟨(innerLetter s hN e' a hj).val + 1, by omega⟩ : Fin N) =
      cableSlot s hN e' ⟨a, ⟨j + 1, hj⟩⟩ from Fin.ext (val_cableSlot_succ s hN e' a hj).symm]
    simp [cableExchange, innerLetter, val_cableSlot_succ s hN e a hj]

/-- **A cabled braid carries a letter inside a cable to the letter between the same strands.** -/
theorem σ_innerLetter_mul_cableBraid (w : List (Fin (n - 1) × Bool)) (e : Fin n ≃ Fin n)
    (a : Fin n) {j : ℕ} (hj : j + 1 < s a) :
    BraidGroup.σ (innerLetter s hN e a hj) * cableBraid s hN w e =
      cableBraid s hN w e * BraidGroup.σ (innerLetter s hN (slotsAfter w e) a hj) := by
  induction w generalizing e with
  | nil => simp [cableBraid, slotsAfter]
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    have hstep : BraidGroup.σ (innerLetter s hN e a hj) * cableStep s hN e (i, b) =
        cableStep s hN e (i, b) *
          BraidGroup.σ (innerLetter s hN (e.trans (slotSwap i)) a hj) := by
      cases b
      · rw [cableStep_eq_false, mul_inv_eq_iff_eq_mul, mul_assoc,
          σ_innerLetter_mul_positivePermBraid, ← mul_assoc, inv_mul_cancel, one_mul]
      · rw [cableStep_eq_true, σ_innerLetter_mul_positivePermBraid]
    rw [cableBraid, slotsAfter, ← mul_assoc, hstep, mul_assoc, ih, ← mul_assoc]

/-- Two neighbouring slots in one cable are the two slots of a letter inside it. -/
theorem exists_innerLetter_eq (e : Fin n ≃ Fin n) (i : Fin (N - 1))
    (h : ((cableSlot s hN e).symm ⟨i.val, by omega⟩).1 =
      ((cableSlot s hN e).symm ⟨i.val + 1, by omega⟩).1) :
    ∃ (a : Fin n) (j : ℕ) (hj : j + 1 < s a), innerLetter s hN e a hj = i := by
  obtain ⟨⟨a, p⟩, hp⟩ := (cableSlot s hN e).surjective ⟨i.val, by omega⟩
  obtain ⟨⟨a', q⟩, hq⟩ := (cableSlot s hN e).surjective ⟨i.val + 1, by omega⟩
  rw [← hp, ← hq, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  obtain rfl : a = a' := h
  have hp' := congrArg Fin.val hp
  have hq' := congrArg Fin.val hq
  rw [cableSlot_val] at hp' hq'
  have hpq : p.val + 1 = q.val := by
    simp only at hp' hq'
    omega
  exact ⟨a, p.val, hpq ▸ q.isLt, Fin.ext (by simpa [innerLetter] using congrArg Fin.val hp)⟩

/-- The two slots of a letter inside a cable lie in this cable. -/
theorem innerLetter_fst (e : Fin n ≃ Fin n) (a : Fin n) {j : ℕ} (hj : j + 1 < s a) :
    ((cableSlot s hN e).symm ⟨(innerLetter s hN e a hj).val, by omega⟩).1 = a ∧
      ((cableSlot s hN e).symm ⟨(innerLetter s hN e a hj).val + 1, by omega⟩).1 = a := by
  constructor
  · rw [show (⟨(innerLetter s hN e a hj).val, by omega⟩ : Fin N) =
      cableSlot s hN e ⟨a, ⟨j, by omega⟩⟩ from Fin.ext rfl, Equiv.symm_apply_apply]
  · rw [show (⟨(innerLetter s hN e a hj).val + 1, by omega⟩ : Fin N) =
      cableSlot s hN e ⟨a, ⟨j + 1, hj⟩⟩ from Fin.ext (val_cableSlot_succ s hN e a hj).symm,
      Equiv.symm_apply_apply]

end Braid
