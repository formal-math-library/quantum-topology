import Canon.Lemmas.Braid.Cable.Slots
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Garside.NormalForm
import Canon.Braid.Perm

/-!
# The cabled braid depends only on the braid and the slots of the cables

For cables of arbitrary, possibly different, numbers of strands the positive braid of two
successive exchanges of slots is the product of the two positive braids as soon as no two cables
change their order twice.  So the letters of a cabled word satisfy the relations of Artin, slot
by slot, and words of one braid have the same cabled braid.

## Main results

* `Braid.positivePermBraid_cableExchange_mul`: successive exchanges of slots.
* `Braid.cableBraid_eq_of_mk_eq`, `Braid.slotsAfter_cableBraid_eq_of_mk_eq`: words of one braid.
* `Braid.toPerm_cableBraid`: the permutation of a cabled braid.
-/

noncomputable section

namespace Braid

open Garside.Perm

variable {n : ℕ} (s : Fin n → ℕ) {N : ℕ} (hN : ∑ a, s a = N)

/-- The exchange of the slots of the strands when the cables pass from the slots `e` to the slots
`e'`: a new slot goes to the old slot of the strand in it. -/
def cableExchange (e e' : Fin n ≃ Fin n) : Equiv.Perm (Fin N) :=
  (cableSlot s hN e').symm.trans (cableSlot s hN e)

/-- Exchanges of slots compose. -/
theorem cableExchange_mul (e e' e'' : Fin n ≃ Fin n) :
    cableExchange s hN e e' * cableExchange s hN e' e'' = cableExchange s hN e e'' := by
  ext x
  simp [cableExchange, Equiv.Perm.mul_apply]

/-- The inverse of an exchange is the exchange back. -/
theorem cableExchange_inv (e e' : Fin n ≃ Fin n) :
    (cableExchange s hN e e')⁻¹ = cableExchange s hN e' e :=
  rfl

/-- If no two cables change their order twice, the numbers of inversions of two successive
exchanges add. -/
theorem invCount_cableExchange_mul {e e' e'' : Fin n ≃ Fin n}
    (h : ∀ a b, e' a < e' b → e b < e a → ¬ e'' b < e'' a) :
    invCount (cableExchange s hN e e'') =
      invCount (cableExchange s hN e e') + invCount (cableExchange s hN e' e'') := by
  have hadd := invCount_mul_add (cableExchange s hN e e') (cableExchange s hN e' e'')
  rw [cableExchange_mul, cableExchange_inv] at hadd
  have hempty : inversions (cableExchange s hN e e') ∩
      inversions (cableExchange s hN e'' e') = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    rintro ⟨x, y⟩ hxy
    rw [Finset.mem_inter, mem_inversions, mem_inversions] at hxy
    obtain ⟨⟨h₁, h₂⟩, -, h₃⟩ := hxy
    obtain ⟨p, rfl⟩ := (cableSlot s hN e').surjective x
    obtain ⟨q, rfl⟩ := (cableSlot s hN e').surjective y
    simp only [cableExchange, Equiv.trans_apply, Equiv.symm_apply_apply,
      cableSlot_lt_iff] at h₁ h₂ h₃
    rcases h₁ with h₁ | ⟨hab, hj⟩
    · have hne : p.1 ≠ q.1 := fun heq => h₁.ne (congrArg e' heq)
      refine h p.1 q.1 h₁ (h₂.resolve_right ?_) (h₃.resolve_right ?_)
      all_goals exact fun h' => hne h'.1.symm
    · rcases h₂ with h₂ | ⟨-, hj'⟩
      · exact h₂.ne (congrArg e hab.symm)
      · omega
  rw [hempty, Finset.card_empty, mul_zero, add_zero] at hadd
  exact hadd

/-- If no two cables change their order twice, the positive braids of two successive exchanges of
slots multiply. -/
theorem positivePermBraid_cableExchange_mul {e e' e'' : Fin n ≃ Fin n}
    (h : ∀ a b, e' a < e' b → e b < e a → ¬ e'' b < e'' a) :
    Hecke.positivePermBraid (cableExchange s hN e e') *
        Hecke.positivePermBraid (cableExchange s hN e' e'') =
      Hecke.positivePermBraid (cableExchange s hN e e'') := by
  have hlen := invCount_cableExchange_mul s hN h
  rw [← cableExchange_mul s hN e e' e''] at hlen ⊢
  cases N with
  | zero => exact one_mul _
  | succ M => exact (permBraid_mul (braidRel_σ M) hlen).symm

/-- A positive letter is the positive braid of the exchange of slots that it makes. -/
theorem cableStep_eq_true (e : Fin n ≃ Fin n) (i : Fin (n - 1)) :
    cableStep s hN e (i, true) =
      Hecke.positivePermBraid (cableExchange s hN e (e.trans (slotSwap i))) :=
  rfl

/-- A negative letter is the inverse of the positive braid of the exchange back. -/
theorem cableStep_eq_false (e : Fin n ≃ Fin n) (i : Fin (n - 1)) :
    cableStep s hN e (i, false) =
      (Hecke.positivePermBraid (cableExchange s hN (e.trans (slotSwap i)) e))⁻¹ :=
  rfl

/-- Exchanging two slots twice leaves the cables where they were. -/
theorem trans_slotSwap_slotSwap (e : Fin n ≃ Fin n) (i : Fin (n - 1)) :
    (e.trans (slotSwap i)).trans (slotSwap i) = e := by
  ext a
  simp [slotSwap]

/-- Where the exchange of two neighbouring slots sends a slot. -/
theorem val_slotSwap (i : Fin (n - 1)) (x : Fin n) :
    (slotSwap i x).val =
      if x.val = i.val then i.val + 1 else if x.val = i.val + 1 then i.val else x.val := by
  simp only [slotSwap, Equiv.swap_apply_def, Fin.ext_iff]
  split_ifs <;> rfl

/-- A letter in front of an exchange of slots that reverses the two cables of the letter is
absorbed by the exchange. -/
theorem positivePermBraid_slotSwap_mul {e e'' : Fin n ≃ Fin n} {i : Fin (n - 1)}
    (h : e'' (e.symm ⟨i.val + 1, by omega⟩) < e'' (e.symm ⟨i.val, by omega⟩)) :
    Hecke.positivePermBraid (cableExchange s hN e (e.trans (slotSwap i))) *
        Hecke.positivePermBraid (cableExchange s hN (e.trans (slotSwap i)) e'') =
      Hecke.positivePermBraid (cableExchange s hN e e'') := by
  refine positivePermBraid_cableExchange_mul s hN fun a b h₁ h₂ => ?_
  have hab : (e b).val = i.val ∧ (e a).val = i.val + 1 := by
    simp only [Equiv.trans_apply, val_slotSwap, Fin.lt_def] at h₁ h₂
    split_ifs at h₁ <;> omega
  rw [show e.symm ⟨i.val, by omega⟩ = b from (Equiv.symm_apply_eq e).2 (Fin.ext hab.1.symm),
    show e.symm ⟨i.val + 1, by omega⟩ = a from (Equiv.symm_apply_eq e).2 (Fin.ext hab.2.symm)] at h
  exact not_lt.2 h.le

/-- The state after the letter `i` of a cabled word, from the slots and the braid read so far,
with the state after the inverse letter as its inverse. -/
def cableState (i : Fin (n - 1)) : Equiv.Perm ((Fin n ≃ Fin n) × BraidGroup N) where
  toFun p := (p.1.trans (slotSwap i), p.2 * cableStep s hN p.1 (i, true))
  invFun p := (p.1.trans (slotSwap i), p.2 * cableStep s hN p.1 (i, false))
  left_inv p := by
    dsimp only
    rw [trans_slotSwap_slotSwap, cableStep_eq_true, cableStep_eq_false, trans_slotSwap_slotSwap,
      mul_assoc, mul_inv_cancel, mul_one]
  right_inv p := by
    dsimp only
    rw [trans_slotSwap_slotSwap, cableStep_eq_true, cableStep_eq_false, trans_slotSwap_slotSwap,
      mul_assoc, inv_mul_cancel, mul_one]

/-- The value of `cableState`. -/
theorem cableState_apply (i : Fin (n - 1)) (p : (Fin n ≃ Fin n) × BraidGroup N) :
    cableState s hN i p = (p.1.trans (slotSwap i), p.2 * cableStep s hN p.1 (i, true)) :=
  rfl

/-- Far letters of a cabled word commute. -/
theorem cableState_comm {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val) :
    cableState s hN i * cableState s hN j = cableState s hN j * cableState s hN i := by
  have hne : ∀ e : Fin n ≃ Fin n,
      (e.trans (slotSwap j)).trans (slotSwap i) = (e.trans (slotSwap i)).trans (slotSwap j) := by
    intro e
    ext a
    simp only [Equiv.trans_apply, val_slotSwap]
    split_ifs <;> omega
  refine Equiv.ext fun ⟨e, g⟩ => Prod.ext (hne e) ?_
  simp only [Equiv.Perm.mul_apply, cableState_apply, cableStep_eq_true, mul_assoc]
  rw [positivePermBraid_slotSwap_mul s hN, positivePermBraid_slotSwap_mul s hN, hne]
  all_goals
    simp only [Fin.lt_def, Equiv.trans_apply, Equiv.apply_symm_apply,
      val_slotSwap]
    split_ifs <;> omega

set_option maxHeartbeats 2000000 in
/-- Neighbouring letters of a cabled word satisfy the braid relation. -/
theorem cableState_braid {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    cableState s hN i * cableState s hN j * cableState s hN i =
      cableState s hN j * cableState s hN i * cableState s hN j := by
  have heq : ∀ e : Fin n ≃ Fin n,
      ((e.trans (slotSwap i)).trans (slotSwap j)).trans (slotSwap i) =
        ((e.trans (slotSwap j)).trans (slotSwap i)).trans (slotSwap j) := by
    intro e
    ext a
    simp only [Equiv.trans_apply, val_slotSwap]
    split_ifs <;> omega
  refine Equiv.ext fun ⟨e, g⟩ => Prod.ext (heq e) ?_
  simp only [Equiv.Perm.mul_apply, cableState_apply, cableStep_eq_true, mul_assoc]
  rw [positivePermBraid_slotSwap_mul s hN, positivePermBraid_slotSwap_mul s hN,
    positivePermBraid_slotSwap_mul s hN, positivePermBraid_slotSwap_mul s hN, heq]
  all_goals
    simp only [Fin.lt_def, Equiv.trans_apply, Equiv.apply_symm_apply,
      val_slotSwap]
    split_ifs <;> omega

/-- The state of a word read from left to right: the slots after it and the cabled braid. -/
theorem prod_cableState_apply (w : List (Fin (n - 1) × Bool)) (e : Fin n ≃ Fin n)
    (g : BraidGroup N) :
    ((w.map fun (x : Fin (n - 1) × Bool) => if x.2 then MulOpposite.op (cableState s hN x.1)
        else (MulOpposite.op (cableState s hN x.1))⁻¹).prod).unop (e, g) =
      (slotsAfter w e, g * cableBraid s hN w e) := by
  induction w generalizing e g with
  | nil => simp [slotsAfter, cableBraid]
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    have hstep : (if b then MulOpposite.op (cableState s hN i)
        else (MulOpposite.op (cableState s hN i))⁻¹).unop (e, g) =
          (e.trans (slotSwap i), g * cableStep s hN e (i, b)) := by
      cases b <;> rfl
    rw [List.map_cons, List.prod_cons, MulOpposite.unop_mul, Equiv.Perm.mul_apply, hstep, ih,
      slotsAfter, cableBraid, mul_assoc]

/-- **Words of one braid have the same cabled braid and end in the same slots.** -/
theorem slotsAfter_cableBraid_eq_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w'))
    (e : Fin n ≃ Fin n) :
    slotsAfter w e = slotsAfter w' e ∧ cableBraid s hN w e = cableBraid s hN w' e := by
  let f : Fin (n - 1) → (Equiv.Perm ((Fin n ≃ Fin n) × BraidGroup N))ᵐᵒᵖ :=
    fun i => MulOpposite.op (cableState s hN i)
  have hc : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → f i * f j = f j * f i := fun i j hij =>
    MulOpposite.unop_injective (by simpa [f] using (cableState_comm s hN hij).symm)
  have hb : ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j :=
    fun i j hij => MulOpposite.unop_injective
      (by simpa [f, mul_assoc] using cableState_braid s hN hij)
  have hval : ∀ v : List (Fin (n - 1) × Bool),
      BraidGroup.lift f hc hb (BraidGroup.mk n (FreeGroup.mk v)) =
        (v.map fun x => if x.2 then f x.1 else (f x.1)⁻¹).prod := fun v => by
    rw [BraidGroup.lift_mk, FreeGroup.lift_mk]
    exact congrArg List.prod (List.map_congr_left fun x _ => by cases x.2 <;> rfl)
  have hp := (hval w).symm.trans ((congrArg _ h).trans (hval w'))
  have := congrArg (fun x => x.unop (e, 1)) hp
  simp only [f, prod_cableState_apply, one_mul, Prod.mk.injEq] at this
  exact this

/-- Words of one braid have the same cabled braid. -/
theorem cableBraid_eq_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (h : BraidGroup.mk n (FreeGroup.mk w) = BraidGroup.mk n (FreeGroup.mk w'))
    (e : Fin n ≃ Fin n) : cableBraid s hN w e = cableBraid s hN w' e :=
  (slotsAfter_cableBraid_eq_of_mk_eq s hN h e).2

/-- The permutation of the positive braid of a permutation is the permutation. -/
theorem toPerm_positivePermBraid_eq (π : Equiv.Perm (Fin N)) :
    BraidGroup.toPerm N (Hecke.positivePermBraid π) = π := by
  cases N with
  | zero => exact Subsingleton.elim _ _
  | succ m =>
    obtain ⟨w, rfl, hr⟩ := exists_isReduced π
    have h : Hecke.positivePermBraid (wordPerm w) =
        (w.map fun i : Fin m => BraidGroup.σ (n := m + 1) i).prod :=
      permBraid_wordPerm (braidRel_σ m) hr
    rw [h, map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => by
      simp [BraidGroup.toPerm, adjSwap]
      rfl)

/-- The permutation of a cabled braid is the exchange of slots from the start to the end. -/
theorem toPerm_cableBraid (w : List (Fin (n - 1) × Bool)) (e : Fin n ≃ Fin n) :
    BraidGroup.toPerm N (cableBraid s hN w e) = cableExchange s hN e (slotsAfter w e) := by
  induction w generalizing e with
  | nil =>
    rw [cableBraid, map_one, slotsAfter, cableExchange, Equiv.symm_trans_self]
    rfl
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    have hstep : BraidGroup.toPerm N (cableStep s hN e (i, b)) =
        cableExchange s hN e (e.trans (slotSwap i)) := by
      cases b
      · rw [cableStep_eq_false, map_inv, toPerm_positivePermBraid_eq, cableExchange_inv]
      · rw [cableStep_eq_true, toPerm_positivePermBraid_eq]
    rw [cableBraid, map_mul, hstep, ih, cableExchange_mul, slotsAfter]

end Braid
