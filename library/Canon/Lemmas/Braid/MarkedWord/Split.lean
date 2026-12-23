/-
Splitting the slots of a list of contacts until every slot has one contact.
-/
import Canon.Lemmas.Braid.MarkedWord.SplitStep
import Canon.Lemmas.Braid.MarkedWord.RemoveStep

/-!
# Splitting the slots

A valid list of contacts is related, by the six moves, to one in which every slot has exactly
one contact (or, without contacts, to the list on one slot), with the same Gauss word up to
rotation.

First the slots without contacts are removed one at a time
(`Braid.MarkedWord.Data.IsMoveClosed.exists_remove_step`), then the slots with several contacts
are split one at a time (`Braid.MarkedWord.Data.IsMoveClosed.exists_split_step`).

## Main results

* `Braid.MarkedWord.Data.IsMoveClosed.exists_forall_turnMarks_ne_nil`: the slots without
  contacts are removed, by induction on the number of slots.
* `Braid.MarkedWord.Data.IsMoveClosed.exists_forall_length_turnMarks_eq_one`: the slots with
  several contacts are split, by induction on the excess.
* `Braid.MarkedWord.Data.IsMoveClosed.exists_isSplit`: the two steps together.
-/

namespace Braid

namespace MarkedWord

namespace Data

variable {n k : ℕ}

/-- A valid list of contacts on one slot is empty, since a contact joins two different slots. -/
theorem Valid.contacts_eq_nil_of_one {d : Data 1 k} {k₀ : Fin 1} (hd : d.Valid k₀) :
    d.contacts = [] :=
  List.eq_nil_iff_forall_not_mem.2 fun c hc => hd.ne c hc (Subsingleton.elim _ _)

/-- A valid list of contacts is related, by every equivalence relation closed under the six
moves, to a valid one with the same Gauss word up to rotation in which every slot has a contact,
or which has one slot and no contact: the slots without contacts are removed one at a time. -/
theorem IsMoveClosed.exists_forall_turnMarks_ne_nil
    {R : (Σ n, Data n k) → (Σ n, Data n k) → Prop}
    (hR : IsMoveClosed R) (d : Data n k) (k₀ : Fin n) (hd : d.Valid k₀) :
    ∃ (m : ℕ) (e : Data m k) (x₀ : Fin m), e.Valid x₀ ∧
      ((∀ y, turnMarks e.contacts y ≠ []) ∨ (m = 1 ∧ e.contacts = [])) ∧
      e.gauss x₀ ~r d.gauss k₀ ∧ R ⟨n, d⟩ ⟨m, e⟩ := by
  induction n with
  | zero => exact k₀.elim0
  | succ n ih =>
    by_cases h : ∀ y, turnMarks d.contacts y ≠ []
    · exact ⟨n + 1, d, k₀, hd, Or.inl h, List.IsRotated.refl _, hR.equiv.refl _⟩
    · push Not at h
      obtain ⟨y, hy⟩ := h
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨1, d, k₀, hd, Or.inr ⟨rfl, hd.contacts_eq_nil_of_one⟩, List.IsRotated.refl _,
          hR.equiv.refl _⟩
      · obtain ⟨e, x₀, he, hg, hRe⟩ := hR.exists_remove_step d k₀ hd hn y hy
        obtain ⟨m, e', x₀', he', hs, hg', hRe'⟩ := ih e x₀ he
        exact ⟨m, e', x₀', he', hs, hg'.trans hg, hR.equiv.trans (hR.equiv.symm hRe) hRe'⟩

/-- A valid list of contacts in which every slot has a contact is related, by every equivalence
relation closed under the six moves, to a valid one with the same Gauss word up to rotation in
which every slot has exactly one contact: the slots with several contacts are split one at a
time, which lowers the excess. -/
theorem IsMoveClosed.exists_forall_length_turnMarks_eq_one
    {R : (Σ n, Data n k) → (Σ n, Data n k) → Prop}
    (hR : IsMoveClosed R) (d : Data n k) (k₀ : Fin n) (hd : d.Valid k₀)
    (hne : ∀ y, turnMarks d.contacts y ≠ []) :
    ∃ (m : ℕ) (e : Data m k) (x₀ : Fin m), e.Valid x₀ ∧
      (∀ x, (turnMarks e.contacts x).length = 1) ∧
      e.gauss x₀ ~r d.gauss k₀ ∧ R ⟨n, d⟩ ⟨m, e⟩ := by
  generalize hN : d.excess = N
  induction N using Nat.strong_induction_on generalizing n with
  | _ N ih =>
    by_cases hx : ∃ x, 2 ≤ (turnMarks d.contacts x).length
    · obtain ⟨x, hx⟩ := hx
      obtain ⟨e, x₀, he, hne', hlt, hg, hRe⟩ := hR.exists_split_step d k₀ hd hne x hx
      obtain ⟨m, e', x₀', he', hs, hg', hRe'⟩ := ih e.excess (hN ▸ hlt) e x₀ he hne' rfl
      exact ⟨m, e', x₀', he', hs, hg'.trans hg, hR.equiv.trans hRe hRe'⟩
    · push Not at hx
      refine ⟨n, d, k₀, hd, fun x => ?_, List.IsRotated.refl _, hR.equiv.refl _⟩
      have h1 := hx x
      have h2 : 0 < (turnMarks d.contacts x).length := List.length_pos_iff.2 (hne x)
      omega

/-- A valid list of contacts is related, by every equivalence relation closed under the six
moves, to a valid split one with the same Gauss word up to rotation. -/
theorem IsMoveClosed.exists_isSplit {R : (Σ n, Data n k) → (Σ n, Data n k) → Prop}
    (hR : IsMoveClosed R) (d : Data n k) (k₀ : Fin n) (hd : d.Valid k₀) :
    ∃ (m : ℕ) (e : Data m k) (x₀ : Fin m),
      e.Valid x₀ ∧ e.IsSplit ∧ e.gauss x₀ ~r d.gauss k₀ ∧ R ⟨n, d⟩ ⟨m, e⟩ := by
  obtain ⟨m, e, x₀, he, hs | ⟨rfl, hnil⟩, hg, hRe⟩ :=
    hR.exists_forall_turnMarks_ne_nil d k₀ hd
  · obtain ⟨m', e', x₀', he', hs', hg', hRe'⟩ :=
      hR.exists_forall_length_turnMarks_eq_one e x₀ he hs
    exact ⟨m', e', x₀', he', Or.inl hs', hg'.trans hg, hR.equiv.trans hRe hRe'⟩
  · exact ⟨1, e, x₀, he, Or.inr ⟨rfl, hnil⟩, hg, hRe⟩

end Data

end MarkedWord

end Braid
