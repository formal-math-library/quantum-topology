/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Algebra.CouponColours
import Canon.FieldTheoryResults.SurgeryHQFT.Presentation

/-!
# The strands of the labels of a presentation

Along the page of the coupons of a presentation exactly the slots at which arcs start are slots of
coupons, and the label of a strand stays until it meets a coupon.  So every label has a slot from
which all its slots are reached without meeting a coupon: an arc the slot at which it starts, a
component of the link its chosen slot.

## Main results

* `FieldTheoryResults.SurgeryHQFT.getElem?_wordRow_snd`: the labels of the row at the top of a word.
* `FieldTheoryResults.SurgeryHQFT.SurgeryPresentation.exists_chain`: the slot from which a label spreads.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.SurgeryHQFT HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

section Rows

variable {G : Type w'} [Group G] {ι : Type} {d : ι → G}

/-- A crossing swaps the labels of its two strands. -/
theorem getElem?_crossRow_snd : ∀ (i : ℕ) (e : Bool) (r : List (G × ι)) (p : ℕ),
    i + 1 < r.length →
      (crossRow d i e r)[p]?.map Prod.snd = r[Equiv.swap i (i + 1) p]?.map Prod.snd
  | 0, e, a :: b :: r, 0, _ => by cases e <;> simp [crossRow]
  | 0, e, a :: b :: r, 1, _ => by cases e <;> simp [crossRow]
  | 0, e, a :: b :: r, p + 2, _ => by
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    cases e <;> simp [crossRow]
  | i + 1, e, a :: r, 0, _ => by
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    simp [crossRow]
  | i + 1, e, a :: r, p + 1, h => by
    have hs : Equiv.swap (i + 1) (i + 1 + 1) (p + 1) = Equiv.swap i (i + 1) p + 1 := by
      simp only [Equiv.swap_apply_def]
      split_ifs <;> omega
    rw [hs]
    simpa [crossRow] using getElem?_crossRow_snd i e r p (by simpa using h)

/-- The labels of the row at the top of a word are those at the bottom, moved by the strands. -/
theorem getElem?_wordRow_snd {n : ℕ} : ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × ι)),
    r.length = n → ∀ y : Fin n,
      (wordRow d w r)[y.val]?.map Prod.snd = r[(Braid.strandPerm w y).val]?.map Prod.snd
  | [], _, _, _ => rfl
  | a :: w, r, hr, y => by
    have ha : a.1.val + 1 < n := by omega
    rw [wordRow, getElem?_crossRow_snd _ _ _ _ (by rw [length_wordRow, hr]; exact ha),
      Braid.strandPerm_cons, Equiv.Perm.mul_apply]
    refine Eq.trans ?_ (getElem?_wordRow_snd w r hr (Braid.BraidGroup.adjSwap n a.1 y))
    refine congrArg (fun p => (wordRow d w r)[p]?.map Prod.snd) ?_
    exact Fin.val_injective.swap_apply (⟨a.1.val, by omega⟩ : Fin n) ⟨a.1.val + 1, ha⟩ y

variable {m : ℕ} (inputs outputs : Fin m → List (G × ι)) (shift : Fin m → G)

/-- A position that passes the coupons is the same position below the word. -/
theorem getElem?_layer_of_isPassing
    (hlen : ∀ c, (inputs c).length = (outputs c).length) :
    ∀ (segs : List (Fin m ⊕ (G × ι))) (p : ℕ), IsPassing inputs segs p →
      (layerTop inputs shift segs)[p]? = (layerBottom outputs shift segs)[p]?
  | [], _, h => h.elim
  | .inl c :: r, p, h => by
    obtain ⟨hp, h⟩ := h
    rw [layerTop, layerBottom, List.getElem?_append_right (by simpa using hp),
      List.getElem?_append_right (by simpa [← hlen] using hp)]
    simpa [hlen] using getElem?_layer_of_isPassing hlen r _ h
  | .inr a :: r, p, h => by
    rcases p with _ | p
    · rfl
    · simpa [layerTop, layerBottom] using
        getElem?_layer_of_isPassing hlen r p (by simpa [IsPassing] using h)

end Rows

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace Filling

variable (P : Filling S φ) {l : ℕ} (shift : Fin P.graph.coupons → G)

theorem length_drawnInputs (c : Fin P.graph.coupons) :
    (P.drawnInputs (l := l) c).length = P.graph.size c := by
  simp [drawnInputs, Colouring.inputs]

theorem length_drawnOutputs (c : Fin P.graph.coupons) :
    (P.drawnOutputs (l := l) c).length = P.graph.size c := by
  simp [drawnOutputs, Colouring.outputs]

/-- The slots of a coupon do not pass, and their labels are the arcs that start there. -/
theorem firstSlot_add : ∀ (segs : List (Fin P.graph.coupons ⊕ (G × (P.graph.Arc ⊕ Fin l))))
    (a : P.graph.Arc), Sum.inl a.1 ∈ segs →
      ¬ IsPassing P.drawnInputs segs (P.firstSlot segs a.1 + a.2) ∧
        (layerTop P.drawnInputs shift segs)[P.firstSlot segs a.1 + a.2]?.map Prod.snd =
          some (Sum.inl a)
  | [], _, h => by simp at h
  | .inl c :: r, a, h => by
    by_cases hc : c = a.1
    · subst hc
      rw [firstSlot, if_pos rfl, Nat.zero_add, layerTop,
        List.getElem?_append_left (by simp [length_drawnInputs])]
      refine ⟨fun h' => ?_, ?_⟩
      · have := h'.1
        rw [length_drawnInputs] at this
        omega
      · simp [drawnInputs, Colouring.inputs, moveLabel]
    · have h' : Sum.inl a.1 ∈ r := by simpa [Ne.symm hc] using h
      obtain ⟨h₁, h₂⟩ := firstSlot_add r a h'
      rw [firstSlot, if_neg hc, layerTop]
      refine ⟨fun hp => h₁ ?_, ?_⟩
      · simpa [length_drawnInputs, Nat.add_assoc] using hp.2
      · rw [List.getElem?_append_right (by simp [length_drawnInputs]; omega), ← h₂]
        simp [length_drawnInputs, Nat.add_assoc]
  | .inr b :: r, a, h => by
    obtain ⟨h₁, h₂⟩ := firstSlot_add r a (by simpa using h)
    rw [firstSlot, layerTop, Nat.add_assoc, Nat.add_comm 1]
    exact ⟨fun hp => h₁ (by simpa [IsPassing] using hp), by simpa using h₂⟩

/-- Every slot that does not pass is a slot of a coupon. -/
theorem exists_firstSlot_add : ∀ (segs : List (Fin P.graph.coupons ⊕ (G × (P.graph.Arc ⊕ Fin l)))),
    (segs.filterMap Sum.getLeft?).Nodup → ∀ p, p < (layerTop P.drawnInputs shift segs).length →
      ¬ IsPassing P.drawnInputs segs p →
      ∃ a : P.graph.Arc, Sum.inl a.1 ∈ segs ∧ P.firstSlot segs a.1 + a.2 = p
  | [], _, p, hp, _ => by simp [layerTop] at hp
  | .inl c :: r, hnd, p, hp, hpass => by
    by_cases hlt : p < P.graph.size c
    · exact ⟨⟨c, p, hlt⟩, List.mem_cons_self, by simp [firstSlot]⟩
    · simp only [layerTop, List.length_append, List.length_map, length_drawnInputs] at hp
      obtain ⟨hc, hnd'⟩ : c ∉ r.filterMap Sum.getLeft? ∧ (r.filterMap Sum.getLeft?).Nodup := by
        simpa using hnd
      obtain ⟨a, ha, e⟩ := exists_firstSlot_add r hnd' (p - P.graph.size c) (by omega) fun h =>
        hpass ⟨by rw [length_drawnInputs]; omega, by rwa [length_drawnInputs]⟩
      have hne : c ≠ a.1 := fun e' => hc (List.mem_filterMap.2 ⟨_, ha, by simp [e']⟩)
      exact ⟨a, List.mem_cons_of_mem _ ha, by rw [firstSlot, if_neg hne]; omega⟩
  | .inr b :: r, hnd, p, hp, hpass => by
    rcases p with _ | p
    · exact absurd (Or.inl rfl) hpass
    · simp only [layerTop, List.length_append, List.length_singleton] at hp
      obtain ⟨a, ha, e⟩ := exists_firstSlot_add r (by simpa [List.filterMap_cons] using hnd) p
        (by omega) fun h => hpass (Or.inr (by simpa using h))
      exact ⟨a, List.mem_cons_of_mem _ ha, by rw [firstSlot]; omega⟩

end Filling

namespace SurgeryPresentation

variable {P : Filling S φ} (Q : SurgeryPresentation P)

/-- The arcs start at the slots of the coupons: those that do not pass. -/
theorem isPassing_iff (s : Fin Q.slots) :
    IsPassing P.drawnInputs Q.segments s ↔ ∀ a, Q.slot a ≠ s := by
  refine ⟨fun h a e => ?_, fun h => by_contra fun hp => ?_⟩
  · subst e
    obtain ⟨o, ho, e⟩ := List.mem_filterMap.1
      (Q.segments_perm.mem_iff.2 (List.mem_finRange a.1))
    rw [Sum.getLeft?_eq_some_iff] at e
    rw [Q.slot_eq] at h
    exact (P.firstSlot_add Q.shift Q.segments a (e ▸ ho)).1 h
  · obtain ⟨a, -, e⟩ := P.exists_firstSlot_add Q.shift Q.segments
      (Q.segments_perm.nodup_iff.2 (List.nodup_finRange _)) s (by rw [Q.length_eq]; exact s.isLt) hp
    exact h a (Fin.ext ((Q.slot_eq a).trans e))

/-- The label of a strand stays while it passes the coupons. -/
theorem label_of_isPassing {y : Fin Q.slots}
    (hy : IsPassing P.drawnInputs Q.segments (Braid.strandPerm Q.word y : Fin Q.slots)) :
    (layerTop P.drawnInputs Q.shift Q.segments)[y.val]?.map Prod.snd =
      (layerTop P.drawnInputs Q.shift Q.segments)[(Braid.strandPerm Q.word y).val]?.map
        Prod.snd := by
  have hlen : ∀ c, (P.drawnInputs (l := Q.components) c).length =
      (P.drawnOutputs (l := Q.components) c).length :=
    fun c => by rw [P.length_drawnInputs, P.length_drawnOutputs]
  have hl := Q.length_eq
  rw [← Q.row_eq, length_wordRow] at hl
  rw [getElem?_layer_of_isPassing _ _ _ hlen _ _ hy]
  conv_lhs => rw [← Q.row_eq]
  exact getElem?_wordRow_snd _ _ hl y

theorem label_slot (a : P.graph.Arc) :
    (layerTop P.drawnInputs Q.shift Q.segments)[(Q.slot a).val]?.map Prod.snd =
      some (Sum.inl a) := by
  obtain ⟨o, ho, e⟩ := List.mem_filterMap.1 (Q.segments_perm.mem_iff.2 (List.mem_finRange a.1))
  rw [Sum.getLeft?_eq_some_iff] at e
  rw [Q.slot_eq]
  exact (P.firstSlot_add Q.shift Q.segments a (e ▸ ho)).2

/-- **Every label spreads from one slot**: an arc from the slot at which it starts, a component of
the link from its chosen slot, along strands that pass the coupons. -/
theorem exists_chain (a : P.graph.Arc ⊕ Fin Q.components) :
    ∃ b : Fin Q.slots,
      ((layerTop P.drawnInputs Q.shift Q.segments)[b.val]?.map Prod.snd) = some a ∧
      (IsPassing P.drawnInputs Q.segments b → ∃ c, a = Sum.inr c) ∧
      ∀ s : Fin Q.slots,
        ((layerTop P.drawnInputs Q.shift Q.segments)[s.val]?.map Prod.snd) = some a →
          ∃ i, (Braid.strandPerm Q.word ^ i) b = s ∧ ∀ i', 0 < i' → i' ≤ i →
            IsPassing P.drawnInputs Q.segments
              ((Braid.strandPerm Q.word ^ i') b : Fin Q.slots) := by
  set π := Braid.strandPerm Q.word
  set T := layerTop P.drawnInputs Q.shift Q.segments
  have hsucc : ∀ (i : ℕ) (y : Fin Q.slots), (π ^ (i + 1)) y = π ((π ^ i) y) := fun i y => by
    rw [pow_succ', Equiv.Perm.mul_apply]
  have hpass : ∀ a j, 0 < j → j < Q.turns a →
      IsPassing P.drawnInputs Q.segments ((π ^ j) (Q.slot a) : Fin Q.slots) := fun a j h₀ h₁ =>
    (Q.isPassing_iff _).2 fun a' e => Q.turns_between a j h₀ h₁ a' e.symm
  have harc : ∀ a j, j < Q.turns a →
      T[((π ^ j) (Q.slot a)).val]?.map Prod.snd = some (Sum.inl a) := fun a j => by
    induction j with
    | zero => exact fun _ => Q.label_slot a
    | succ j ih =>
      intro hj
      have hp := hpass a (j + 1) j.succ_pos hj
      rw [hsucc] at hp ⊢
      rw [← Q.label_of_isPassing hp]
      exact ih (by omega)
  -- the orbit of an arc is made of arcs
  have horb : ∀ a t, ∃ a' j, j < Q.turns a' ∧ (π ^ t) (Q.slot a) = (π ^ j) (Q.slot a') :=
    fun a t => by
    induction t with
    | zero => exact ⟨a, 0, Q.turns_pos a, rfl⟩
    | succ t ih =>
      obtain ⟨a', j, hj, e⟩ := ih
      rcases Nat.lt_or_ge (j + 1) (Q.turns a') with h | h
      · exact ⟨a', j + 1, h, by rw [hsucc, hsucc, e]⟩
      · refine ⟨P.graph.perm a', 0, Q.turns_pos _, ?_⟩
        rw [hsucc, e, ← hsucc, show j + 1 = Q.turns a' by omega, Q.turns_end]
        rfl
  have hlink : ∀ c s, π.SameCycle (Q.componentSlot c) s →
      IsPassing P.drawnInputs Q.segments (s : Fin Q.slots) := fun c s hs =>
    (Q.isPassing_iff s).2 fun a e => by
      obtain ⟨t, ht⟩ := (e ▸ hs.symm : π.SameCycle (Q.slot a) (Q.componentSlot c)).exists_nat_pow_eq
      obtain ⟨a', j, hj, e'⟩ := horb a t
      obtain ⟨t', ht'⟩ := Q.componentSlot_label c
      have := harc a' j hj
      rw [← e', ht, ht'] at this
      simp at this
  have hcomp : ∀ c i, T[((π ^ i) (Q.componentSlot c)).val]?.map Prod.snd =
      some (Sum.inr c) := fun c i => by
    induction i with
    | zero =>
      obtain ⟨t, ht⟩ := Q.componentSlot_label c
      simp [T, ht]
    | succ i ih =>
      have hp := hlink c _ (Equiv.Perm.SameCycle.refl π (Q.componentSlot c)
        |> (Equiv.Perm.sameCycle_pow_right (n := i + 1)).2)
      rw [hsucc] at hp ⊢
      rw [← Q.label_of_isPassing hp]
      exact ih
  rcases a with a | c
  · refine ⟨Q.slot a, Q.label_slot a, fun h => absurd rfl ((Q.isPassing_iff _).1 h a),
      fun s hs => ?_⟩
    rcases Q.cover s with ⟨a', j, hj, rfl⟩ | ⟨c, hc⟩
    · obtain rfl : a = a' := by
        simpa using (Option.some_injective _ (hs.symm.trans (harc a' j hj)))
      exact ⟨j, rfl, fun i h₀ h₁ => hpass a i h₀ (h₁.trans_lt hj)⟩
    · obtain ⟨i, rfl⟩ := hc.exists_nat_pow_eq
      exact absurd (hs.symm.trans (hcomp c i)) (by simp)
  · refine ⟨Q.componentSlot c, hcomp c 0, fun _ => ⟨c, rfl⟩, fun s hs => ?_⟩
    rcases Q.cover s with ⟨a', j, hj, rfl⟩ | ⟨c', hc⟩
    · exact absurd (hs.symm.trans (harc a' j hj)) (by simp)
    · obtain ⟨i, rfl⟩ := hc.exists_nat_pow_eq
      obtain rfl : c = c' := by
        simpa using Option.some_injective _ (hs.symm.trans (hcomp c' i))
      exact ⟨i, rfl, fun i' _ _ =>
        hlink c _ (Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _))⟩

end SurgeryPresentation

end FieldTheoryResults.SurgeryHQFT

end
