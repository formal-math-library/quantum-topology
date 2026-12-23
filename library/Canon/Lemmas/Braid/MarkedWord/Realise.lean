/-
Every list of contacts with a permutation is that of a marked braid word.
-/
import Canon.Lemmas.Braid.MarkedWord.Data
import Canon.Lemmas.Braid.Perm

/-!
# Marked words with given contacts

The contacts and the permutation of a product of marked words are computed from those of the
factors, and every list of contacts between different slots, with any permutation, is the list
of contacts of a marked word.
-/

namespace Braid

namespace MarkedWord

variable {n k : ℕ}

/-- The permutation of a product of marked words. -/
theorem perm_append (u v : MarkedWord n k) : (u ++ v).perm = v.perm * u.perm := by
  unfold perm top resolve
  rw [List.map_append, strandPerm_append]

/-- The permutation of a marked word with one more letter in front. -/
theorem perm_cons (a : Fin (n - 1) × (Bool ⊕ Fin k)) (u : MarkedWord n k) :
    perm (a :: u) = u.perm * BraidGroup.adjSwap n a.1 :=
  rfl

/-- The permutation of the empty marked word. -/
theorem perm_nil : perm ([] : MarkedWord n k) = 1 :=
  rfl

/-- Renaming the slots of the contacts of a list twice. -/
theorem map_relabelC_map_relabelC {m l : ℕ} (g : Fin m → Fin l) (h : Fin n → Fin m)
    (cs : List (Fin k × Fin n × Fin n)) :
    (cs.map (relabelC h)).map (relabelC g) = cs.map (relabelC (g ∘ h)) := by
  rw [List.map_map]
  rfl

/-- Renaming the slots by the identity changes nothing. -/
theorem map_relabelC_one (cs : List (Fin k × Fin n × Fin n)) :
    cs.map (relabelC (1 : Equiv.Perm (Fin n)).symm) = cs := by
  have h : relabelC (k := k) (1 : Equiv.Perm (Fin n)).symm = id := by
    funext c
    rfl
  rw [h, List.map_id]

/-- The inverse of the permutation of a marked word with one more letter in front. -/
theorem perm_cons_symm (a : Fin (n - 1) × (Bool ⊕ Fin k)) (u : MarkedWord n k) :
    ((perm (a :: u)).symm : Fin n → Fin n) = BraidGroup.adjSwap n a.1 ∘ u.perm.symm := by
  funext x
  rw [perm_cons]
  change (BraidGroup.adjSwap n a.1).symm (u.perm.symm x) = _
  unfold BraidGroup.adjSwap
  rw [Equiv.symm_swap]
  rfl

/-- The contacts of a product of marked words: those of the first factor,
followed by those of the second with their slots carried back through the first. -/
theorem contacts_append (u v : MarkedWord n k) :
    contacts (u ++ v) = contacts u ++ (contacts v).map (relabelC u.perm.symm) := by
  induction u with
  | nil =>
    rw [List.nil_append, perm_nil, map_relabelC_one]
    rfl
  | cons a u ih =>
    obtain ⟨i, x⟩ := a
    rcases x with b | j
    · change (contacts (u ++ v)).map (relabelC (BraidGroup.adjSwap n i)) =
        (contacts u).map (relabelC (BraidGroup.adjSwap n i)) ++ _
      rw [ih, List.map_append, map_relabelC_map_relabelC, perm_cons_symm]
    · change (j, left i, right i) :: (contacts (u ++ v)).map (relabelC (BraidGroup.adjSwap n i)) =
        ((j, left i, right i) :: (contacts u).map (relabelC (BraidGroup.adjSwap n i))) ++ _
      rw [ih, List.map_append, map_relabelC_map_relabelC, perm_cons_symm, List.cons_append]

/-- Every permutation of the slots is the permutation of a marked word without contacts. -/
theorem exists_contacts_nil_perm_eq (g : Equiv.Perm (Fin n)) :
    ∃ w : MarkedWord n k, contacts w = [] ∧ w.perm = g := by
  have hg : g ∈ Submonoid.closure (Set.range (BraidGroup.adjSwap n)) := by
    rw [BraidGroup.mclosure_range_adjSwap]
    exact Submonoid.mem_top g
  induction hg using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨[(i, Sum.inl true)], rfl, ?_⟩
    rw [perm_cons, perm_nil, one_mul]
  | one => exact ⟨[], rfl, rfl⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨wx, hx1, hx2⟩ := ihx
    obtain ⟨wy, hy1, hy2⟩ := ihy
    refine ⟨wy ++ wx, ?_, ?_⟩
    · rw [contacts_append, hx1, hy1]
      rfl
    · rw [perm_append, hx2, hy2]

/-- A permutation that sends two different points to two given different points. -/
theorem exists_perm_apply_eq {a b x y : Fin n} (hab : a ≠ b) (hxy : x ≠ y) :
    ∃ g : Equiv.Perm (Fin n), g a = x ∧ g b = y := by
  have hb : Equiv.swap a x b ≠ x := by
    intro h
    exact hab ((Equiv.swap a x).injective (h.trans (Equiv.swap_apply_left a x).symm)).symm
  refine ⟨Equiv.swap (Equiv.swap a x b) y * Equiv.swap a x, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hb) hxy]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- A single contact between different slots is the list of contacts of a marked word with the
identity permutation. -/
theorem exists_contacts_singleton (j : Fin k) {a b : Fin n} (hab : a ≠ b) :
    ∃ w : MarkedWord n k, contacts w = [(j, a, b)] ∧ w.perm = 1 := by
  have hn : 2 ≤ n := by
    by_contra hlt
    have h1 : n ≤ 1 := by omega
    have ha := a.isLt
    have hb := b.isLt
    exact hab (Fin.ext (by omega))
  let i : Fin (n - 1) := ⟨0, by omega⟩
  obtain ⟨g, hga, hgb⟩ := exists_perm_apply_eq (x := left i) (y := right i) hab (by
    intro h
    have h1 := congrArg Fin.val h
    simp [left, right] at h1)
  obtain ⟨G, hG1, hG2⟩ := exists_contacts_nil_perm_eq (k := k) g
  obtain ⟨G', hG'1, hG'2⟩ :=
    exists_contacts_nil_perm_eq (k := k) (BraidGroup.adjSwap n i * g)⁻¹
  refine ⟨G ++ ((i, Sum.inr j) :: G'), ?_, ?_⟩
  · rw [contacts_append, hG1, List.nil_append]
    change ((j, left i, right i) :: (contacts G').map _).map _ = _
    rw [hG'1, hG2]
    change [(j, g.symm (left i), g.symm (right i))] = _
    rw [← hga, ← hgb, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · rw [perm_append, perm_cons, hG'2, hG2, mul_assoc, inv_mul_cancel]

/-- Every list of contacts between different slots, with any permutation of
the slots, is the list of contacts of a marked word. -/
theorem exists_ev_eq (cs : List (Fin k × Fin n × Fin n)) (hne : ∀ c ∈ cs, c.2.1 ≠ c.2.2)
    (p : Equiv.Perm (Fin n)) : ∃ w : MarkedWord n k, ev w = ⟨cs, p⟩ := by
  induction cs with
  | nil =>
    obtain ⟨w, hw1, hw2⟩ := exists_contacts_nil_perm_eq (k := k) p
    exact ⟨w, by rw [ev, hw1, hw2]⟩
  | cons c cs ih =>
    obtain ⟨j, a, b⟩ := c
    obtain ⟨w₁, h1, h2⟩ := exists_contacts_singleton j (hne (j, a, b) List.mem_cons_self)
    obtain ⟨w₂, hw₂⟩ := ih fun c hc => hne c (List.mem_cons_of_mem _ hc)
    have h3 : contacts w₂ = cs := congrArg Data.contacts hw₂
    have h4 : w₂.perm = p := congrArg Data.perm hw₂
    refine ⟨w₁ ++ w₂, ?_⟩
    rw [ev, contacts_append, perm_append, h1, h2, h3, h4, map_relabelC_one, mul_one]
    rfl

/-- The marks of the contacts of a marked word are the marks of its letters. -/
theorem count_map_fst_contacts (w : MarkedWord n k) (j : Fin k) :
    ((contacts w).map Prod.fst).count j = w.countP fun l => decide (l.2 = Sum.inr j) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨i, x⟩ := a
    have hmap : ((contacts w).map (relabelC (k := k) (BraidGroup.adjSwap n i))).map Prod.fst =
        (contacts w).map Prod.fst := by
      rw [List.map_map]
      rfl
    rcases x with b | j'
    · change (((contacts w).map (relabelC (BraidGroup.adjSwap n i))).map Prod.fst).count j = _
      rw [hmap, ih, List.countP_cons_of_neg (by simp)]
    · change (j' :: ((contacts w).map (relabelC (BraidGroup.adjSwap n i))).map Prod.fst).count j
        = _
      rw [hmap, List.count_cons, List.countP_cons, ih]
      simp

/-- A property holds at exactly one place of a list exactly when the list counts it once. -/
theorem existsUnique_get_iff_countP {α : Type*} (p : α → Prop) [DecidablePred p] (L : List α) :
    (∃! l : Fin L.length, p (L.get l)) ↔ (L.countP fun x => decide (p x)) = 1 := by
  induction L with
  | nil =>
    constructor
    · rintro ⟨l, -, -⟩
      exact l.elim0
    · intro h
      simp at h
  | cons b L ih =>
    by_cases hb : p b
    · rw [List.countP_cons_of_pos (by simpa using hb)]
      constructor
      · rintro ⟨l, hl, huniq⟩
        have h0 : l = ⟨0, Nat.succ_pos _⟩ := (huniq ⟨0, Nat.succ_pos _⟩ hb).symm
        have hnot : ∀ x ∈ L, ¬ p x := by
          intro x hmem hx
          obtain ⟨m, hm, hmb⟩ := List.mem_iff_getElem.1 hmem
          have h1 := huniq ⟨m + 1, Nat.succ_lt_succ hm⟩ (by
            change p L[m]
            rw [hmb]
            exact hx)
          rw [h0] at h1
          exact absurd (congrArg Fin.val h1) (by simp)
        rw [List.countP_eq_zero.2 (by simpa using hnot)]
      · intro h
        have hnot : ∀ x ∈ L, ¬ p x := by
          have h0 : (L.countP fun x => decide (p x)) = 0 := by omega
          simpa using List.countP_eq_zero.1 h0
        refine ⟨⟨0, Nat.succ_pos _⟩, hb, ?_⟩
        rintro ⟨m, hm⟩ hmb
        rcases m with _ | m
        · rfl
        · exact absurd hmb (hnot _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hm)))
    · rw [List.countP_cons_of_neg (by simpa using hb), ← ih]
      constructor
      · rintro ⟨⟨m, hm⟩, hl, huniq⟩
        rcases m with _ | m
        · exact absurd hl hb
        · refine ⟨⟨m, Nat.lt_of_succ_lt_succ hm⟩, hl, ?_⟩
          rintro ⟨m', hm'⟩ hm'a
          have h1 := huniq ⟨m' + 1, Nat.succ_lt_succ hm'⟩ hm'a
          exact Fin.ext (Nat.succ_injective (congrArg Fin.val h1))
      · rintro ⟨⟨m, hm⟩, hl, huniq⟩
        refine ⟨⟨m + 1, Nat.succ_lt_succ hm⟩, hl, ?_⟩
        rintro ⟨m', hm'⟩ hm'a
        rcases m' with _ | m'
        · exact absurd hm'a hb
        · have h1 := huniq ⟨m', Nat.lt_of_succ_lt_succ hm'⟩ hm'a
          exact Fin.ext (congrArg Nat.succ (congrArg Fin.val h1))

/-- Every mark is carried by exactly one letter exactly when every mark has
exactly one contact. -/
theorem isMarked_iff_count_contacts (w : MarkedWord n k) :
    w.IsMarked ↔ ∀ j : Fin k, ((contacts w).map Prod.fst).count j = 1 := by
  refine forall_congr' fun j => ?_
  rw [count_map_fst_contacts]
  exact existsUnique_get_iff_countP (fun l : Fin (n - 1) × (Bool ⊕ Fin k) => l.2 = Sum.inr j) w

end MarkedWord

end Braid
