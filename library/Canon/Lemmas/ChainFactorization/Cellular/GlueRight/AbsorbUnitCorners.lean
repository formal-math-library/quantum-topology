/-
The corners of the circles of a second cell after a unit is forgotten.
-/
import Canon.Lemmas.ChainFactorization.Cellular.GlueRight.AbsorbCorners
import Canon.Lemmas.ChainFactorization.Cellular.GlueRight.Units

/-!
# The corners after forgetting a unit

A unit at a disc with three slots puts the slot of the unit and that of the disc at it between the
other two slots of that disc; forgetting both leaves the other corners in their order.  A unit at a
unit is a circle of its own, which meets no incoming closed boundary.

* `ChainFactorization.CellList.circleCorners_absorbUnit`: a unit at a disc with three slots.
* `ChainFactorization.CellList.circleCorners_absorbUnitPair`: two units at one edge.
-/

universe u

namespace ChainFactorization.CellList

open CellItem

variable {L : Type u} {α β γ : OpenClosedBoundary L}

section Common

variable {pre post A A' : CellList β γ}

/-- Replacing items keeps the next slot on the other items. -/
theorem next_replace (hr : CellList.IsNodal (pre ++ A ++ post))
    (hr' : CellList.IsNodal (pre ++ A' ++ post)) {n : ℕ}
    (hn : n ∈ (pre ++ A ++ post : CellList β γ).slots) (hnA : n ∉ CellList.slots A) :
    CellList.next (pre ++ A' ++ post) n = CellList.next (pre ++ A ++ post) n := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hn
  obtain ⟨x, hx, hzx⟩ := List.mem_flatMap.1 hz
  have hx' : x ∈ pre ++ post := by
    simp only [List.mem_append] at hx ⊢
    rcases hx with (h | h) | h
    exacts [.inl h, absurd (List.mem_map_of_mem (List.mem_flatMap.2 ⟨x, h, hzx⟩)) hnA, .inr h]
  rw [hr'.next_apply (x := x) (by simp at hx' ⊢; tauto) (List.mem_map_of_mem hzx),
    hr.next_apply hx (List.mem_map_of_mem hzx)]

/-- Replacing items keeps the opposite slot on the other items. -/
theorem opposite_replace (hr : CellList.IsNodal (pre ++ A ++ post))
    (hr' : CellList.IsNodal (pre ++ A' ++ post)) {n : ℕ}
    (hn : n ∈ (pre ++ A ++ post : CellList β γ).slots) (hnA : n ∉ A.flatMap CellItem.ends) :
    CellList.opposite (pre ++ A' ++ post) n = CellList.opposite (pre ++ A ++ post) n := by
  obtain ⟨x, hx, hnx⟩ := hr.exists_end hn
  have hx' : x ∈ pre ++ post := by
    simp only [List.mem_append] at hx ⊢
    rcases hx with (h | h) | h
    exacts [.inl h, absurd (List.mem_flatMap.2 ⟨x, h, hnx⟩) hnA, .inr h]
  rw [hr'.opposite_apply (x := x) (by simp at hx' ⊢; tauto) hnx, hr.opposite_apply hx hnx]

end Common

variable {pre post : CellList β γ} {a b : ℕ} {la lb : Option L}

/-- Forgetting a unit at a disc with three slots keeps the incoming closed boundaries. -/
theorem closedInIndex_absorbUnit (q q₁ : ℕ × Option L) :
    (pre ++ .disc [q, q₁] :: post : CellList β γ).filterMap CellItem.closedInIndex =
      (pre ++ .disc [(b, lb)] :: .edge a b :: .disc [(a, la), q, q₁] :: post :
        CellList β γ).filterMap CellItem.closedInIndex := by
  simp [List.filterMap_cons, CellItem.closedInIndex]

/-- Forgetting two units at one edge keeps the incoming closed boundaries. -/
theorem closedInIndex_absorbUnitPair (m : L) :
    (pre ++ .freeDisc m :: post : CellList β γ).filterMap CellItem.closedInIndex =
      (pre ++ .disc [(b, lb)] :: .edge a b :: .disc [(a, la)] :: post :
        CellList β γ).filterMap CellItem.closedInIndex := by
  simp [List.filterMap_cons, CellItem.closedInIndex]

/-- **The corners after forgetting a unit at a disc with three slots**: the old ones without the
slot of the unit and the slot at it. -/
theorem circleCorners_absorbUnit {q q₁ : ℕ × Option L}
    (hr : CellList.IsNodal
      (pre ++ .disc [(b, lb)] :: .edge a b :: .disc [(a, la), q, q₁] :: post : CellList β γ))
    (hr' : CellList.IsNodal (pre ++ .disc [q, q₁] :: post : CellList β γ))
    {c : Fin β.numClosed} {s : ℕ}
    (hs : (c, s) ∈ (pre ++ .disc [(b, lb)] :: .edge a b :: .disc [(a, la), q, q₁] :: post :
      CellList β γ).filterMap CellItem.closedInIndex) :
    circleCorners (pairList ([] : CellList α β) (pre ++ .disc [q, q₁] :: post)) (2 * s + 1) =
      (circleCorners (pairList ([] : CellList α β)
        (pre ++ .disc [(b, lb)] :: .edge a b :: .disc [(a, la), q, q₁] :: post))
          (2 * s + 1)).filter fun n => decide (n ≠ 2 * a + 1 ∧ n ≠ 2 * b + 1) := by
  obtain ⟨q, lq⟩ := q
  obtain ⟨q₁, lq₁⟩ := q₁
  have hs' : (c, s) ∈ (pre ++ .disc [(q, lq), (q₁, lq₁)] :: post : CellList β γ).filterMap
      CellItem.closedInIndex := by rwa [closedInIndex_absorbUnit]
  set r : CellList β γ :=
    pre ++ .disc [(b, lb)] :: .edge a b :: .disc [(a, la), (q, lq), (q₁, lq₁)] :: post with hrdef
  set r' : CellList β γ := pre ++ .disc [(q, lq), (q₁, lq₁)] :: post with hr'def
  set A : CellList β γ := [.disc [(b, lb)], .edge a b, .disc [(a, la), (q, lq), (q₁, lq₁)]] with hA
  set A' : CellList β γ := [.disc [(q, lq), (q₁, lq₁)]] with hA'
  have e : r = pre ++ A ++ post := by simp [hrdef, hA]
  have e' : r' = pre ++ A' ++ post := by simp [hr'def, hA']
  have hr₀ : CellList.IsNodal (pre ++ A ++ post) := e ▸ hr
  have hr₀' : CellList.IsNodal (pre ++ A' ++ post) := e' ▸ hr'
  have hn : (b :: a :: q :: [q₁]).Nodup := by
    have := hr.nodup_slots
    simp only [hrdef, slots, List.flatMap_append, List.flatMap_cons, word, List.map_append,
      List.nodup_append, List.map_cons, List.map_nil] at this
    simp at this ⊢
    tauto
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  obtain ⟨⟨hba, hbq, hbq₁⟩, ⟨haq, haq₁⟩, hqq₁, -⟩ := hn
  have hdb : CellItem.disc [(b, lb)] ∈ r := by simp [hrdef]
  have hda : CellItem.disc [(a, la), (q, lq), (q₁, lq₁)] ∈ r := by simp [hrdef]
  have hnb : r.next b = b := by
    rw [hr.next_apply hdb (by simp [word])]
    simp [word]
  have hnq₁ : r.next q₁ = a := by
    rw [hr.next_apply hda (by simp [word])]
    exact formPerm_eq_of_infix (by simp [word, haq, haq₁, hqq₁]) ⟨[a, q], [q, q₁], by simp [word]⟩
  have hna : r.next a = q := by
    rw [hr.next_apply hda (by simp [word])]
    exact formPerm_eq_of_infix (by simp [word, haq, haq₁, hqq₁])
      ⟨[], [q₁, a, q, q₁], by simp [word]⟩
  obtain ⟨hoa, hob⟩ := hr.opposite_edge (a := a) (b := b) (by simp [hrdef])
  have hopp : ∀ n ∈ r.slots, n ≠ a → n ≠ b →
      r'.opposite n = r.opposite n ∧ r.opposite n ≠ a ∧ r.opposite n ≠ b := fun n hn hna hnb =>
    ⟨by rw [e', e]; exact opposite_replace hr₀ hr₀' (e ▸ hn) (by simp [hA, ends, hna, hnb]),
      fun h => hnb (r.opposite.injective (h.trans hob.symm)),
      fun h => hna (r.opposite.injective (h.trans hoa.symm))⟩
  have hf : ∀ n, r.faceStep n = r.opposite (r.next n) := fun n => by
    rw [faceStep, Equiv.Perm.mul_apply]
  obtain ⟨hsa, hsb⟩ := hr.closedIn_ne_edge (a := a) (b := b) hs (by simp [hrdef])
  refine (circleCorners_eq_filter_map hr hr' hs hs' _ id (fun x _ _ x' _ _ h => by simpa using h)
    (.inl ⟨by simpa using ⟨fun h => hsa (by omega), fun h => hsb (by omega)⟩, rfl⟩) ?_).trans
      (List.map_id _)
  intro x hx hk
  simp at hk
  have hxa : x ≠ a := fun h => hk.1 (by omega)
  have hxb : x ≠ b := fun h => hk.2 (by omega)
  by_cases hx₁ : x = q₁
  · subst hx₁
    have hq : q ∈ r.slots := by simp [hrdef, slots, word]
    obtain ⟨ho, hpa, hpb⟩ := hopp q hq (Ne.symm haq) (Ne.symm hbq)
    have hn' : r'.next x = q := by
      rw [hr'.next_apply (x := .disc [(q, lq), (x, lq₁)]) (by simp [hr'def]) (by simp [word])]
      simp [word]
    have h1 : r.faceStep x = b := by rw [hf, hnq₁, hoa]
    have h2 : r.faceStep b = a := by rw [hf, hnb, hob]
    have h3 : r.faceStep a = r.opposite q := by rw [hf, hna]
    refine ⟨x, 2, rfl, ?_, ?_, fun i hi => ?_⟩
    · simp only [id_eq, Function.iterate_succ_apply, Function.iterate_zero_apply, h1, h2, h3]
      rw [faceStep, Equiv.Perm.mul_apply, hn', ho]
    · simp [h1, h2, h3]
      omega
    · rcases i with _ | _ | i
      · simp [h1]
      · simp [h1, h2]
      · omega
  · have hxn : r'.next x = r.next x := by
      by_cases hxq : x = q
      · subst hxq
        rw [hr'.next_apply (x := .disc [(x, lq), (q₁, lq₁)]) (by simp [hr'def]) (by simp [word]),
          hr.next_apply hda (by simp [word])]
        rw [show ((CellItem.disc [(a, la), (x, lq), (q₁, lq₁)] : CellItem L (Fin γ.numClosed)
            (Fin β.numClosed) (Fin β.numOpen) (Fin γ.numOpen)).word.map Prod.fst) = [a, x, q₁] by
              simp [word], formPerm_eq_of_infix (w := [a, x, q₁]) (x := x) (y := q₁)
          (by simp [haq, haq₁, hqq₁]) ⟨[a], [a, x, q₁], by simp⟩]
        simp [word]
      · rw [e', e]
        exact next_replace hr₀ hr₀' (e ▸ hx) (by simp [hA, slots, word, hxa, hxb, hxq, hx₁])
    have hza : r.next x ≠ a := fun h => hx₁ (r.next.injective (h.trans hnq₁.symm))
    have hzb : r.next x ≠ b := fun h => hxb (r.next.injective (h.trans hnb.symm))
    obtain ⟨ho, hpa, hpb⟩ := hopp _ (hr.next_mem_slots hx) hza hzb
    refine ⟨x, 0, rfl, ?_, ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    · simp [faceStep, hxn, ho]
    · simp [hf]
      omega

/-- **The corners after forgetting two units at one edge**: they are unchanged, and the two slots
are not among them. -/
theorem circleCorners_absorbUnitPair {m : L}
    (hr : CellList.IsNodal
      (pre ++ .disc [(b, lb)] :: .edge a b :: .disc [(a, la)] :: post : CellList β γ))
    (hr' : CellList.IsNodal (pre ++ .freeDisc m :: post : CellList β γ))
    {c : Fin β.numClosed} {s : ℕ}
    (hs : (c, s) ∈ (pre ++ .disc [(b, lb)] :: .edge a b :: .disc [(a, la)] :: post :
      CellList β γ).filterMap CellItem.closedInIndex) :
    circleCorners (pairList ([] : CellList α β) (pre ++ .freeDisc m :: post)) (2 * s + 1) =
        circleCorners (pairList ([] : CellList α β)
          (pre ++ .disc [(b, lb)] :: .edge a b :: .disc [(a, la)] :: post)) (2 * s + 1) ∧
      ∀ x ∈ circleCorners (pairList ([] : CellList α β)
          (pre ++ .disc [(b, lb)] :: .edge a b :: .disc [(a, la)] :: post)) (2 * s + 1),
        x ≠ 2 * a + 1 ∧ x ≠ 2 * b + 1 := by
  have hs' : (c, s) ∈ (pre ++ .freeDisc m :: post : CellList β γ).filterMap
      CellItem.closedInIndex := by rwa [closedInIndex_absorbUnitPair]
  set r : CellList β γ := pre ++ .disc [(b, lb)] :: .edge a b :: .disc [(a, la)] :: post with hrdef
  set r' : CellList β γ := pre ++ .freeDisc m :: post with hr'def
  set A : CellList β γ := [.disc [(b, lb)], .edge a b, .disc [(a, la)]] with hA
  set A' : CellList β γ := [.freeDisc m] with hA'
  have e : r = pre ++ A ++ post := by simp [hrdef, hA]
  have e' : r' = pre ++ A' ++ post := by simp [hr'def, hA']
  have hr₀ : CellList.IsNodal (pre ++ A ++ post) := e ▸ hr
  have hr₀' : CellList.IsNodal (pre ++ A' ++ post) := e' ▸ hr'
  have hfix : ∀ n l, CellItem.disc [(n, l)] ∈ r → r.next n = n := fun n l h => by
    rw [hr.next_apply h (by simp [word])]
    simp [word]
  have hna : r.next a = a := hfix a la (by simp [hrdef])
  have hnb : r.next b = b := hfix b lb (by simp [hrdef])
  obtain ⟨hoa, hob⟩ := hr.opposite_edge (a := a) (b := b) (by simp [hrdef])
  have hf : ∀ n, r.faceStep n = r.opposite (r.next n) := fun n => by
    rw [faceStep, Equiv.Perm.mul_apply]
  obtain ⟨hsa, hsb⟩ := hr.closedIn_ne_edge (a := a) (b := b) hs (by simp [hrdef])
  -- the step keeps away from the two slots
  have hstep : ∀ x, x ≠ a → x ≠ b → r.faceStep x ≠ a ∧ r.faceStep x ≠ b := fun x hxa hxb => by
    rw [hf]
    exact ⟨fun h => hxb (r.next.injective
        ((r.opposite.injective (h.trans hob.symm)).trans hnb.symm)),
      fun h => hxa (r.next.injective ((r.opposite.injective (h.trans hoa.symm)).trans hna.symm))⟩
  have hall : ∀ x ∈ circleCorners (pairList ([] : CellList α β) r) (2 * s + 1),
      x ≠ 2 * a + 1 ∧ x ≠ 2 * b + 1 := by
    intro x hx
    obtain ⟨k, rfl⟩ : ∃ k, x =
        (⇑(CellItem.oppositeEnd (pairList ([] : CellList α β) r) *
          CellItem.nextSlot (pairList ([] : CellList α β) r)))^[k] (2 * s + 1) := by
      simp only [circleCorners, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨0, rfl⟩
      · obtain ⟨k, -, hk⟩ := List.mem_map.1 ((List.takeWhile_sublist _).mem hx)
        exact ⟨k + 1, hk.symm⟩
    have hk : ∀ k, (⇑r.faceStep)^[k] s ≠ a ∧ (⇑r.faceStep)^[k] s ≠ b := by
      intro k
      induction k with
      | zero => exact ⟨hsa, hsb⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact hstep _ ih.1 ih.2
    rw [iterate_step_pairList]
    obtain ⟨h₁, h₂⟩ := hk k
    omega
  refine ⟨?_, hall⟩
  rw [circleCorners_eq_filter_map hr hr' hs hs' (fun n => decide (n ≠ 2 * a + 1 ∧ n ≠ 2 * b + 1)) id
    (fun x _ _ x' _ _ h => by simpa using h)
    (.inl ⟨by simpa using ⟨fun h => hsa (by omega), fun h => hsb (by omega)⟩, rfl⟩) ?_,
    List.map_id, List.filter_eq_self.2 fun x hx => by simpa using hall x hx]
  intro x hx hk
  simp at hk
  have hxa : x ≠ a := fun h => hk.1 (by omega)
  have hxb : x ≠ b := fun h => hk.2 (by omega)
  obtain ⟨h₁, h₂⟩ := hstep x hxa hxb
  refine ⟨x, 0, rfl, ?_, by simp; omega, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  have hz : r.next x ≠ a ∧ r.next x ≠ b := ⟨fun h => hxa (r.next.injective (h.trans hna.symm)),
    fun h => hxb (r.next.injective (h.trans hnb.symm))⟩
  have hx' : x ∈ (pre ++ A ++ post : CellList β γ).slots := e ▸ hx
  simp only [e, e', faceStep, Equiv.Perm.mul_apply, id_eq, zero_add, Function.iterate_one,
    next_replace hr₀ hr₀' hx' (by simp [hA, slots, word, hxa, hxb]),
    opposite_replace hr₀ hr₀' (hr₀.next_mem_slots hx') (e ▸ by simp [hA, ends, hz.1, hz.2])]

end ChainFactorization.CellList
