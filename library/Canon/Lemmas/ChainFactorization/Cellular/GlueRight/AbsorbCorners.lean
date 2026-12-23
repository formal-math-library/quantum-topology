/-
The corners of the circles of a second cell after an absorption.
-/
import Canon.Lemmas.ChainFactorization.Cellular.GlueRight.CircleReturn
import Canon.Lemmas.ChainFactorization.Cellular.GlueCorners
import Canon.Lemmas.ChainFactorization.Cellular.PairSurface
import Canon.Lemmas.ChainFactorization.Cellular.RelationSurface

/-!
# The corners after an absorption

When slots of a second cell are absorbed, the boundary step becomes its first return to the
remaining ones, so the corners along the glued circles are the old ones without the absorbed slots.
For a disc with two slots `a`, `b` at an edge from `y` to `a`, the slot `b` takes the place of `y`.

* `ChainFactorization.CellList.circleCorners_eq_filter_map`: a first return.
* `ChainFactorization.CellList.circleCorners_absorbBivalent`: a disc with two slots at an edge.
-/

universe u

namespace ChainFactorization.CellList

variable {L : Type u} {α β γ : OpenClosedBoundary L} {r r' : CellList β γ}

/-- The next slot of a slot is read off its item. -/
theorem IsNodal.next_apply {l : CellList β γ} (hl : l.IsNodal) {x : CellItem L _ _ _ _}
    (hx : x ∈ l) {n : ℕ} (hn : n ∈ x.word.map Prod.fst) :
    l.next n = (x.word.map Prod.fst).formPerm n :=
  next_apply_of_mem_word hl.nodup_slots hx hn

/-- The opposite slot of an end is read off its item. -/
theorem IsNodal.opposite_apply {l : CellList β γ} (hl : l.IsNodal) {x : CellItem L _ _ _ _}
    (hx : x ∈ l) {n : ℕ} (hn : n ∈ x.ends) : l.opposite n = x.ends.formPerm n := by
  rw [opposite_eq, prod_formPerm_apply_of_mem hl.nodup_ends (List.mem_map_of_mem hx) hn]

/-- The boundary step of a pair on the slots of the second cell. -/
theorem boundaryStep_pairList_odd (r : CellList β γ) (a : ℕ) :
    CellItem.boundaryStep (pairList ([] : CellList α β) r) (2 * a + 1) = 2 * r.faceStep a + 1 := by
  simpa [CellItem.boundaryStep] using iterate_step_pairList ([] : CellList α β) r a 1

/-- **A first return of the boundary step** gives the corners of the new cell. -/
theorem circleCorners_eq_filter_map (hr : r.IsNodal) (hr' : r'.IsNodal) {c : Fin β.numClosed}
    {s : ℕ} (hs : (c, s) ∈ r.filterMap CellItem.closedInIndex)
    (hs' : (c, s) ∈ r'.filterMap CellItem.closedInIndex) (keep : ℕ → Bool) (ρ : ℕ → ℕ)
    (hρ : ∀ x ∈ r.slots, keep (2 * x + 1) = true → ∀ x' ∈ r.slots, keep (2 * x' + 1) = true →
      ρ (2 * x + 1) = ρ (2 * x' + 1) → x = x')
    (hstart : keep (2 * s + 1) = true ∧ ρ (2 * s + 1) = 2 * s + 1 ∨
      keep (2 * s + 1) = false ∧ keep (2 * r.faceStep s + 1) = true ∧
        ρ (2 * r.faceStep s + 1) = 2 * s + 1)
    (hstep : ∀ x ∈ r.slots, keep (2 * x + 1) = true → ∃ x' k, ρ (2 * x + 1) = 2 * x' + 1 ∧
      2 * r'.faceStep x' + 1 = ρ (2 * (⇑r.faceStep)^[k + 1] x + 1) ∧
      keep (2 * (⇑r.faceStep)^[k + 1] x + 1) = true ∧
        ∀ i < k, keep (2 * (⇑r.faceStep)^[i + 1] x + 1) = false) :
    circleCorners (pairList ([] : CellList α β) r') (2 * s + 1) =
      ((circleCorners (pairList ([] : CellList α β) r) (2 * s + 1)).filter keep).map ρ := by
  have hslot : ∀ {q : CellList β γ}, q.IsNodal → ∀ {e : ℕ}, e ∈ q.slots →
      2 * e + 1 ∈ CellItem.itemSlots (pairList ([] : CellList α β) q) := fun {q} _ {e} he => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he
    obtain ⟨y, hy, hzy⟩ := List.mem_flatMap.1 hz
    refine CellItem.mem_itemSlots.2 ⟨_, List.mem_append_left _ (List.mem_map_of_mem hy), ?_⟩
    cases y <;> simp [CellItem.word] at hzy <;>
      exact List.mem_map.2 ⟨(2 * z.1 + 1, z.2), List.mem_map.2 ⟨z, hzy, rfl⟩, rfl⟩
  have hcirc : ∀ {q : CellList β γ}, q.IsNodal → (c, s) ∈ q.filterMap CellItem.closedInIndex →
      IsCircleList (CellItem.boundaryStep (pairList ([] : CellList α β) q)) (2 * s + 1)
        (circleCorners (pairList ([] : CellList α β) q) (2 * s + 1)) := fun {q} hq hm =>
    isCircleList_circleCorners
      (by simpa [pairList] using
            isWellFormed_map (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)
              Sum.inl Sum.inr Sum.inr Sum.inl q hq.isWellFormed)
      (hslot hq (hq.closedIn_mem_slots hm))
  have h := hcirc hr hs
  have hodd : ∀ z ∈ circleCorners (pairList ([] : CellList α β) r) (2 * s + 1),
      ∃ x ∈ r.slots, z = 2 * x + 1 := h.forall_mem ⟨s, hr.closedIn_mem_slots hs, rfl⟩
    fun z ⟨x, hx, hz⟩ => ⟨r.faceStep x, by
      obtain ⟨e, he, hex⟩ := hr.exists_end (hr.next_mem_slots hx)
      rw [faceStep, Equiv.Perm.mul_apply, hr.opposite_apply he hex]
      exact hr.end_mem_slots he (List.formPerm_apply_mem_of_mem hex),
      hz ▸ boundaryStep_pairList_odd r x⟩
  refine (hcirc hr' hs').eq (h.filter_map keep ρ ?_ ?_ ?_)
  · obtain ⟨D, hD⟩ := h.head
    rw [hD, List.filter_cons]
    rcases hstart with ⟨hk, hρs⟩ | ⟨hk, hk', hρs⟩
    · simp [hk, hρs]
    · cases D with
      | nil =>
        have := h.apply_last (P := []) (x := 2 * s + 1) (by simpa using hD)
        rw [boundaryStep_pairList_odd] at this
        rw [show r.faceStep s = s by omega] at hk'
        rw [hk] at hk'
        exact absurd hk' (by simp)
      | cons z D =>
        have := h.apply_next (P := []) (Q := D) (x := 2 * s + 1) (y := z) (by simpa using hD)
        rw [boundaryStep_pairList_odd] at this
        simp [hk, ← this, hk', hρs]
  · intro z hz hkz z' hz' hkz' e
    obtain ⟨x, hx, rfl⟩ := hodd z hz
    obtain ⟨x', hx', rfl⟩ := hodd z' hz'
    rw [hρ x hx hkz x' hx' hkz' e]
  · intro z hz hkz
    obtain ⟨x, hx, rfl⟩ := hodd z hz
    obtain ⟨x', k, hρx, hstep', hk, hki⟩ := hstep x hx hkz
    have hit : ∀ n, (⇑(CellItem.boundaryStep (pairList ([] : CellList α β) r)))^[n] (2 * x + 1) =
        2 * (⇑r.faceStep)^[n] x + 1 := fun n => iterate_step_pairList _ r x n
    refine ⟨k, ?_, by rw [hit]; exact hk, fun i hi => by rw [hit]; exact hki i hi⟩
    rw [hit, hρx, boundaryStep_pairList_odd, hstep']

section Bivalent

variable {pre post : CellList β γ} {a b y : ℕ} {la lb : Option L}

/-- The corners after absorbing a disc with two slots: `b` takes the place of `y`. -/
theorem circleCorners_absorbBivalent (hyb : y ≠ b)
    (hr : CellList.IsNodal (pre ++ .disc [(a, la), (b, lb)] :: .edge y a :: post))
    (hr' : CellList.IsNodal
      ((pre ++ post).map (CellItem.modifyWord (List.map (Prod.map (Equiv.swap y b) id)))))
    {c : Fin β.numClosed} {s : ℕ}
    (hs : (c, s) ∈
      (pre ++ .disc [(a, la), (b, lb)] :: .edge y a :: post : CellList β γ).filterMap
        CellItem.closedInIndex) :
    circleCorners (pairList ([] : CellList α β) ((pre ++ post).map
        (CellItem.modifyWord (List.map (Prod.map (Equiv.swap y b) id))))) (2 * s + 1) =
      ((circleCorners (pairList ([] : CellList α β)
          (pre ++ .disc [(a, la), (b, lb)] :: .edge y a :: post)) (2 * s + 1)).filter
            fun n => decide (n ≠ 2 * a + 1 ∧ n ≠ 2 * b + 1)).map
        fun n => if n = 2 * y + 1 then 2 * b + 1 else n := by
  set r : CellList β γ := pre ++ .disc [(a, la), (b, lb)] :: .edge y a :: post with hrdef
  set σ := Equiv.swap y b
  set r' : CellList β γ :=
    (pre ++ post).map (CellItem.modifyWord (List.map (Prod.map σ id))) with hr'def
  have hD : ∀ x, x ∈ r ↔ x = .disc [(a, la), (b, lb)] ∨ x = .edge y a ∨ x ∈ pre ++ post :=
    fun x => by
    simp only [hrdef, List.mem_append, List.mem_cons]
    tauto
  have hword : ∀ x : CellItem L (Fin γ.numClosed) (Fin β.numClosed) (Fin β.numOpen)
      (Fin γ.numOpen), ((x.modifyWord (List.map (Prod.map σ id))).word.map Prod.fst) =
        (x.word.map Prod.fst).map σ ∧ (x.modifyWord (List.map (Prod.map σ id))).ends = x.ends :=
    fun x => by cases x <;> simp [CellItem.word, CellItem.ends, CellItem.modifyWord]
  have hedge : CellItem.edge y a ∈ r := (hD _).2 (.inr (.inl rfl))
  have hdisc : CellItem.disc [(a, la), (b, lb)] ∈ r := (hD _).2 (.inl rfl)
  have hn := hr.nodup_slots
  have hab : a ≠ b := by
    intro e
    simp [hrdef, slots, CellItem.word, List.nodup_append, e] at hn
  have hne := hr.nodup_ends
  have hya : y ≠ a := by
    intro e
    simp [hrdef, CellItem.ends, List.nodup_append, e] at hne
  have hnext_a : r.next a = b := by
    rw [hr.next_apply hdisc (by simp [CellItem.word])]
    simp [CellItem.word]
  have hnext_b : r.next b = a := by
    rw [hr.next_apply hdisc (by simp [CellItem.word])]
    simp [CellItem.word]
  obtain ⟨hopp_y, hopp_a⟩ := hr.opposite_edge hedge
  have hPQ : ∀ n ∈ r.slots, n ≠ a → n ≠ b → ∃ x ∈ pre ++ post, n ∈ x.word.map Prod.fst := by
    intro n hn' hna hnb
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hn'
    obtain ⟨x, hx, hzx⟩ := List.mem_flatMap.1 hz
    rcases (hD x).1 hx with rfl | rfl | hx
    · simp [CellItem.word] at hzx
      rcases hzx with rfl | rfl
      · exact absurd rfl hna
      · exact absurd rfl hnb
    · simp [CellItem.word] at hzx
    · exact ⟨x, hx, List.mem_map_of_mem hzx⟩
  have hnext' : ∀ n ∈ r.slots, n ≠ a → n ≠ b → r'.next (σ n) = σ (r.next n) ∧
      r.next n ≠ a ∧ r.next n ≠ b := by
    intro n hn' hna hnb
    obtain ⟨x, hx, hnx⟩ := hPQ n hn' hna hnb
    have hxr := (hD x).2 (.inr (.inr hx))
    refine ⟨?_, fun e => hnb (r.next.injective (e.trans hnext_b.symm)),
      fun e => hna (r.next.injective (e.trans hnext_a.symm))⟩
    rw [hr'.next_apply (List.mem_map_of_mem hx) (by
      rw [(hword x).1]; exact List.mem_map_of_mem hnx),
      (hword x).1, hr.next_apply hxr hnx]
    exact formPerm_map_apply σ.injective _ n
  have hopp' : ∀ n ∈ r.slots, n ≠ a → n ≠ y → r'.opposite n = r.opposite n ∧
      r.opposite n ≠ a ∧ r.opposite n ≠ y := by
    intro n hn' hna hny
    obtain ⟨x, hx, hnx⟩ := hr.exists_end hn'
    have hx' : x ∈ pre ++ post := by
      rcases (hD x).1 hx with rfl | rfl | h
      · simp [CellItem.ends] at hnx
      · simp [CellItem.ends, hna, hny] at hnx
      · exact h
    refine ⟨?_, fun e => hny (r.opposite.injective (e.trans hopp_y.symm)),
      fun e => hna (r.opposite.injective (e.trans hopp_a.symm))⟩
    rw [hr'.opposite_apply (List.mem_map_of_mem hx') (by rw [(hword x).2]; exact hnx),
      (hword x).2, hr.opposite_apply hx hnx]
  have hb : b ∈ r.slots := by simp [hrdef, slots, CellItem.word]
  have hs' : (c, s) ∈ r'.filterMap CellItem.closedInIndex := by
    obtain ⟨x, hx, hxs⟩ := List.mem_filterMap.1 hs
    rcases (hD x).1 hx with rfl | rfl | h
    · simp [CellItem.closedInIndex] at hxs
    · simp [CellItem.closedInIndex] at hxs
    · exact List.mem_filterMap.2 ⟨_, List.mem_map_of_mem h, by
        cases x <;> simp_all [CellItem.closedInIndex, CellItem.modifyWord]⟩
  have hsne : s ≠ y ∧ s ≠ a ∧ r.opposite s = s := by
    obtain ⟨x, hx, hxs⟩ := List.mem_filterMap.1 hs
    cases x <;> simp [CellItem.closedInIndex] at hxs
    obtain ⟨rfl, rfl⟩ := hxs
    refine ⟨fun e => ?_, fun e => ?_, hr.opposite_eq_self hx rfl⟩ <;>
      exact absurd (hr.eq_of_mem_ends hx hedge (List.mem_singleton_self _)
        (by simp [CellItem.ends, e]))
        (by simp)
  have hfb : r.faceStep b = y := by rw [faceStep, Equiv.Perm.mul_apply, hnext_b, hopp_a]
  refine circleCorners_eq_filter_map hr hr' hs hs' _ _ ?_ ?_ ?_
  · intro x _ hk x' _ hk' e
    simp at hk hk' e
    split_ifs at e <;> omega
  · by_cases hsb : s = b
    · refine .inr ⟨by simp [hsb], ?_, ?_⟩ <;> rw [hsb, hfb]
      · simpa using ⟨fun e => hya (by omega), fun e => hyb (by omega)⟩
      · simp
    · exact .inl ⟨by simpa using ⟨fun e => hsne.2.1 (by omega), fun e => hsb (by omega)⟩,
        if_neg fun e => hsne.1 (by omega)⟩
  · intro x hx hk
    simp at hk
    have hxa : x ≠ a := fun e => hk.1 (by omega)
    have hxb : x ≠ b := fun e => hk.2 (by omega)
    obtain ⟨hnx, hza, hzb⟩ := hnext' x hx hxa hxb
    have hzS := hr.next_mem_slots hx
    have hρ : (if 2 * x + 1 = 2 * y + 1 then 2 * b + 1 else 2 * x + 1) = 2 * σ x + 1 := by
      by_cases h : x = y
      · simp [h, σ]
      · simp [h, σ, Equiv.swap_apply_of_ne_of_ne h hxb]
    have hkeep : ∀ p, p ≠ a → p ≠ b →
        decide (2 * p + 1 ≠ 2 * a + 1 ∧ 2 * p + 1 ≠ 2 * b + 1) = true := fun p h₁ h₂ => by
      simp
      omega
    have hf' : r'.faceStep (σ x) = r'.opposite (σ (r.next x)) := by
      rw [faceStep, Equiv.Perm.mul_apply, hnx]
    -- the old step from `x` crosses the edge first exactly when the next slot of `x` is `y`
    by_cases hzy : r.next x = y
    · have h1 : r.faceStep x = a := by rw [faceStep, Equiv.Perm.mul_apply, hzy, hopp_y]
      have h2 : r.faceStep a = r.opposite b := by rw [faceStep, Equiv.Perm.mul_apply, hnext_a]
      obtain ⟨hob, hpa, hpy⟩ := hopp' b hb (Ne.symm hab) (Ne.symm hyb)
      have hf'' : r'.faceStep (σ x) = r.opposite b := by
        rw [hf', hzy, Equiv.swap_apply_left, hob]
      by_cases hpb : r.opposite b = b
      · refine ⟨σ x, 2, hρ, ?_, ?_, fun i hi => ?_⟩
        · simp [hf'', h1, h2, hpb, hfb]
        · simp [h1, h2, hpb, hfb]
          omega
        · rcases i with _ | _ | i
          · simp [h1]
          · simp [h1, h2, hpb]
          · omega
      · refine ⟨σ x, 1, hρ, ?_, ?_, fun i hi => ?_⟩
        · simp [hf'', h1, h2, show ¬ 2 * r.opposite b = 2 * y from by omega]
        · simp [h1, h2]
          omega
        · obtain rfl : i = 0 := by omega
          simp [h1]
    · obtain ⟨hoz, hpa, hpy⟩ := hopp' (r.next x) hzS hza hzy
      have h1 : r.faceStep x = r.opposite (r.next x) := by rw [faceStep, Equiv.Perm.mul_apply]
      have hf'' : r'.faceStep (σ x) = r.opposite (r.next x) := by
        rw [hf', Equiv.swap_apply_of_ne_of_ne hzy hzb, hoz]
      by_cases hpb : r.opposite (r.next x) = b
      · refine ⟨σ x, 1, hρ, ?_, ?_, fun i hi => ?_⟩
        · simp [hf'', h1, hpb, hfb]
        · simp [h1, hpb, hfb]
          omega
        · obtain rfl : i = 0 := by omega
          simp [h1, hpb]
      · refine ⟨σ x, 0, hρ, ?_, ?_, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
        · simp [hf'', h1, show ¬ 2 * r.opposite (r.next x) = 2 * y from by omega]
        · simp [h1]
          omega

end Bivalent

end ChainFactorization.CellList
