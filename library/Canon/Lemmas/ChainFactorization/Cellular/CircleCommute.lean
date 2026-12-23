/-
Two circles can be glued in either order.
-/
import Canon.Lemmas.ChainFactorization.Cellular.CircleWords

/-!
# Gluing two circles in either order

When the corners of a circle `e` avoid the annulus of a circle `c`, gluing `c` and then `e` gives
the lists that gluing `e` and then `c` gives, with multiplicity: the fillings correspond by
re-cutting, and corresponding fillings give the same list.

* `ChainFactorization.CirclePair.glueCircle_comm`: the statement.
-/

universe u

namespace ChainFactorization

open CellItem

variable {L : Type u} {W CI OI OO : Type} [DecidableEq W] [DecidableEq CI]

namespace CirclePair

variable {c e : W × CI} {G : List (CellItem L W CI OI OO)} (h : CirclePair c e G)
include h

section Words

variable {cf ef : ℕ × Option L} {cr er : List (ℕ × Option L)}
  (hc : wordAt G c.1 = cf :: cr) (he : wordAt G e.1 = ef :: er)
include hc he

/-- The list after gluing `c` and then `e`. -/
theorem glueCircle_left_first :
    (glueCircle c G).flatMap (glueCircle e) =
      ((recutData c e G).filledFirst (hasRoom G)).map fun q =>
        (G.map (glueItem c.1 (slotAt G c.2) cf (pairBlocks G q.1))).map
          (glueItem e.1 (slotAt G e.2)
            (cornerRelabel (slotAt G c.2) cf (pairBlocks G q.1) ef)
            (q.2.map fun b => (b.1, b.2.map fun a =>
              cornerRelabel (slotAt G c.2) cf (pairBlocks G q.1) (slotPair G a)))) := by
  obtain ⟨hent, hfirst, hrest, hD⟩ := h.entries_eq hc he
  obtain ⟨hcr, -, hef⟩ := h.slotPair_words hc he
  have hfill : fillings (hasRoom G) (cornersOf G (slotAt G c.2)) cr =
      (fillings (hasRoom G) (recutData c e G).corners (recutData c e G).entries).map
        (pairBlocks G) := by
    conv_lhs => rw [← hcr, fillings_map]
    rw [hent]
    rfl
  rw [glueCircle, hc]
  dsimp only
  rw [hfill, List.map_map, List.flatMap_map, Recut.filledFirst, List.map_flatMap]
  rw [List.flatMap_def, List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun P hP => ?_)
  obtain ⟨hPk, hPf, -⟩ := mem_fillings.1 hP
  have hP' : pairBlocks G P ∈ fillings (hasRoom G) (cornersOf G (slotAt G c.2)) cr :=
    hfill ▸ List.mem_map_of_mem hP
  obtain ⟨-, hword, hslot⟩ := h.left.hasCircle_glued hc h.left_off hP' h.right h.ne_annulus.symm
  have hcor := h.left.cornersOf_glued hc h.left_off hP' h.right h.ne_annulus.symm
    h.ne_closed.symm h.right_off_left
  set g := fun a => cornerRelabel (slotAt G c.2) cf (pairBlocks G P) (slotPair G a) with hg
  have hw : wordAt (G.map (glueItem c.1 (slotAt G c.2) cf (pairBlocks G P))) e.1 =
      cornerRelabel (slotAt G c.2) cf (pairBlocks G P) ef ::
        ((recutData c e G).spreadWord P).map g := by
    rw [hword, show cornerRelabel (slotAt G c.2) cf (pairBlocks G P) ef = g (recutData c e G).first
      by simp only [hg, hfirst, hef], ← List.map_cons (f := g), Recut.cons_spreadWord, hfirst,
      hrest, ← List.map_cons (f := Prod.fst), ← he, List.flatMap_map, List.map_flatMap]
    simp only [List.flatMap_def]
    refine congrArg List.flatten (List.map_congr_left fun z hz => ?_)
    have hzz : slotPair G z.1 = z := by
      simp [slotPair, braneAfter_of_mem h.left.wellFormed.nodup_slots h.right.annulus_mem
        (z := z) (by simpa [CellItem.word] using hz)]
    rw [expandSlot, List.map_cons, blockAt_pairBlocks]
    refine congrArg₂ List.cons (by simp only [hg, hzz]) (List.map_congr_left fun t ht => ?_)
    exact (h.cornerRelabel_entry (fun x hx => Or.inl (by simpa [← hPk] using hx))
      (hPf ▸ mem_of_mem_blockOf ht)).symm
  have hroom : ∀ x ∈ cornersOf G (slotAt G e.2),
      hasRoom (G.map (glueItem c.1 (slotAt G c.2) cf (pairBlocks G P))) x = hasRoom G x := by
    intro x hx
    have hxs : x ∈ itemSlots G := by
      by_contra hn
      exact hn ((h.right.circle.sameCycle hx).eq_of_right
        (h.right.wellFormed.boundaryStep_of_notMem hn) ▸ h.right.slot_mem)
    obtain ⟨y, hy, hxy⟩ := mem_itemSlots.1 hxs
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hxy
    refine h.left.hasRoom_glued hc h.left_off hP' hy (fun hya => ?_) hz ?_
    · rcases h.left.cases_mem hy with rfl | rfl | hy'
      · exact h.right_off_left _ hx (List.mem_map_of_mem hz)
      · simp [CellItem.annulusIndex] at hya
      · simp [offCircle, hya] at hy'
    · rw [IsCircleInsertion.expandSlot_of_notMem]
      · simp
      · rw [map_fst_pairBlocks, hPk]
        exact fun hm => h.left.corners_disjoint h.right h.ne_closed hm hx
  rw [Function.comp_apply, glueCircle, hw]
  dsimp only
  rw [hslot, hcor, fillings_congr hroom, fillings_map, List.map_map, List.map_map]
  conv_rhs => rw [hD]
  rfl

/-- The list after gluing `e` and then `c`. -/
theorem glueCircle_right_first :
    (glueCircle e G).flatMap (glueCircle c) =
      ((recutData c e G).spreadFirst (hasRoom G) fun Q =>
        hasRoom (G.map (glueItem e.1 (slotAt G e.2) ef (pairBlocks G Q)))).map fun q =>
        (G.map (glueItem e.1 (slotAt G e.2) ef (pairBlocks G q.1))).map
          (glueItem c.1 (slotAt G c.2) cf (pairBlocks G q.2)) := by
  obtain ⟨hent, hfirst, hrest, hD⟩ := h.entries_eq hc he
  obtain ⟨hcr, her, -⟩ := h.slotPair_words hc he
  have hfill : fillings (hasRoom G) (cornersOf G (slotAt G e.2)) er =
      (fillings (hasRoom G) ((recutData c e G).mark :: (recutData c e G).marks)
        (recutData c e G).rest).map (pairBlocks G) := by
    conv_lhs => rw [← her, fillings_map]
    rw [hrest, hD]
    rfl
  rw [glueCircle, he]
  dsimp only
  rw [hfill, List.map_map, List.flatMap_map, Recut.spreadFirst, List.map_flatMap]
  rw [List.flatMap_def, List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun Q hQ => ?_)
  rw [hD, hrest] at hQ
  have hQ' := (h.spreading_data he hQ).2.2
  obtain ⟨-, hword, hslot⟩ := h.right.hasCircle_glued he h.right_off hQ' h.left h.ne_annulus
  have hw : wordAt (G.map (glueItem e.1 (slotAt G e.2) ef (pairBlocks G Q))) c.1 = cf :: cr := by
    rw [hword, ← hc]
    conv_rhs => rw [← List.flatMap_singleton' (wordAt G c.1)]
    simp only [List.flatMap_def]
    refine congrArg List.flatten (List.map_congr_left fun z hz => ?_)
    refine IsCircleInsertion.expandSlot_of_notMem ?_
    rw [map_fst_pairBlocks, (mem_fillings.1 hQ).1]
    exact fun hm => h.right_off_left _ hm (List.mem_map_of_mem hz)
  rw [Function.comp_apply, glueCircle, hw]
  dsimp only
  rw [hslot, h.cornersOf_recut he hQ]
  conv_lhs => rw [← hcr, fillings_map]
  rw [hent, List.map_map, List.map_map]
  rfl

end Words

/-- **Two circles can be glued in either order.** -/
theorem glueCircle_comm :
    ((glueCircle e G).flatMap (glueCircle c)).Perm ((glueCircle c G).flatMap (glueCircle e)) := by
  obtain ⟨cf, cr, hc⟩ := h.left.exists_word
  obtain ⟨ef, er, he⟩ := h.right.exists_word
  obtain ⟨hent, hfirst, hrest, hD⟩ := h.entries_eq hc he
  set R := recutData c e G with hR
  set room' := fun Q => hasRoom (G.map (glueItem e.1 (slotAt G e.2) ef (pairBlocks G Q))) with hr'
  rw [h.glueCircle_left_first hc he, h.glueCircle_right_first hc he]
  have hroomR : ∀ x ∈ R.corners, x ∈ R.first :: R.rest → hasRoom G x = true := fun x _ hx => by
    rw [hfirst, hrest, ← List.map_cons, ← he] at hx
    exact hasRoom_of_mem h.left.wellFormed.nodup_slots h.right.annulus_mem
      (by simpa [CellItem.word] using hx)
  have hroom : ∀ Q ∈ fillings (hasRoom G) (R.mark :: R.marks) R.rest, ∀ b ∈ Q,
      room' Q (R.head b.1) = hasRoom G b.1 ∧ ∀ u ∈ b.2, room' Q u = hasRoom G b.1 := by
    intro Q hQ b hb
    rw [hD, hrest] at hQ
    obtain ⟨hk, -, hQ'⟩ := h.spreading_data he hQ
    have hi := h.right.insertion he h.right_off hQ'
    have hbk : b.1 ∈ (pairBlocks G Q).map Prod.fst := by
      rw [map_fst_pairBlocks]
      exact List.mem_map_of_mem hb
    obtain ⟨y, hy, hby⟩ := mem_itemSlots.1 (hi.corner_mem_others hbk)
    obtain ⟨z, hz, hzb⟩ := List.mem_map.1 hby
    rw [← hzb] at hbk
    obtain ⟨hy, hyo⟩ := List.mem_filter.1 hy
    have hya : y.annulusIndex ≠ some e.1 := fun ha => by simp [offCircle, ha] at hyo
    have key : ∀ u ∈ R.head b.1 :: b.2, u ∈
        (expandSlot (slotAt G e.2) ef (pairBlocks G Q) z).map Prod.fst := by
      intro u hu
      rw [expandSlot, List.map_cons, hi.cornerRelabel_fst, hzb, blockAt_pairBlocks,
        blockOf_eq (hk ▸ Recut.nodup_marks h.isValid) hb, map_fst_map_slotPair]
      rw [Recut.head, hfirst] at hu
      rw [renameMark]
      exact hu
    refine ⟨?_, fun u hu => ?_⟩
    · rw [hr', ← hzb]
      exact h.right.hasRoom_glued he h.right_off hQ' hy hya hz (hzb.symm ▸ key _ List.mem_cons_self)
    · rw [hr', ← hzb]
      exact h.right.hasRoom_glued he h.right_off hQ' hy hya hz (key _ (List.mem_cons_of_mem _ hu))
  have hroomC : ∀ Q ∈ fillings (hasRoom G) (R.mark :: R.marks) R.rest, ∀ u ∈ R.corners,
      u ∉ R.first :: R.rest → room' Q u = hasRoom G u := by
    intro Q hQ u hu huw
    rw [hD, hrest] at hQ
    obtain ⟨hk, -, hQ'⟩ := h.spreading_data he hQ
    have hus : u ∈ itemSlots G := by
      by_contra hn
      exact hn ((h.left.circle.sameCycle hu).eq_of_right
        (h.left.wellFormed.boundaryStep_of_notMem hn) ▸ h.left.slot_mem)
    obtain ⟨y, hy, huy⟩ := mem_itemSlots.1 hus
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 huy
    refine h.right.hasRoom_glued he h.right_off hQ' hy (fun hya => ?_) hz ?_
    · rcases h.right.cases_mem hy with rfl | rfl | hy'
      · refine huw ?_
        rw [hfirst, hrest, ← List.map_cons, ← he]
        exact List.mem_map_of_mem hz
      · simp [CellItem.annulusIndex] at hya
      · simp [offCircle, hya] at hy'
    · rw [IsCircleInsertion.expandSlot_of_notMem]
      · simp
      · rw [map_fst_pairBlocks, hk]
        exact (h.isValid.corners_off _ hu).1
  refine List.Perm.trans (List.Perm.of_eq ?_)
    ((Recut.perm_back h.isValid hroom hroomC hroomR).map _)
  rw [List.map_map]
  refine List.map_congr_left fun q hq => ?_
  obtain ⟨Q, P⟩ := q
  obtain ⟨hQ, hP⟩ := Recut.mem_flatMap_map_mk.1 hq
  rw [hD, hrest] at hQ
  obtain ⟨hPk, hPf, -⟩ := mem_fillings.1 hP
  dsimp only at hPk hPf
  obtain ⟨hk, hf, -⟩ := h.spreading_data he hQ
  simp only [Function.comp_apply, List.map_map]
  refine List.map_congr_left fun x hx => ?_
  simp only [Function.comp_apply, glueItem]
  by_cases hxc : x.annulusIndex = some c.1
  · rcases h.left.cases_mem hx with rfl | rfl | hx'
    · have e1 : (wordAt G c.1).flatMap (expandSlot (slotAt G e.2) ef (pairBlocks G Q)) =
          wordAt G c.1 := by
        conv_rhs => rw [← List.flatMap_singleton' (wordAt G c.1)]
        simp only [List.flatMap_def]
        refine congrArg List.flatten (List.map_congr_left fun z hz => ?_)
        refine IsCircleInsertion.expandSlot_of_notMem ?_
        rw [map_fst_pairBlocks, hk, hD]
        exact fun hm => h.right_off_left _ hm (List.mem_map_of_mem hz)
      simp only [CellItem.annulusIndex, if_pos, Option.some.injEq, h.ne_annulus, if_false,
        CellItem.modifyWord, e1, List.flatMap_singleton]
      rw [IsCircleInsertion.expandSlot_of_notMem]
      simp only [List.map_map, Function.comp_def, Recut.back, ← hR]
      rw [hk, hD]
      exact h.left.corners_disjoint h.right h.ne_closed h.left.circle.self_mem
    · simp [CellItem.annulusIndex] at hxc
    · simp [offCircle, hxc] at hx'
  by_cases hxe : x.annulusIndex = some e.1
  · rcases h.right.cases_mem hx with rfl | rfl | hx'
    · simp only [CellItem.annulusIndex, if_pos, Option.some.injEq, h.ne_annulus.symm, if_false,
        CellItem.modifyWord, List.flatMap_singleton]
      rw [IsCircleInsertion.expandSlot_of_notMem]
      rw [map_fst_pairBlocks, hPk]
      intro hm
      rcases h.mem_keys he hQ hm with hm | hm
      · exact h.right.corners_disjoint h.left h.ne_closed.symm h.right.circle.self_mem hm
      · exact Recut.mark_notMem h.isValid hm
    · simp [CellItem.annulusIndex] at hxe
    · simp [offCircle, hxe] at hx'
  have hmod : ∀ f : List (ℕ × Option L) → List (ℕ × Option L),
      (x.modifyWord f).annulusIndex = x.annulusIndex := fun f => by cases x <;> rfl
  simp only [hmod, hxe, hxc, if_false]
  rw [CellItem.modifyWord_modifyWord, CellItem.modifyWord_modifyWord, CellItem.modifyWord_eq_const]
  conv_rhs => rw [CellItem.modifyWord_eq_const]
  refine congrArg (fun w => x.modifyWord fun _ => w) ?_
  simp only [Function.comp_apply, List.flatMap_assoc]
  simp only [List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun z hz => ?_)
  have := (h.expand_eq hc he hQ hPk hPf hx hxc hxe hz).symm
  simpa only [List.flatMap_def] using this

end CirclePair

end ChainFactorization
