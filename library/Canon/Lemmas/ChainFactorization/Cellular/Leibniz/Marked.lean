/-
Nodes that split off only inserted slots, and the node at the mark.
-/
import Canon.Lemmas.ChainFactorization.Cellular.Leibniz.Classes
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Degenerations of the annulus, glued

A node with only inserted slots on its small side cuts a block in three; the middle part is the
new disc, so these are the degenerations of the annulus away from its marked point, glued.  The
node that takes the mark along takes the end of the last block and the beginning of the first;
these are the degenerations of the annulus around its marked point, glued.

* `ChainFactorization.fillSum_nodeTerm`, `ChainFactorization.fillSum_pairTerm_mark`.
-/

universe u v w

namespace ChainFactorization

open CellItem

section General

variable {L : Type u} {W CI OI OO : Type} {s : ℕ} {first : ℕ × Option L}
  {bl : List (ℕ × List (ℕ × Option L))}

/-- The brane at the end of two words, the first ending as another one does. -/
theorem lastBrane_append_congr {U U' V : List (ℕ × Option L)} (h : lastBrane U = lastBrane U') :
    lastBrane (U ++ V) = lastBrane (U' ++ V) := by
  rcases List.eq_nil_or_concat V with rfl | ⟨V, z, rfl⟩
  · simpa using h
  · simp [lastBrane, List.concat_eq_append, ← List.append_assoc]

/-- The insertion at a corner. -/
theorem expandSlot_split {A C : List (ℕ × List (ℕ × Option L))} {z : ℕ × Option L}
    {B : List (ℕ × Option L)} (hd : (bl.map Prod.fst).Nodup) (hb : bl = A ++ (z.1, B) :: C) :
    expandSlot s first bl z =
      (renameMark s first z.1, lastBrane (first :: A.flatMap Prod.snd)) :: B := by
  have hA : z.1 ∉ A.map Prod.fst := fun hm => by
    rw [hb, List.map_append, List.map_cons] at hd
    exact (List.nodup_append.1 hd).2.2 _ hm _ List.mem_cons_self rfl
  have hB : blockAt bl z.1 = B := by
    rw [blockAt_eq_blockOf]
    exact blockOf_eq hd (b := (z.1, B)) (by simp [hb])
  rw [expandSlot, hB, cornerRelabel_split hb hA, lastBrane, getLast?_placed]
  simp

/-- Slots off the circle stay, all of a word. -/
theorem flatMap_expandSlot_of_notMem {v : List (ℕ × Option L)}
    (h : ∀ z ∈ v, z.1 ∉ bl.map Prod.fst) : v.flatMap (expandSlot s first bl) = v := by
  refine Eq.trans ?_ (List.flatMap_singleton' v)
  simp only [List.flatMap_def]
  exact congrArg List.flatten (List.map_congr_left fun z hz =>
    IsCircleInsertion.expandSlot_of_notMem (h z hz))

/-- An insertion into modified words. -/
theorem insertCircle_modifyWord {s' : ℕ} {first' : ℕ × Option L}
    {bl' : List (ℕ × List (ℕ × Option L))} {R : List (CellItem L W CI OI OO)}
    {g : ℕ × Option L → List (ℕ × Option L)}
    (h : ∀ x ∈ R, ∀ z ∈ x.word,
      (g z).flatMap (expandSlot s first bl) = expandSlot s' first' bl' z) :
    insertCircle s first bl (R.map (CellItem.modifyWord (List.flatMap g))) =
      insertCircle s' first' bl' R := by
  rw [insertCircle, insertCircle, List.map_map]
  refine List.map_congr_left fun x hx => ?_
  have hw : ∀ w : List (ℕ × Option L), x.word = w →
      (w.flatMap g).flatMap (expandSlot s first bl) = w.flatMap (expandSlot s' first' bl') := by
    rintro w rfl
    rw [List.flatMap_assoc]
    exact List.flatMap_congr fun z hz => h x hx z hz
  cases x <;> simp [CellItem.modifyWord] <;> exact hw _ rfl

/-- The slots of a list with blocks inserted. -/
theorem itemSlots_insertCircle_perm {X : List (CellItem L W CI OI OO)}
    (hd : (bl.map Prod.fst).Nodup) (hn : (itemSlots X).Nodup)
    (hsub : ∀ x ∈ bl.map Prod.fst, x ∈ itemSlots X) (hs : s ∈ bl.map Prod.fst) :
    (itemSlots (insertCircle s first bl X)).Perm
      ((itemSlots X).map (renameMark s first) ++ (bl.flatMap Prod.snd).map Prod.fst) := by
  have hw : (insertCircle s first bl X).flatMap CellItem.word =
      (X.flatMap CellItem.word).flatMap (expandSlot s first bl) := by
    simp [insertCircle, List.flatMap_map, List.flatMap_assoc, word_modifyWord_flatMap]
  rw [itemSlots, hw]
  refine ((flatMap_cons_perm (cornerRelabel s first bl) (fun z => blockAt bl z.1) _).map
    Prod.fst).trans ?_
  rw [List.map_append]
  refine List.Perm.append (List.Perm.of_eq ?_) (List.Perm.map _ ?_)
  · rw [itemSlots, List.map_map, List.map_map]
    refine List.map_congr_left fun z _ => ?_
    simp only [Function.comp_apply]
    by_cases hz : z.1 ∈ bl.map Prod.fst
    · obtain ⟨A, B, C, hb⟩ := IsCircleInsertion.exists_split_corner hz
      have e := expandSlot_split (s := s) (first := first) hd hb
      rw [expandSlot, List.cons_eq_cons] at e
      rw [e.1]
    · rw [cornerRelabel_of_notMem hz, renameMark, if_neg fun he : z.1 = s => hz (he ▸ hs)]
  · rw [show ((X.flatMap CellItem.word).flatMap fun z => blockAt bl z.1) =
        (itemSlots X).flatMap (blockAt bl) by rw [itemSlots, List.flatMap_map]]
    refine ((List.filter_append_perm (fun x => decide (x ∈ bl.map Prod.fst))
      (itemSlots X)).flatMap_right (blockAt bl)).symm.trans ?_
    rw [List.flatMap_append, (List.flatMap_eq_nil_iff (f := blockAt bl)
        (l := (itemSlots X).filter fun x => !decide (x ∈ bl.map Prod.fst))).2 fun a ha => by
        simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at ha
        exact IsCircleInsertion.blockAt_of_notMem ha.2, List.append_nil]
    refine (((List.perm_ext_iff_of_nodup (hn.filter _) hd).2 fun a => ?_).flatMap_right _).trans
      (List.Perm.of_eq ?_)
    · simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ha => ha.2, fun ha => ⟨hsub a ha, ha⟩⟩
    · rw [← flatMap_blockOf hd]
      rfl

/-- A stable slot is a slot with room. -/
theorem mem_stableSlots {R : List (CellItem L W CI OI OO)} {x : ℕ} :
    x ∈ stableSlots R ↔ hasRoom R x = true := by
  simp only [stableSlots, hasRoom, List.mem_map, List.mem_flatMap, List.mem_filter,
    List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨z, ⟨y, ⟨hy, hst⟩, hz⟩, rfl⟩
    exact ⟨y, hy, hst, z, hz, rfl⟩
  · rintro ⟨y, hy, hst, z, hz, rfl⟩
    exact ⟨z, ⟨y, ⟨hy, hst⟩, hz⟩, rfl⟩

/-- A sum over cuts whose first piece is not empty. -/
theorem cutSum_cons_of_eq_zero {E : Type*} {M : Type w} [AddCommMonoid M]
    {F : List E → List E → List E → M} {x : E} {w : List E} (h : ∀ B Q, F [] B Q = 0) :
    cutSum F (x :: w) = cutSum (fun P B Q => F (x :: P) B Q) w := by
  rw [cutSum, wordSum, wordSum_congr fun B Q _ => h B Q, wordSum_zero, zero_add]
  rfl

/-- One place with room gets all. -/
theorem fillSum_singleton {A E : Type*} {M : Type w} [AddCommMonoid M] {room : A → Bool} {k : A}
    (hk : room k = true) (r : List E) (G : List (A × List E) → M) :
    fillSum room [k] r G = G [(k, r)] := by
  rw [fillSum_cons, if_pos hk]
  simp only [fillSum_nil]
  induction r generalizing G with
  | nil => simp [wordSum]
  | cons x r ih =>
    rw [wordSum]
    simp only [List.isEmpty_cons, Bool.false_eq_true, if_false, zero_add]
    exact ih fun P => G (P.map fun p => (p.1, x :: p.2))

end General

namespace IsSplitGlue

variable {L : Type u} {W CI OI OO : Type} {e : W} {first : ℕ × Option L}
  {rest : List (ℕ × Option L)} {ci : CI} {s : ℕ} {R : List (CellItem L W CI OI OO)} {C : List ℕ}
  (h : IsSplitGlue e first rest ci s R C)
include h

/-- The whole of the annulus may stand at the mark. -/
theorem exists_insertion : ∃ bl : List (ℕ × List (ℕ × Option L)),
    bl.map Prod.fst = C ∧ IsCircleInsertion e first rest ci s R bl := by
  obtain ⟨C', hC⟩ := h.circle.head
  have hk : ((s, rest) :: C'.map fun x => (x, ([] : List (ℕ × Option L)))).map Prod.fst = C := by
    simp [hC, Function.comp_def]
  refine ⟨_, hk, h.wellFormed, hk ▸ h.circle, ?_, hk ▸ h.disjoint⟩
  rw [List.flatMap_cons, List.flatMap_map, List.flatMap_eq_nil_iff.2 fun _ _ => rfl,
    List.append_nil]

/-- The circle lies in the items. -/
theorem mem_others {x : ℕ} (hx : x ∈ C) : x ∈ itemSlots R := by
  obtain ⟨bl, hk, hb⟩ := h.exists_insertion
  exact hb.corner_mem_others (hk ▸ hx)

/-- The annulus and the items share no slot and repeat none. -/
theorem nodup : ((first :: rest).map Prod.fst).Nodup ∧ (itemSlots R).Nodup ∧
    ∀ a ∈ (first :: rest).map Prod.fst, a ∉ itemSlots R := by
  obtain ⟨bl, -, hb⟩ := h.exists_insertion
  exact ⟨hb.nodup_annulus, hb.nodup_others, fun a ha => hb.notMem_others ha⟩

/-- The new slots are no old ones. -/
theorem two_le_of_mem {a : ℕ} (ha : a ∈ (first :: rest).map Prod.fst ++ itemSlots R) : 2 ≤ a := by
  refine h.two_le a ?_
  rwa [IsCircleInsertion.itemSlots_before]

/-- The new slots are no corners. -/
theorem two_le_corner {a : ℕ} (ha : a ∈ C) : 2 ≤ a :=
  h.two_le_of_mem (List.mem_append_right _ (h.mem_others ha))

/-- No stable slot occurs twice. -/
theorem nodup_stableSlots : (stableSlots R).Nodup :=
  h.nodup.2.1.sublist ((List.filter_sublist.flatMap _).map _)

/-- The items keep their next slots before gluing. -/
theorem nextSlot_eq {a : ℕ} (ha : a ∈ itemSlots R) :
    nextSlot (withCircle e first rest ci s R) a = nextSlot R a := by
  obtain ⟨y, hy, hay⟩ := CellItem.mem_itemSlots.1 ha
  rw [nextSlot_of_mem h.wellFormed.nodup_slots (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ hy)) hay, nextSlot_of_mem h.nodup.2.1 hy hay]

omit h in
/-- The items keep their opposite slots. -/
theorem oppositeEnd_eq : oppositeEnd (withCircle e first rest ci s R) = oppositeEnd R := by
  simp [oppositeEnd, withCircle, CellItem.flip]

/-- The mark is its own opposite slot. -/
theorem oppositeEnd_mark : oppositeEnd R s = s := by
  rw [← IsSplitGlue.oppositeEnd_eq (e := e) (first := first) (rest := rest) (ci := ci) (s := s)]
  exact h.wellFormed.oppositeEnd_eq_self (x := .closedIn ci s) (by simp) rfl

/-- The slot before a slot of the items is in the same component. -/
theorem prev_spec {x : ℕ} (hx : x ∈ itemSlots R) :
    (nextSlot R).symm x ∈ itemSlots R ∧ hasRoom R ((nextSlot R).symm x) = hasRoom R x := by
  have hn := h.nodup.2.1
  have hp : (nextSlot R).symm x ∈ itemSlots R := by
    by_contra hp
    refine hp ?_
    have := nextSlot_of_notMem hp
    rw [Equiv.apply_symm_apply] at this
    rwa [← this]
  obtain ⟨y, hy, hpy⟩ := CellItem.mem_itemSlots.1 hp
  refine ⟨hp, ?_⟩
  have hxy : x ∈ y.word.map Prod.fst := by
    have := List.formPerm_apply_mem_of_mem hpy
    rwa [← nextSlot_of_mem hn hy hpy, Equiv.apply_symm_apply] at this
  rw [hasRoom_of_mem hn hy hpy, hasRoom_of_mem hn hy hxy]

/-- The step from the slot before `x` goes to the opposite slot of `x`. -/
theorem step_prev {x : ℕ} (hx : x ∈ itemSlots R) :
    boundaryStep (withCircle e first rest ci s R) ((nextSlot R).symm x) = oppositeEnd R x := by
  rw [boundaryStep_apply, h.nextSlot_eq (h.prev_spec hx).1, Equiv.apply_symm_apply,
    IsSplitGlue.oppositeEnd_eq]

/-- The new slots and those of the annulus are no items. -/
theorem not_key {bl : List (ℕ × List (ℕ × Option L))} (hk : bl.map Prod.fst = C) :
    0 ∉ bl.map Prod.fst ∧ 1 ∉ bl.map Prod.fst ∧
      ∀ z ∈ first :: rest, z.1 ∉ bl.map Prod.fst := by
  rw [hk]
  refine ⟨fun hc => ?_, fun hc => ?_, fun z hz hc => h.disjoint _ hc (List.mem_map_of_mem hz)⟩
  all_goals exact absurd (h.two_le_corner hc) (by omega)

/-- Gluing with the two new slots among the items repeats no slot. -/
theorem nodup_insertCircle {X : List (CellItem L W CI OI OO)}
    (hX : (itemSlots X).Perm (0 :: 1 :: itemSlots R)) {bl : List (ℕ × List (ℕ × Option L))}
    (hd : (bl.map Prod.fst).Nodup) (hk : ∀ x ∈ bl.map Prod.fst, x < 2 ∨ x ∈ C)
    (hs : s ∈ bl.map Prod.fst) (hflat : bl.flatMap Prod.snd = rest) :
    (itemSlots (insertCircle s first bl X)).Nodup := by
  obtain ⟨ha, hR, hdis⟩ := h.nodup
  have h2 : ∀ {a : ℕ}, a ∈ itemSlots R → 2 ≤ a :=
    fun {a} m => h.two_le_of_mem (List.mem_append_right _ m)
  have hn : (0 :: 1 :: itemSlots R).Nodup :=
    List.nodup_cons.2 ⟨fun hm => by
      rcases List.mem_cons.1 hm with e | hm
      exacts [absurd e (by omega), absurd (h2 hm) (by omega)],
      List.nodup_cons.2 ⟨fun hm => absurd (h2 hm) (by omega), hR⟩⟩
  have hsub : ∀ x ∈ bl.map Prod.fst, x ∈ itemSlots X := fun x hx => by
    refine hX.mem_iff.2 ?_
    rcases hk x hx with h' | h'
    · interval_cases x <;> simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h.mem_others h'))
  refine (itemSlots_insertCircle_perm hd (hX.nodup_iff.2 hn) hsub hs).nodup_iff.2 ?_
  rw [hflat]
  refine ((hX.map _).append_right _).nodup_iff.2 (List.nodup_append.2 ⟨?_, ?_, ?_⟩)
  · refine hn.map_on fun a hma b hmb hab => ?_
    have hf : ∀ c ∈ 0 :: 1 :: itemSlots R, c ≠ first.1 := fun c hc e => by
      have hfm : first.1 ∈ (first :: rest).map Prod.fst := by simp
      have := h.two_le_of_mem (List.mem_append_left (itemSlots R) hfm)
      simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | hc
      · omega
      · omega
      · exact hdis _ hfm (e ▸ hc)
    unfold renameMark at hab
    split_ifs at hab with h₁ h₂ h₂
    · rw [h₁, h₂]
    · exact absurd hab.symm (hf b hmb)
    · exact absurd hab (hf a hma)
    · exact hab
  · exact (List.nodup_cons.1 ha).2
  · intro a hma b hmb hab
    subst hab
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hma
    unfold renameMark at hmb
    split_ifs at hmb
    · exact (List.nodup_cons.1 ha).1 hmb
    · have h2a := h.two_le_of_mem (List.mem_append_left (itemSlots R)
        (List.mem_cons_of_mem first.1 hmb : c ∈ (first :: rest).map Prod.fst))
      simp only [List.mem_cons] at hc
      rcases hc with rfl | rfl | hc
      exacts [absurd h2a (by omega), absurd h2a (by omega),
        hdis _ (List.mem_cons_of_mem _ hmb) hc]

/-- A node in the place of a slot adds the two new slots. -/
theorem itemSlots_pairItems {x : ℕ} (hx : x ∈ itemSlots R) :
    (itemSlots (pairItems R x)).Perm (0 :: 1 :: itemSlots R) := by
  have hw : ∀ y : CellItem L W CI OI OO, (y.modifyWord
      (List.map fun z => if z.1 = x then ((0 : ℕ), z.2) else z)).word =
      y.word.map fun z => if z.1 = x then (0, z.2) else z := fun y => by
    cases y <;> simp [CellItem.modifyWord, CellItem.word]
  have hmod : ((R.flatMap fun y => (y.modifyWord
      (List.map fun z => if z.1 = x then ((0 : ℕ), z.2) else z)).word).map Prod.fst) =
      (itemSlots R).map fun v => if v = x then 0 else v := by
    simp only [hw, ← List.map_flatMap, itemSlots, List.map_map]
    exact List.map_congr_left fun z _ => by simp only [Function.comp_apply]; split_ifs <;> rfl
  refine List.perm_iff_count.2 fun v => ?_
  rw [pairItems, pairDisc, itemSlots, List.flatMap_append, List.map_append, List.flatMap_map,
    List.count_append, hmod]
  obtain ⟨A, D, hAD⟩ := List.append_of_mem hx
  have hnd := h.nodup.2.1
  rw [hAD, List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at hnd
  have hid : ∀ v : List ℕ, x ∉ v → v.map (fun v => if v = x then 0 else v) = v :=
    fun v hv => (List.map_congr_left fun y hy => if_neg fun e : y = x =>
      hv (e ▸ hy)).trans v.map_id
  rw [hAD, List.map_append, List.map_cons, hid A hnd.1.1, hid D hnd.1.2, if_pos rfl]
  simp only [List.count_cons, List.count_nil, List.count_append, List.flatMap_cons,
    List.flatMap_nil, CellItem.word, List.map_cons, List.map_nil, List.append_nil]
  omega

end IsSplitGlue

variable {L : Type u} {W CI OI OO : Type} {K : Type v} [CommRing K] {M : Type w} [AddCommGroup M]
  [Module K M] {d : ℤ} {F : List (CellItem L W CI OI OO) → M} {e : W} {first : ℕ × Option L}
  {rest : List (ℕ × Option L)} {ci : CI} {s : ℕ} {R : List (CellItem L W CI OI OO)} {C : List ℕ}

/-- A node after a slot cuts the block there in three, the middle part on the new disc: the value
is that of the item list with that disc split off and a marker in the block. -/
theorem classValue_nodeItems (h : IsSplitGlue e first rest ci s R C)
    (hF : IsLocalInvariant (K := K) d F) {k : ℕ} {X Y : List (ℕ × List (ℕ × Option L))}
    {a B b : List (ℕ × Option L)}
    (hbl : X ++ (k, a ++ B ++ b) :: Y ∈ fillings (hasRoom R) C rest) :
    classValue K d F s first [(1, none)] (nodeItems R k)
        (X ++ (k, a) :: (1, B) :: (0, b) :: Y) =
      if 2 ≤ B.length then normalValue K d F
        (insertCircle s first (X ++ (k, a ++ (0, lastBrane B) :: b) :: Y)
          (R ++ [.disc (B ++ [(1, lastBrane (first :: (X.flatMap Prod.snd ++ a)))]), .edge 0 1]))
      else 0 := by
  obtain ⟨hkeys, hflat, -⟩ := mem_fillings.1 hbl
  obtain ⟨h0, h1, hann⟩ := h.not_key hkeys
  set bl₁ := X ++ (k, a ++ (0, lastBrane B) :: b) :: Y with hbl₁
  set bl₂ := X ++ (k, a) :: (1, B) :: (0, b) :: Y with hbl₂
  set lab := lastBrane (first :: (X.flatMap Prod.snd ++ a)) with hlab
  have hk₁ : bl₁.map Prod.fst = C := by rw [← hkeys, hbl₁]; simp
  have hnC : (bl₁.map Prod.fst).Nodup := hk₁ ▸ h.circle.nodup
  have hk₂ : (bl₂.map Prod.fst).Perm (0 :: 1 :: C) := by
    rw [← hkeys, hbl₂]
    simp only [List.map_append, List.map_cons]
    rw [List.perm_iff_count]
    intro x
    simp only [List.count_append, List.count_cons]
    omega
  have hn₂ : (bl₂.map Prod.fst).Nodup := by
    refine hk₂.nodup_iff.2 (List.nodup_cons.2 ⟨?_, List.nodup_cons.2
      ⟨hkeys ▸ h1, h.circle.nodup⟩⟩)
    rw [List.mem_cons, not_or, ← hkeys]
    exact ⟨by omega, h0⟩
  have hD : expandSlot s first bl₂ (1, none) = (1, lab) :: B := by
    rw [expandSlot_split (A := X ++ [(k, a)]) (C := (0, b) :: Y) (B := B) hn₂ (by simp [hbl₂]),
      renameMark, if_neg fun e : (1 : ℕ) = s => h1 (hkeys ▸ e ▸ h.circle.self_mem)]
    simp [hlab]
  rw [classValue, List.flatMap_singleton, hD]
  by_cases hB : 2 ≤ B.length
  swap
  · rw [if_neg (by simp only [List.length_cons]; omega), if_neg hB]
  rw [if_pos (by simp only [List.length_cons]; omega), if_pos hB]
  have hBne : B ≠ [] := List.length_pos_iff.1 (by omega)
  have hR : insertCircle s first bl₂
      (R.map (CellItem.modifyWord
        (List.flatMap fun z => if z.1 = k then [z, (0, none)] else [z]))) =
      insertCircle s first bl₁ R := by
    refine insertCircle_modifyWord fun y hy z hz => ?_
    have hz0 : 2 ≤ z.1 := h.two_le_of_mem (List.mem_append_right _
      (CellItem.mem_itemSlots.2 ⟨y, hy, List.mem_map_of_mem hz⟩))
    by_cases hzk : z.1 = k
    · rw [if_pos hzk, List.flatMap_cons, List.flatMap_singleton,
        expandSlot_split (A := X) (C := (1, B) :: (0, b) :: Y) (B := a) hn₂ (by simp [hbl₂, hzk]),
        expandSlot_split (A := X ++ [(k, a), (1, B)]) (z := (0, none)) (C := Y) (B := b) hn₂
          (by simp [hbl₂]),
        expandSlot_split (A := X) (C := Y) (B := a ++ (0, lastBrane B) :: b) hnC
          (by simp [hbl₁, hzk]),
        renameMark, renameMark, if_neg fun e : (0 : ℕ) = s => h0 (hkeys ▸ e ▸ h.circle.self_mem)]
      have : lastBrane (first :: (X.flatMap Prod.snd ++ (a ++ B))) = lastBrane B := by
        rw [show first :: (X.flatMap Prod.snd ++ (a ++ B)) =
          (first :: (X.flatMap Prod.snd ++ a)) ++ B by simp, lastBrane_append hBne]
      simp [this]
    · rw [if_neg hzk, List.flatMap_singleton]
      by_cases hzC : z.1 ∈ bl₁.map Prod.fst
      swap
      · rw [IsCircleInsertion.expandSlot_of_notMem hzC,
          IsCircleInsertion.expandSlot_of_notMem]
        rw [hk₂.mem_iff, ← hk₁]
        simp only [List.mem_cons, not_or]
        exact ⟨by omega, by omega, hzC⟩
      simp only [hbl₁, List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hzC
      rcases hzC with hzC | hzC | hzC
      · obtain ⟨A, D, E, hX⟩ := IsCircleInsertion.exists_split_corner hzC
        rw [expandSlot_split (A := A) (C := E ++ (k, a) :: (1, B) :: (0, b) :: Y) (B := D) hn₂
            (by simp [hbl₂, hX]),
          expandSlot_split (A := A) (C := E ++ (k, a ++ (0, lastBrane B) :: b) :: Y) (B := D) hnC
            (by simp [hbl₁, hX])]
      · exact absurd hzC hzk
      · obtain ⟨A, D, E, hY⟩ := IsCircleInsertion.exists_split_corner hzC
        rw [expandSlot_split (A := X ++ (k, a) :: (1, B) :: (0, b) :: A) (C := E) (B := D) hn₂
            (by simp [hbl₂, hY]),
          expandSlot_split (A := X ++ (k, a ++ (0, lastBrane B) :: b) :: A) (C := E) (B := D) hnC
            (by simp [hbl₁, hY])]
        refine congrArg (fun l => (_, l) :: D) ?_
        rw [show first :: (X ++ (k, a) :: (1, B) :: (0, b) :: A).flatMap Prod.snd =
            (first :: (X.flatMap Prod.snd ++ a) ++ B) ++ (b ++ A.flatMap Prod.snd) by simp,
          show first :: (X ++ (k, a ++ (0, lastBrane B) :: b) :: A).flatMap Prod.snd =
            (first :: (X.flatMap Prod.snd ++ a) ++ [(0, lastBrane B)]) ++
              (b ++ A.flatMap Prod.snd) by simp]
        refine lastBrane_append_congr ?_
        rw [lastBrane_append hBne, lastBrane_append (by simp)]
        simp [lastBrane]
  have hB' : ∀ z ∈ B ++ [(1, lab)], z.1 ∉ bl₁.map Prod.fst := fun z hz => by
    rw [hk₁, ← hkeys]
    rcases List.mem_append.1 hz with hz | hz
    · refine hann z (List.mem_cons_of_mem _ ?_)
      rw [← hflat]
      simp [hz]
    · rw [List.mem_singleton.1 hz]
      exact h1
  have e₂ : insertCircle s first bl₂ (nodeItems R k) =
      insertCircle s first bl₁ R ++ CellItem.disc ([(1, lab)] ++ B) :: [.edge 0 1] := by
    rw [← hR, nodeItems, insertCircle, insertCircle, List.map_append]
    simp [CellItem.modifyWord, hD]
  have e₁ : insertCircle s first bl₁ (R ++ [.disc (B ++ [(1, lab)]), .edge 0 1]) =
      insertCircle s first bl₁ R ++ CellItem.disc (B ++ [(1, lab)]) :: [.edge 0 1] := by
    rw [insertCircle, insertCircle, List.map_append]
    simp [CellItem.modifyWord, flatMap_expandSlot_of_notMem hB']
  rw [e₂, e₁]
  have hlen : 3 ≤ ([((1 : ℕ), lab)] ++ B).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  refine normalValue_rotate hF _ _ _ _ ?_ hlen
  rw [← e₂]
  refine h.nodup_insertCircle ?_ hn₂ (fun x hx => ?_) ?_ (by rw [← hflat, hbl₂]; simp)
  · refine List.perm_iff_count.2 fun x => ?_
    rw [nodeItems, itemSlots, List.flatMap_append, List.map_append, List.flatMap_map]
    have hmod : ((R.flatMap fun y => (y.modifyWord (List.flatMap fun z =>
        if z.1 = k then [z, (0, none)] else [z])).word).map Prod.fst).count x =
        (itemSlots R).count x + if x = 0 then (itemSlots R).count k else 0 := by
      have hw : ∀ y : CellItem L W CI OI OO, (y.modifyWord (List.flatMap fun z =>
          if z.1 = k then [z, (0, none)] else [z])).word =
          y.word.flatMap fun z => if z.1 = k then [z, (0, none)] else [z] := fun y => by
        cases y <;> simp [CellItem.modifyWord, CellItem.word]
      simp only [hw, ← List.flatMap_assoc, itemSlots]
      induction R.flatMap CellItem.word with
      | nil => simp
      | cons z v ih =>
        rw [List.flatMap_cons, List.map_append, List.count_append, ih, List.map_cons,
          List.count_cons, List.count_cons]
        by_cases hzk : z.1 = k <;> simp [hzk, List.count_cons] <;> split_ifs <;> omega
    have hkR : (itemSlots R).count k = 1 :=
      List.count_eq_one_of_mem h.nodup.2.1 (h.mem_others (hkeys ▸ by simp))
    rw [List.count_append, hmod, hkR]
    simp only [List.count_cons, List.count_nil, List.flatMap_cons, List.flatMap_nil,
      CellItem.word, List.map_cons, List.map_nil, List.append_nil, beq_iff_eq]
    split_ifs <;> omega
  · have := hk₂.mem_iff.1 hx
    simp only [List.mem_cons] at this
    rcases this with h' | h' | h'
    exacts [.inl (by omega), .inl (by omega), .inr h']
  · rw [hk₂.mem_iff]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h.circle.self_mem)

/-- A filling split at a corner. -/
theorem exists_split_filling {A E : Type*} [DecidableEq A] {room : A → Bool} {C : List A}
    {r : List E} {bl : List (A × List E)} (hC : C.Nodup) (hbl : bl ∈ fillings room C r) {k : A}
    (hk : k ∈ C) : ∃ X Y, bl = X ++ (k, blockOf bl k) :: Y ∧ k ∉ X.map Prod.fst ∧
      k ∉ Y.map Prod.fst := by
  obtain ⟨hkeys, -, -⟩ := mem_fillings.1 hbl
  rw [← hkeys] at hC hk
  obtain ⟨⟨y, B⟩, hb, rfl⟩ := List.mem_map.1 hk
  rw [blockOf_eq hC hb]
  obtain ⟨X, Y, rfl⟩ := List.append_of_mem hb
  rw [List.map_append, List.map_cons, List.nodup_append] at hC
  exact ⟨X, Y, rfl, fun hm => hC.2.2 _ hm _ List.mem_cons_self rfl,
    (List.nodup_cons.1 hC.2.1).1⟩

open Classical in
/-- **The nodes with only new slots on one side** are the degenerations of the annulus away from
its marked point, glued. -/
theorem fillSum_nodeTerm (h : IsSplitGlue e first rest ci s R C)
    (hF : IsLocalInvariant (K := K) d F) :
    fillSum (hasRoom R) C rest (fun bl =>
        ((stableSlots R).map fun k => nodeTerm K d F s first R k bl).sum) =
      cutSum (fun P B Q => if CutCond (fun _ => True) P B Q then
        fillSum (hasRoom R) C (P ++ (0, lastBrane B) :: Q).tail (fun bl =>
          normalValue K d F (insertCircle s first bl
            (R ++ [.disc (B ++ [(1, lastBrane P)]), .edge 0 1]))) else 0) (first :: rest) := by
  rw [cutSum_cons_of_eq_zero fun B Q => if_neg fun hc => hc.1 rfl]
  set G : List (ℕ × Option L) → List (ℕ × List (ℕ × Option L)) → M := fun B bl =>
    if 2 ≤ B.length then normalValue K d F (insertCircle s first bl
      (R ++ [.disc (B ++ [(1, lastBrane (first :: (bl.flatMap Prod.snd).takeWhile
        fun z => decide (z.1 ≠ 0)))]), .edge 0 1])) else 0 with hG
  have h0 : ∀ z ∈ rest, z.1 ≠ 0 := fun z hz => by
    have := h.two_le_of_mem (List.mem_append_left (itemSlots R)
      (List.mem_map_of_mem (f := Prod.fst) (List.mem_cons_of_mem first hz)))
    omega
  rw [cutSum_congr (G := fun P B Q => fillSum (hasRoom R) C (P ++ (0, lastBrane B) :: Q) (G B))
    fun P B Q hw => ?_]
  swap
  · by_cases hB : 2 ≤ B.length
    · rw [if_pos ⟨List.cons_ne_nil _ _, hB, trivial⟩, List.cons_append, List.tail_cons]
      refine fillSum_congr fun bl hbl => ?_
      have hP : (bl.flatMap Prod.snd).takeWhile (fun z => decide (z.1 ≠ 0)) = P := by
        rw [(mem_fillings.1 hbl).2.1, List.takeWhile_append_of_pos,
          List.takeWhile_cons_of_neg (by simp), List.append_nil]
        intro z hz
        simpa using h0 z (hw ▸ List.mem_append_left _ hz)
      simp only [hG, if_pos hB, hP]
    · rw [if_neg fun hc => hB hc.2.1, fillSum_eq_zero fun bl _ => by simp only [hG, if_neg hB]]
  rw [cutSum_fillSum_mark h.circle.nodup rest (fun B => ((0 : ℕ), lastBrane B)) G]
  refine fillSum_congr fun bl hbl => ?_
  obtain ⟨hkeys, hflat, -⟩ := mem_fillings.1 hbl
  obtain ⟨hk0, hk1, -⟩ := h.not_key hkeys
  -- away from the circle the new disc has no room
  have hzero : ∀ k, k ∉ C → nodeTerm K d F s first R k bl = 0 := fun k hk => by
    rw [← hkeys] at hk
    rw [nodeTerm, openSum, blockOf_eq_nil hk, wordSum, openBlocks_of_notMem hk, openSum,
      blockOf_eq_nil hk1, wordSum, openBlocks_of_notMem hk1, classValue]
    rw [List.flatMap_singleton, IsCircleInsertion.expandSlot_of_notMem hk1]
    simp
  have hsame : ∀ k ∈ C, nodeTerm K d F s first R k bl =
      cutSum (fun a B b => G B (putBlock k (a ++ (0, lastBrane B) :: b) bl)) (blockOf bl k) := by
    intro k hk
    obtain ⟨X, Y, hb, hX, hY⟩ := exists_split_filling h.circle.nodup hbl hk
    rw [nodeTerm, openSum, cutSum]
    refine wordSum_congr fun a r har => ?_
    rw [hb] at hkeys
    have hk1' : 1 ∉ (X ++ [(k, a)]).map Prod.fst ∧ 1 ∉ Y.map Prod.fst := by
      rw [hb] at hk1
      simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons, not_or] at hk1
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton, not_or]
      exact ⟨⟨hk1.1, hk1.2.1⟩, hk1.2.2⟩
    have hb₁ : openBlocks k 1 a r bl = (X ++ [(k, a)]) ++ (1, r) :: Y := by
      rw [hb, openBlocks_split hX hY]; simp
    rw [openSum, hb₁, show blockOf ((X ++ [(k, a)]) ++ (1, r) :: Y) 1 = r by
      rw [blockOf, List.lookup_append, List.lookup_eq_none_iff.2 fun p hp => bne_iff_ne.2
        fun e => hk1'.1 (by rw [e]; exact List.mem_map_of_mem hp)]
      simp]
    refine wordSum_congr fun B b hBb => ?_
    have hmem : X ++ (k, a ++ B ++ b) :: Y ∈ fillings (hasRoom R) C rest := by
      rw [List.append_assoc, hBb, har, ← hb]
      exact hbl
    rw [openBlocks_split hk1'.1 hk1'.2, List.append_assoc, List.singleton_append,
      classValue_nodeItems h hF hmem]
    have hput : putBlock k (a ++ (0, lastBrane B) :: b) bl =
        X ++ (k, a ++ (0, lastBrane B) :: b) :: Y := by
      rw [hb, putBlock, List.map_append, List.map_cons, ← putBlock, ← putBlock,
        putBlock_of_notMem hX, putBlock_of_notMem hY]
      simp
    simp only [hG, hput]
    by_cases hB : 2 ≤ B.length
    swap
    · rw [if_neg hB, if_neg hB]
    rw [if_pos hB, if_pos hB]
    have htake : ((X ++ (k, a ++ (0, lastBrane B) :: b) :: Y).flatMap Prod.snd).takeWhile
        (fun z => decide (z.1 ≠ 0)) = X.flatMap Prod.snd ++ a := by
      rw [show (X ++ (k, a ++ (0, lastBrane B) :: b) :: Y).flatMap Prod.snd =
          (X.flatMap Prod.snd ++ a) ++ (0, lastBrane B) :: (b ++ Y.flatMap Prod.snd) by simp,
        List.takeWhile_append_of_pos, List.takeWhile_cons_of_neg (by simp), List.append_nil]
      intro z hz
      refine decide_eq_true (h0 z ?_)
      rw [← (mem_fillings.1 hmem).2.1]
      simp only [List.flatMap_append, List.flatMap_cons, List.mem_append] at hz ⊢
      tauto
    rw [htake]
  rw [← List.sum_toFinset _ h.nodup_stableSlots, ← List.sum_toFinset _ h.circle.nodup,
    ← Finset.sum_subset (Finset.inter_subset_left (s₂ := C.toFinset)) fun k hk hk' =>
      hzero k fun hkC => hk' (Finset.mem_inter.2 ⟨hk, List.mem_toFinset.2 hkC⟩),
    ← Finset.sum_subset (Finset.inter_subset_right (s₁ := (stableSlots R).toFinset)) fun k hk hk' =>
      if_neg fun hr => hk' (Finset.mem_inter.2
        ⟨List.mem_toFinset.2 (mem_stableSlots.2 hr), hk⟩)]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_inter, List.mem_toFinset] at hk
  rw [if_pos (mem_stableSlots.1 hk.1), hsame k hk.2]

open Classical in
/-- **The node that takes the mark along** is the degeneration of the annulus around its marked
point, glued. -/
theorem fillSum_pairTerm_mark (h : IsSplitGlue e first rest ci s R C)
    (hF : IsLocalInvariant (K := K) d F) (hs : s ∈ stableSlots R) :
    fillSum (hasRoom R) C rest (pairTerm K d F s first R s) =
      cutSum (fun P B Q => if WrapCond P B Q then
        fillSum (hasRoom R) C B (fun bl =>
          normalValue K d F (insertCircle s (0, lastBrane P) bl
            (R ++ [.disc (Q ++ P ++ [(1, lastBrane (P ++ B))]), .edge 0 1]))) else 0)
        (first :: rest) := by
  obtain ⟨C', hC'⟩ := h.circle.head
  have hsR : s ∈ itemSlots R := h.mem_others h.circle.self_mem
  have hroom : hasRoom R s = true := mem_stableSlots.1 hs
  obtain ⟨hpR, hproom⟩ := h.prev_spec hsR
  set p := (nextSlot R).symm s with hp
  -- the slot before the mark is the last corner
  obtain ⟨Z, hZ⟩ : ∃ Z, C = Z ++ [p] := by
    obtain ⟨Z, q, hq⟩ : ∃ Z q, C = Z ++ [q] :=
      ⟨_, _, (List.dropLast_append_getLast (hC' ▸ List.cons_ne_nil s C')).symm⟩
    refine ⟨Z, ?_⟩
    have : q = p := (boundaryStep (withCircle e first rest ci s R)).injective <| by
      rw [h.circle.apply_last hq, hp, h.step_prev hsR, h.oppositeEnd_mark]
    rwa [this] at hq
  have h2 : ∀ a ∈ C, 2 ≤ a := fun a => h.two_le_corner
  have hC1 : refineAfter p 1 C = s :: (C' ++ [1]) := by
    conv_lhs => rw [hZ, refineAfter_split (hZ ▸ h.circle.nodup)]
    rw [show Z ++ p :: [1] = (Z ++ [p]) ++ [1] by simp, ← hZ, hC', List.cons_append]
  have hn1 : (s :: (C' ++ [1])).Nodup := hC1 ▸ nodup_refineAfter h.circle.nodup
    fun hm => absurd (h2 1 hm) (by omega)
  have hC0 : refineAfter s 0 (refineAfter p 1 C) = s :: 0 :: (C' ++ [1]) := by
    rw [hC1]
    exact refineAfter_split (X := []) hn1
  have hn0 : (s :: 0 :: (C' ++ [1])).Nodup := hC0 ▸ nodup_refineAfter (hC1 ▸ hn1) fun hm => by
    rcases mem_refineAfter.1 hm with hm | ⟨hm, -⟩
    · exact absurd (h2 0 hm) (by omega)
    · exact absurd hm (by omega)
  have hsR' : splitRoom R s = true := by simp [splitRoom, hroom]
  have hcongr : ∀ x ∈ C, hasRoom R x = splitRoom R x := fun x hx => by
    simp [splitRoom, show ¬ x < 2 by have := h2 x hx; omega]
  rw [fillSum_room_congr hcongr]
  simp only [show pairTerm K d F s first R s = openSum p 1 (openSum s 0
    (classValue K d F s first (pairDisc R s) (pairItems R s))) from rfl]
  rw [← fillSum_refineAfter h.circle.nodup (fun _ => by simp [splitRoom, hproom, hroom])
      (by simp [splitRoom]),
    ← fillSum_refineAfter (hC1 ▸ hn1) (fun _ => hsR') (by simp [splitRoom]), hC0,
    fillSum_cons, if_pos hsR', cutSum_cons_of_eq_zero fun B Q => if_neg fun hc => hc.1 rfl, cutSum]
  refine wordSum_congr fun a w haw => ?_
  rw [fillSum_cons, if_pos (by simp [splitRoom])]
  simp only [fillSum_append, fillSum_singleton (show splitRoom R 1 = true by simp [splitRoom])]
  rw [← wordSum_assoc]
  refine wordSum_congr fun B q hBq => ?_
  have hB : ∀ bl : List (ℕ × List (ℕ × Option L)) → M,
      fillSum (hasRoom R) C B bl = wordSum (fun a₀ u =>
      fillSum (splitRoom R) C' u fun Pu => bl ((s, a₀) :: Pu)) B := fun bl => by
    rw [hC', fillSum_cons, if_pos hroom]
    exact wordSum_congr fun a₀ u _ => fillSum_room_congr
      (fun x hx => hcongr x (hC' ▸ List.mem_cons_of_mem _ hx)) _ _
  rw [hB]
  have hcond : WrapCond (first :: a) B q ↔
      3 ≤ (first :: a ++ [((1 : ℕ), (none : Option L))]).length + q.length := by
    simp only [WrapCond, ne_eq, List.cons_ne_nil, not_false_eq_true, true_and, List.length_cons,
      List.length_append, List.length_nil]
    omega
  suffices key : ∀ a₀ u, a₀ ++ u = B → ∀ Pu ∈ fillings (splitRoom R) C' u,
      classValue K d F s first (pairDisc R s) (pairItems R s)
          ((s, a) :: (0, a₀) :: (Pu ++ [(1, q)])) =
        if WrapCond (first :: a) B q then normalValue K d F
          (insertCircle s (0, lastBrane (first :: a)) ((s, a₀) :: Pu)
            (R ++ [.disc (q ++ first :: a ++ [(1, lastBrane (first :: a ++ B))]), .edge 0 1]))
          else 0 by
    by_cases hc : WrapCond (first :: a) B q
    · rw [if_pos hc]
      exact wordSum_congr fun a₀ u hau => fillSum_congr fun Pu hPu =>
        (key a₀ u hau Pu hPu).trans (if_pos hc)
    · rw [if_neg hc]
      refine Eq.trans ?_ (wordSum_zero B)
      exact wordSum_congr fun a₀ u hau => fillSum_eq_zero fun Pu hPu =>
        (key a₀ u hau Pu hPu).trans (if_neg hc)
  intro a₀ u hau Pu hPu
  obtain ⟨hkeys, hflat, -⟩ := mem_fillings.1 hPu
  set bl₂ := (s, a) :: (0, a₀) :: (Pu ++ [(1, q)]) with hbl₂
  set bl₁ := (s, a₀) :: Pu with hbl₁
  set lP := lastBrane (first :: a) with hlP
  have hk₂ : bl₂.map Prod.fst = s :: 0 :: (C' ++ [1]) := by simp [hbl₂, hkeys]
  have hn₂ : (bl₂.map Prod.fst).Nodup := hk₂ ▸ hn0
  have hk₁ : bl₁.map Prod.fst = C := by simp [hbl₁, hkeys, hC']
  have hn₁ : (bl₁.map Prod.fst).Nodup := hk₁ ▸ h.circle.nodup
  obtain ⟨h0, h1, hann⟩ := h.not_key hk₁
  have hs0 : (0 : ℕ) ≠ s := fun e => absurd (h2 s h.circle.self_mem) (by omega)
  have hs1 : (1 : ℕ) ≠ s := fun e => absurd (h2 s h.circle.self_mem) (by omega)
  set lab := lastBrane (first :: a ++ B) with hlab
  have hes : expandSlot s first bl₂ (s, braneAfter R s) = first :: a := by
    rw [expandSlot_split (A := []) (C := (0, a₀) :: (Pu ++ [(1, q)])) (B := a) hn₂ (by simp [hbl₂]),
      renameMark, if_pos rfl]
    simp [lastBrane]
  have he1 : expandSlot s first bl₂ (1, braneBefore R s) = (1, lab) :: q := by
    rw [expandSlot_split (A := (s, a) :: (0, a₀) :: Pu) (C := []) (B := q) hn₂ (by simp [hbl₂]),
      renameMark, if_neg hs1]
    simp [hlab, ← hau, hflat]
  rw [classValue, pairDisc, List.flatMap_cons, List.flatMap_singleton, hes, he1]
  by_cases hc : WrapCond (first :: a) B q
  swap
  · rw [if_neg hc, if_neg]
    rw [hcond] at hc
    simp only [List.length_cons, List.length_append, List.length_nil] at hc ⊢
    omega
  rw [if_pos hc, if_pos (by
    rw [hcond] at hc
    simp only [List.length_cons, List.length_append, List.length_nil] at hc ⊢
    omega)]
  have hR : insertCircle s first bl₂ (R.map (CellItem.modifyWord
      (List.flatMap fun z => [if z.1 = s then (0, z.2) else z]))) =
      insertCircle s (0, lP) bl₁ R := by
    refine insertCircle_modifyWord fun y hy z hz => ?_
    have hzR : z.1 ∈ itemSlots R := CellItem.mem_itemSlots.2 ⟨y, hy, List.mem_map_of_mem hz⟩
    have hz2 : 2 ≤ z.1 := h.two_le_of_mem (List.mem_append_right _ hzR)
    rw [List.flatMap_singleton]
    by_cases hzs : z.1 = s
    · rw [if_pos hzs,
        expandSlot_split (A := [(s, a)]) (C := Pu ++ [(1, q)]) (B := a₀) hn₂ (by simp [hbl₂]),
        expandSlot_split (A := []) (C := Pu) (B := a₀) hn₁ (by simp [hbl₁, hzs]),
        renameMark, renameMark, if_neg hs0, if_pos hzs]
      simp [hlP, lastBrane]
    · rw [if_neg hzs]
      by_cases hzC : z.1 ∈ Pu.map Prod.fst
      · obtain ⟨A, D, E, hPu'⟩ := IsCircleInsertion.exists_split_corner hzC
        rw [expandSlot_split (A := (s, a) :: (0, a₀) :: A) (C := E ++ [(1, q)]) (B := D) hn₂
            (by simp [hbl₂, hPu']),
          expandSlot_split (A := (s, a₀) :: A) (C := E) (B := D) hn₁ (by simp [hbl₁, hPu']),
          renameMark, renameMark, if_neg hzs, if_neg hzs]
        refine congrArg (fun l => (_, l) :: D) ?_
        rw [show first :: ((s, a) :: (0, a₀) :: A).flatMap Prod.snd =
            (first :: a) ++ (a₀ ++ A.flatMap Prod.snd) by simp,
          show ((0 : ℕ), lP) :: ((s, a₀) :: A).flatMap Prod.snd =
            [((0 : ℕ), lP)] ++ (a₀ ++ A.flatMap Prod.snd) by simp]
        exact lastBrane_append_congr (by simp [hlP, lastBrane])
      · rw [IsCircleInsertion.expandSlot_of_notMem, IsCircleInsertion.expandSlot_of_notMem]
        · simpa [hbl₁, hzs] using hzC
        · simp only [hbl₂, List.map_cons, List.map_append, List.map_nil, List.mem_cons,
            List.mem_append, not_or]
          exact ⟨hzs, by omega, hzC, by omega, List.not_mem_nil⟩
  have hP : ∀ z ∈ q ++ first :: a ++ [(1, lab)], z.1 ∉ bl₁.map Prod.fst := fun z hz => by
    rcases List.mem_append.1 hz with hz | hz
    · refine hann z ?_
      rcases List.mem_append.1 hz with hz | hz
      · exact List.mem_cons_of_mem _ (by rw [← haw, ← hBq]; simp [hz])
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (by rw [← haw]; simp [hz])
    · rw [List.mem_singleton.1 hz]
      exact h1
  have hmap : ∀ y : CellItem L W CI OI OO,
      y.modifyWord (List.map fun z => if z.1 = s then (0, z.2) else z) =
        y.modifyWord (List.flatMap fun z => [if z.1 = s then (0, z.2) else z]) := fun y => by
    cases y <;> simp [CellItem.modifyWord, List.map_eq_flatMap]
  have e₂ : insertCircle s first bl₂ (pairItems R s) = insertCircle s (0, lP) bl₁ R ++
      CellItem.disc ((first :: a ++ [(1, lab)]) ++ q) :: [.edge 0 1] := by
    rw [← hR, pairItems, pairDisc, insertCircle, insertCircle, List.map_append,
      List.map_congr_left fun y _ => hmap y]
    simp [CellItem.modifyWord, hes, he1]
  have e₁ : insertCircle s (0, lP) bl₁
      (R ++ [.disc (q ++ first :: a ++ [(1, lab)]), .edge 0 1]) =
      insertCircle s (0, lP) bl₁ R ++ CellItem.disc (q ++ (first :: a ++ [(1, lab)])) ::
        [.edge 0 1] := by
    rw [insertCircle, insertCircle, List.map_append]
    simp only [List.map_cons, List.map_nil, CellItem.modifyWord, flatMap_expandSlot_of_notMem hP]
    simp [List.append_assoc]
  rw [e₂, e₁]
  refine normalValue_rotate hF _ _ _ _ ?_ ?_
  · rw [← e₂]
    refine h.nodup_insertCircle ?_ hn₂ (fun x hx => ?_) (by simp [hbl₂]) ?_
    · exact h.itemSlots_pairItems hsR
    · rw [hk₂] at hx
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | hx | rfl
      exacts [.inr h.circle.self_mem, .inl (by omega), .inr (hC' ▸ List.mem_cons_of_mem _ hx),
        .inl (by omega)]
    · rw [← haw, ← hBq, ← hau]
      simp [hbl₂, hflat]
  · rw [hcond] at hc
    simp only [List.length_append, List.length_cons, List.length_nil] at hc ⊢
    omega

end ChainFactorization
