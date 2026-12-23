/-
Blocks of slots inserted along a closed circle.
-/
import Canon.Lemmas.ChainFactorization.Cellular.CircleCorners
import Canon.Lemmas.ChainFactorization.Cellular.GlueSurface

/-!
# Inserting an annulus along a circle

Gluing removes an annulus with slots `first :: rest` and a closed incoming boundary at `s`, puts
`first` in the place of `s` and a block of `rest` after each corner of the circle of `s`.  Here
this operation is studied on any well formed list of items: each corner of the result stands
where a slot of the annulus, its anchor, stood, and the boundary steps of the result either follow
those of the anchors or cross an edge of the circle without changing the anchor.

* `ChainFactorization.expandSlot`, `insertCircle`: the operation, slot by slot.
* `ChainFactorization.withCircle`: the list before gluing.
* `ChainFactorization.IsCircleInsertion`: the hypotheses.
* `ChainFactorization.IsCircleInsertion.step_cases`: the boundary steps of the result.
* `ChainFactorization.IsCircleInsertion.isWellFormed`: the result is well formed.
* `ChainFactorization.IsCircleInsertion.brane_eq_of_ends`: branes at boundaries are kept.
-/

universe u

namespace ChainFactorization

open List CellItem

variable {L : Type u} {W CI OI OO : Type}

/-- The block after the slot `x`. -/
def blockAt (blocks : List (ℕ × List (ℕ × Option L))) (x : ℕ) : List (ℕ × Option L) :=
  (blocks.lookup x).getD []

/-- The new name and brane of a slot when the circle of `s` is glued. -/
def cornerRelabel (s : ℕ) (first : ℕ × Option L) (blocks : List (ℕ × List (ℕ × Option L)))
    (z : ℕ × Option L) : ℕ × Option L :=
  match (cornerLabels first.2 blocks).lookup z.1 with
  | some l => (if z.1 = s then first.1 else z.1, l)
  | none => z

/-- A slot and the block that is put after it. -/
def expandSlot (s : ℕ) (first : ℕ × Option L) (blocks : List (ℕ × List (ℕ × Option L)))
    (z : ℕ × Option L) : List (ℕ × Option L) :=
  cornerRelabel s first blocks z :: blockAt blocks z.1

/-- The items after gluing, `R` being those other than the annulus and the closed boundary. -/
def insertCircle (s : ℕ) (first : ℕ × Option L) (blocks : List (ℕ × List (ℕ × Option L)))
    (R : List (CellItem L W CI OI OO)) : List (CellItem L W CI OI OO) :=
  R.map (CellItem.modifyWord fun w => w.flatMap (expandSlot s first blocks))

/-- The slot of the annulus last placed after the blocks `P`. -/
def lastPlaced (first : ℕ × Option L) (P : List (ℕ × List (ℕ × Option L))) : ℕ × Option L :=
  (P.flatMap Prod.snd).getLast?.getD first

/-- The slot of the annulus whose corner a corner of the glued circle continues; other slots are
their own anchors. -/
def circleAnchor (s : ℕ) (first : ℕ × Option L) (blocks : List (ℕ × List (ℕ × Option L)))
    (y : ℕ) : ℕ :=
  if y ∈ blocks.map Prod.fst ∧ y ≠ s then
    (lastPlaced first (blocks.takeWhile fun b => b.1 != y)).1
  else y

/-- The new name of a slot. -/
def renameMark (s : ℕ) (first : ℕ × Option L) (x : ℕ) : ℕ := if x = s then first.1 else x

/-- The keys of the corner labels are the corners. -/
theorem map_fst_cornerLabels (blocks : List (ℕ × List (ℕ × Option L))) (cur : Option L) :
    (cornerLabels cur blocks).map Prod.fst = blocks.map Prod.fst := by
  induction blocks generalizing cur with
  | nil => rfl
  | cons b blocks ih => obtain ⟨x, B⟩ := b; simp [cornerLabels, ih]

/-- A corner gets the brane of the last slot placed before it. -/
theorem lookup_cornerLabels (P Q : List (ℕ × List (ℕ × Option L))) (x : ℕ)
    (B : List (ℕ × Option L)) (cur : Option L) (hx : x ∉ P.map Prod.fst) :
    (cornerLabels cur (P ++ (x, B) :: Q)).lookup x =
      some (((P.flatMap Prod.snd).getLast?.map Prod.snd).getD cur) := by
  induction P generalizing cur with
  | nil => simp [cornerLabels]
  | cons b P ih =>
    obtain ⟨y, C⟩ := b
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    simp only [List.cons_append, cornerLabels, List.lookup_cons, beq_eq_false_iff_ne.2 hx.1]
    rw [ih _ hx.2, List.flatMap_cons, List.getLast?_append]
    cases (P.flatMap Prod.snd).getLast? <;> simp

theorem lastPlaced_snd (first : ℕ × Option L) (P : List (ℕ × List (ℕ × Option L))) :
    ((P.flatMap Prod.snd).getLast?.map Prod.snd).getD first.2 = (lastPlaced first P).2 := by
  unfold lastPlaced
  cases (P.flatMap Prod.snd).getLast? <;> rfl

theorem exists_append_lastPlaced (first : ℕ × Option L) (P : List (ℕ × List (ℕ × Option L))) :
    ∃ u, first :: P.flatMap Prod.snd = u ++ [lastPlaced first P] := by
  unfold lastPlaced
  rcases List.eq_nil_or_concat (P.flatMap Prod.snd) with h | ⟨u, a, h⟩
  · exact ⟨[], by simp [h]⟩
  · exact ⟨first :: u, by simp [h]⟩

/-- Each slot of a word is followed by some slot in the doubled word. -/
theorem exists_infix_pair {α : Type*} {w : List α} {z : α} (hz : z ∈ w) :
    ∃ z' ∈ w, [z, z'] <:+: w ++ w := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hz
  cases v with
  | cons y v => exact ⟨y, by simp, u, v ++ (u ++ z :: y :: v), by simp⟩
  | nil =>
    cases u with
    | nil => exact ⟨z, by simp, [], [], by simp⟩
    | cons y u => exact ⟨y, by simp, y :: u, u ++ [z], by simp⟩

/-- Heads and tails of expansions, apart. -/
theorem flatMap_cons_perm {α β : Type*} (h : α → β) (B : α → List β) (l : List α) :
    (l.flatMap fun a => h a :: B a).Perm (l.map h ++ l.flatMap B) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append]
    refine List.Perm.cons _ ((ih.append_left _).trans ?_)
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

theorem word_modifyWord_flatMap (E : ℕ × Option L → List (ℕ × Option L))
    (x : CellItem L W CI OI OO) :
    (x.modifyWord fun w => w.flatMap E).word = x.word.flatMap E := by
  cases x <;> rfl

theorem ends_modifyWord (F : List (ℕ × Option L) → List (ℕ × Option L))
    (x : CellItem L W CI OI OO) : (x.modifyWord F).ends = x.ends := by
  cases x <;> rfl

theorem flip_modifyWord (F : List (ℕ × Option L) → List (ℕ × Option L))
    (x : CellItem L W CI OI OO) : (x.modifyWord F).flip = x.flip := by
  cases x <;> rfl

/-- The items `R` with an annulus and a closed incoming boundary at `s` in front. -/
abbrev withCircle (e : W) (first : ℕ × Option L) (rest : List (ℕ × Option L)) (ci : CI) (s : ℕ)
    (R : List (CellItem L W CI OI OO)) : List (CellItem L W CI OI OO) :=
  CellItem.annulus e (first :: rest) :: CellItem.closedIn ci s :: R

/-- An annulus, a closed incoming boundary at `s` and the other items `R` form a well formed list,
the blocks are given at the corners of the circle of `s`, in order, and make up the annulus
without its first slot, and the circle does not touch the annulus. -/
structure IsCircleInsertion (e : W) (first : ℕ × Option L) (rest : List (ℕ × Option L)) (ci : CI)
    (s : ℕ) (R : List (CellItem L W CI OI OO))
    (blocks : List (ℕ × List (ℕ × Option L))) : Prop where
  wellFormed : IsWellFormed (withCircle e first rest ci s R)
  circle : IsCircleList
    (boundaryStep (withCircle e first rest ci s R)) s
    (blocks.map Prod.fst)
  flatten : blocks.flatMap Prod.snd = rest
  disjoint : ∀ x ∈ blocks.map Prod.fst, x ∉ (first :: rest).map Prod.fst

namespace IsCircleInsertion

variable {e : W} {first : ℕ × Option L} {rest : List (ℕ × Option L)} {ci : CI} {s : ℕ}
  {R : List (CellItem L W CI OI OO)} {blocks : List (ℕ × List (ℕ × Option L))}
  (h : IsCircleInsertion e first rest ci s R blocks)

include h

omit h in
/-- The slots before gluing. -/
theorem itemSlots_before : itemSlots (withCircle e first rest ci s R) = (first :: rest).map
    Prod.fst ++ itemSlots R := by
  simp [itemSlots, CellItem.word]

/-- The slots of the annulus are distinct. -/
theorem nodup_annulus : ((first :: rest).map Prod.fst).Nodup := by
  have := h.wellFormed.nodup_slots
  rw [itemSlots_before] at this
  exact (List.nodup_append.1 this).1

/-- The slots of the other items are distinct. -/
theorem nodup_others : (itemSlots R).Nodup := by
  have := h.wellFormed.nodup_slots
  rw [itemSlots_before] at this
  exact (List.nodup_append.1 this).2.1

/-- No slot of the annulus is a slot of another item. -/
theorem notMem_others {a : ℕ} (ha : a ∈ (first :: rest).map Prod.fst) : a ∉ itemSlots R := by
  have := h.wellFormed.nodup_slots
  rw [itemSlots_before] at this
  exact fun hc => (List.nodup_append.1 this).2.2 a ha a hc rfl

/-- The marked slot is a corner of the circle. -/
theorem mark_mem : s ∈ blocks.map Prod.fst := h.circle.self_mem

/-- Corners of the circle are slots without brane after them. -/
theorem corner_spec {x : ℕ} (hx : x ∈ blocks.map Prod.fst) :
    x ∈ itemSlots (withCircle e first rest ci s R) ∧ braneAfter (withCircle e first rest ci s R) x
        = none := by
  obtain ⟨P, Q, hC⟩ := List.append_of_mem hx
  clear hx
  induction P using List.reverseRecOn generalizing x Q with
  | nil =>
    obtain ⟨C', hC'⟩ := h.circle.head
    rw [hC'] at hC
    obtain ⟨rfl, -⟩ := List.cons.inj hC
    exact ⟨h.wellFormed.end_mem_slots (x := .closedIn ci s) (by simp) (by simp [CellItem.ends]),
      (h.wellFormed.closedIn_labels ci s (by simp)).2⟩
  | append_singleton P z ih =>
    have hz := h.circle.apply_next (P := P) (Q := Q) (x := z) (y := x) (by simpa using hC)
    obtain ⟨hm, hn⟩ := ih (x := z) (Q := x :: Q) (by simpa using hC)
    rw [← hz]
    exact ⟨h.wellFormed.boundaryStep_mem hm, (h.wellFormed.step_of_none hm hn).1⟩

/-- The corners are slots of the other items. -/
theorem corner_mem_others {x : ℕ} (hx : x ∈ blocks.map Prod.fst) : x ∈ itemSlots R := by
  have := (h.corner_spec hx).1
  rw [itemSlots_before, List.mem_append] at this
  exact this.resolve_left (h.disjoint x hx)

/-- A block consists of slots of the annulus. -/
theorem block_subset {x : ℕ} {B : List (ℕ × Option L)} (hb : (x, B) ∈ blocks) :
    B.map Prod.fst ⊆ rest.map Prod.fst := fun a ha => by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
  exact List.mem_map_of_mem (h.flatten ▸ List.mem_flatMap.2 ⟨(x, B), hb, hz⟩)

omit h in
/-- A corner splits the list of blocks. -/
theorem exists_split_corner {x : ℕ} (hx : x ∈ blocks.map Prod.fst) :
    ∃ P B Q, blocks = P ++ (x, B) :: Q := by
  obtain ⟨⟨y, B⟩, hb, rfl⟩ := List.mem_map.1 hx
  obtain ⟨P, Q, hPQ⟩ := List.append_of_mem hb
  exact ⟨P, B, Q, hPQ⟩

/-- A corner occurs once. -/
theorem notMem_prefix {P Q : List (ℕ × List (ℕ × Option L))} {x : ℕ} {B}
    (hb : blocks = P ++ (x, B) :: Q) : x ∉ P.map Prod.fst := by
  have := h.circle.nodup
  rw [hb, List.map_append, List.map_cons] at this
  exact fun hc => (List.nodup_append.1 this).2.2 x hc x List.mem_cons_self rfl

/-- The block at a corner. -/
theorem blockAt_corner {P Q : List (ℕ × List (ℕ × Option L))} {x : ℕ} {B}
    (hb : blocks = P ++ (x, B) :: Q) : blockAt blocks x = B := by
  rw [blockAt, lookup_eq_some_of_mem h.circle.nodup (p := (x, B)) (by simp [hb])]
  rfl

omit h in
/-- There is no block at other slots. -/
theorem blockAt_of_notMem {x : ℕ} (hx : x ∉ blocks.map Prod.fst) : blockAt blocks x = [] := by
  have : blocks.lookup x = none := List.lookup_eq_none_iff.2 fun p hp => by
    simp only [bne_iff_ne, ne_eq]
    exact fun he => hx (List.mem_map.2 ⟨p, hp, he.symm⟩)
  simp [blockAt, this]

omit h in
/-- Slots off the circle stay as they are. -/
theorem expandSlot_of_notMem {z : ℕ × Option L} (hz : z.1 ∉ blocks.map Prod.fst) :
    expandSlot s first blocks z = [z] := by
  have : (cornerLabels first.2 blocks).lookup z.1 = none := List.lookup_eq_none_iff.2 fun p hp => by
    simp only [bne_iff_ne, ne_eq]
    exact fun he => hz (by
      rw [← map_fst_cornerLabels blocks first.2]; exact List.mem_map.2 ⟨p, hp, he.symm⟩)
  simp [expandSlot, cornerRelabel, this, blockAt_of_notMem hz]

/-- A corner takes the brane of the last slot placed before it and gets its block. -/
theorem expandSlot_corner {z : ℕ × Option L} {P Q : List (ℕ × List (ℕ × Option L))} {B}
    (hb : blocks = P ++ (z.1, B) :: Q) :
    expandSlot s first blocks z = (renameMark s first z.1, (lastPlaced first P).2) :: B := by
  have hl : (cornerLabels first.2 blocks).lookup z.1 = some (lastPlaced first P).2 := by
    rw [hb, lookup_cornerLabels P Q z.1 B first.2 (h.notMem_prefix hb), lastPlaced_snd]
  simp [expandSlot, cornerRelabel, hl, h.blockAt_corner hb, renameMark]

/-- Only the marked slot gets a new name. -/
theorem cornerRelabel_fst (z : ℕ × Option L) :
    (cornerRelabel s first blocks z).1 = renameMark s first z.1 := by
  by_cases hz : z.1 ∈ blocks.map Prod.fst
  · obtain ⟨P, B, Q, hb⟩ := exists_split_corner hz
    have := h.expandSlot_corner hb
    rw [expandSlot, List.cons_eq_cons] at this
    rw [this.1]
  · have := expandSlot_of_notMem (s := s) (first := first) hz
    rw [expandSlot, List.cons_eq_cons] at this
    rw [this.1, renameMark, if_neg fun he : z.1 = s => hz (he ▸ h.mark_mem)]

/-- The slots after gluing are those before without `s`. -/
theorem itemSlots_perm :
    (itemSlots (insertCircle s first blocks R)).Perm ((first :: rest).map Prod.fst ++
        (itemSlots R).erase s) := by
  have hblocks : ((itemSlots R).flatMap (blockAt blocks)).Perm rest := by
    refine ((List.filter_append_perm (fun x => decide (x ∈ blocks.map Prod.fst))
      (itemSlots R)).flatMap_right (blockAt blocks)).symm.trans ?_
    rw [List.flatMap_append]
    have h2 : ((itemSlots R).filter fun x => !decide (x ∈ blocks.map Prod.fst)).flatMap
        (blockAt blocks) = [] := List.flatMap_eq_nil_iff.2 fun a ha => by
      simp only [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at ha
      exact blockAt_of_notMem ha.2
    rw [h2, List.append_nil]
    have hp : ((itemSlots R).filter fun x => decide (x ∈ blocks.map Prod.fst)).Perm
        (blocks.map Prod.fst) := by
      refine (List.perm_ext_iff_of_nodup (h.nodup_others.filter _) h.circle.nodup).2 fun a => ?_
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ha => ha.2, fun ha => ⟨h.corner_mem_others ha, ha⟩⟩
    refine (hp.flatMap_right _).trans (List.Perm.of_eq ?_)
    rw [List.flatMap_map, ← h.flatten, List.flatMap_def, List.flatMap_def]
    refine congrArg List.flatten (List.map_congr_left fun b hb => ?_)
    simp [blockAt, lookup_eq_some_of_mem h.circle.nodup hb]
  have hw : (insertCircle s first blocks R).flatMap CellItem.word =
      (R.flatMap CellItem.word).flatMap
      (expandSlot s first blocks) := by
    simp [insertCircle, List.flatMap_map, List.flatMap_assoc, word_modifyWord_flatMap]
  rw [itemSlots, hw]
  refine ((flatMap_cons_perm (cornerRelabel s first blocks) (fun z => blockAt blocks z.1)
    _).map Prod.fst).trans ?_
  rw [List.map_append]
  have h1 : ((R.flatMap CellItem.word).map (cornerRelabel s first blocks)).map Prod.fst =
      (itemSlots R).map (renameMark s first) := by
    simp [itemSlots, List.map_map, Function.comp_def, h.cornerRelabel_fst]
  have h2 : ((R.flatMap CellItem.word).flatMap fun z => blockAt blocks z.1) =
      (itemSlots R).flatMap (blockAt blocks) := by
    rw [itemSlots, List.flatMap_map]
  rw [h1, h2]
  have hs := h.corner_mem_others h.mark_mem
  have h3 : ((itemSlots R).map (renameMark s first)).Perm
      (first.1 :: (itemSlots R).erase s) := by
    refine ((List.perm_cons_erase hs).map _).trans (List.Perm.of_eq ?_)
    rw [List.map_cons, renameMark, if_pos rfl]
    congr 1
    conv_rhs => rw [← List.map_id ((itemSlots R).erase s)]
    refine List.map_congr_left fun a ha => if_neg fun he : a = s => ?_
    exact absurd (he ▸ ha) (h.nodup_others.not_mem_erase)
  refine (h3.append (hblocks.map _)).trans ?_
  rw [List.map_cons, List.cons_append, List.cons_append]
  exact List.perm_append_comm.cons _

/-- The slots after gluing are distinct. -/
theorem nodup_itemSlots : (itemSlots (insertCircle s first blocks R)).Nodup := by
  refine h.itemSlots_perm.nodup_iff.2 (List.nodup_append.2
    ⟨h.nodup_annulus, h.nodup_others.erase _, fun a ha b hb hab => ?_⟩)
  exact h.notMem_others ha (hab ▸ List.mem_of_mem_erase hb)

/-- Slots after gluing, among those before. -/
theorem mem_itemSlots_iff {a : ℕ} : a ∈ itemSlots (insertCircle s first blocks R) ↔ a ∈ itemSlots
    (withCircle e first rest ci s R) ∧ a ≠ s := by
  rw [h.itemSlots_perm.mem_iff, itemSlots_before, List.mem_append, List.mem_append,
    h.nodup_others.mem_erase_iff]
  constructor
  · rintro (ha | ⟨hne, ha⟩)
    · exact ⟨Or.inl ha, fun he => h.disjoint s h.mark_mem (he ▸ ha)⟩
    · exact ⟨Or.inr ha, hne⟩
  · rintro ⟨ha | ha, hne⟩
    exacts [Or.inl ha, Or.inr ⟨hne, ha⟩]

/-- After gluing every slot still has one end. -/
theorem ends_perm : ((insertCircle s first blocks R).flatMap CellItem.ends).Perm
    (itemSlots (insertCircle s first blocks R)) := by
  have he : (insertCircle s first blocks R).flatMap CellItem.ends = R.flatMap CellItem.ends := by
    simp [insertCircle, List.flatMap_map, ends_modifyWord]
  have hG : (s :: R.flatMap CellItem.ends).Perm ((first :: rest).map Prod.fst ++ itemSlots R) := by
    simpa [itemSlots_before, CellItem.ends] using h.wellFormed.ends_perm
  rw [he]
  refine (List.Perm.cons_inv (a := s) ?_).trans h.itemSlots_perm.symm
  refine hG.trans ((List.Perm.append_left _ (List.perm_cons_erase
    (h.corner_mem_others h.mark_mem))).trans List.perm_middle)

omit h in
/-- Gluing does not touch the edges. -/
theorem oppositeEnd_insertCircle : oppositeEnd (insertCircle s first blocks R) = oppositeEnd
    (withCircle e first rest ci s R) := by
  have hA : ∀ c w, CellItem.flip (CellItem.annulus c w : CellItem L W CI OI OO) = 1 :=
    fun _ _ => rfl
  have hC : ∀ c a, CellItem.flip (CellItem.closedIn c a : CellItem L W CI OI OO) = 1 :=
    fun _ _ => rfl
  simp [insertCircle, oppositeEnd, Function.comp_def, flip_modifyWord, hA, hC]

/-- Two slots in a row in an expanded word follow each other after gluing. -/
theorem nextSlot_of_infix {x : CellItem L W CI OI OO} (hx : x ∈ R) {a b : ℕ}
    (hi : [a, b] <:+: ((x.word.flatMap (expandSlot s first blocks)).map Prod.fst) ++
      ((x.word.flatMap (expandSlot s first blocks)).map Prod.fst)) : nextSlot
          (insertCircle s first blocks R) a = b := by
  have hm : (x.modifyWord fun w => w.flatMap (expandSlot s first blocks)) ∈
      (insertCircle s first blocks R) :=
    List.mem_map.2 ⟨x, hx, rfl⟩
  have hn := CellItem.nodup_word h.nodup_itemSlots hm
  have ha : a ∈ (x.word.flatMap (expandSlot s first blocks)).map Prod.fst := by
    have := hi.subset (List.mem_cons_self (a := a) (l := [b]))
    rcases List.mem_append.1 this with h | h <;> exact h
  rw [word_modifyWord_flatMap] at hn
  rw [nextSlot_of_mem h.nodup_itemSlots hm (by rwa [word_modifyWord_flatMap]),
    word_modifyWord_flatMap]
  exact formPerm_eq_of_infix hn hi

/-- Inside an expanded slot the following slot comes next. -/
theorem nextSlot_inner {x : CellItem L W CI OI OO} (hx : x ∈ R) {z : ℕ × Option L}
    (hz : z ∈ x.word) {u v : List ℕ} {a b : ℕ}
    (he : (expandSlot s first blocks z).map Prod.fst = u ++ a :: b :: v) :
    nextSlot (insertCircle s first blocks R) a = b := by
  obtain ⟨p, q, hpq⟩ := List.append_of_mem hz
  refine h.nextSlot_of_infix hx ?_
  refine List.IsInfix.trans ?_ (List.prefix_append _ _).isInfix
  rw [hpq, List.flatMap_append, List.flatMap_cons, List.map_append, List.map_append, he]
  exact ⟨(p.flatMap (expandSlot s first blocks)).map Prod.fst ++ u,
    v ++ (q.flatMap (expandSlot s first blocks)).map Prod.fst, by simp⟩

/-- The last slot of an expanded slot is followed by the renamed next slot. -/
theorem nextSlot_last {x : CellItem L W CI OI OO} (hx : x ∈ R) {z : ℕ × Option L}
    (hz : z ∈ x.word) {u : List ℕ} {a : ℕ}
    (he : (expandSlot s first blocks z).map Prod.fst = u ++ [a]) :
    nextSlot (insertCircle s first blocks R) a = renameMark s first
        (nextSlot (withCircle e first rest ci s R) z.1) := by
  obtain ⟨z', -, p, q, hpq⟩ := exists_infix_pair hz
  have hxG : x ∈ (withCircle e first rest ci s R) := List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hx)
  have hnext : nextSlot (withCircle e first rest ci s R) z.1 = z'.1 := by
    rw [nextSlot_of_mem h.wellFormed.nodup_slots hxG (List.mem_map_of_mem hz)]
    refine formPerm_eq_of_infix (CellItem.nodup_word h.wellFormed.nodup_slots hxG)
      ⟨p.map Prod.fst, q.map Prod.fst, ?_⟩
    simpa using congrArg (List.map Prod.fst) hpq
  obtain ⟨t, ht⟩ : ∃ t, (expandSlot s first blocks z').map Prod.fst =
      renameMark s first z'.1 :: t := ⟨_, by rw [expandSlot, List.map_cons, h.cornerRelabel_fst]⟩
  refine h.nextSlot_of_infix hx ⟨(p.flatMap (expandSlot s first blocks)).map Prod.fst ++ u,
    t ++ (q.flatMap (expandSlot s first blocks)).map Prod.fst, ?_⟩
  rw [hnext, ← List.map_append, ← List.flatMap_append, ← hpq]
  simp [List.flatMap_append, he, ht]

omit h in
/-- Other slots keep their names. -/
theorem renameMark_of_ne {v : ℕ} (hv : v ≠ s) : renameMark s first v = v := if_neg hv

omit h in
/-- A slot off the circle is its own anchor. -/
theorem circleAnchor_of_notMem {a : ℕ} (ha : a ∉ blocks.map Prod.fst) :
    circleAnchor s first blocks a = a := if_neg fun hc => ha hc.1

/-- The anchor of a corner. -/
theorem anchor_corner {P Q : List (ℕ × List (ℕ × Option L))} {x : ℕ} {B}
    (hb : blocks = P ++ (x, B) :: Q) :
    circleAnchor s first blocks (renameMark s first x) = (lastPlaced first P).1 := by
  by_cases hx : x = s
  · subst hx
    have hP : P = [] := by
      obtain ⟨C', hC'⟩ := h.circle.head
      cases P with
      | nil => rfl
      | cons p P =>
        rw [hb, List.cons_append, List.map_cons, List.cons.injEq] at hC'
        exact absurd (by simp [hC'.1]) (h.notMem_prefix hb)
    rw [renameMark, if_pos rfl, circleAnchor_of_notMem fun hc => h.disjoint _ hc (by simp)]
    simp [hP, lastPlaced]
  · rw [renameMark_of_ne hx, circleAnchor, if_pos ⟨by simp [hb], hx⟩]
    suffices blocks.takeWhile (fun b => b.1 != x) = P by rw [this]
    rw [hb, List.takeWhile_append_of_pos, List.takeWhile_cons_of_neg (by simp), List.append_nil]
    intro b hbP
    simpa using fun he => h.notMem_prefix hb (List.mem_map.2 ⟨b, hbP, he⟩)

omit h in
/-- The annulus is an item. -/
theorem annulus_mem_before : (CellItem.annulus e (first :: rest) : CellItem L W CI OI OO) ∈
    (withCircle e first rest ci s R) :=
  List.mem_cons_self

/-- An anchor of a corner is a slot of the annulus. -/
theorem lastPlaced_mem (P Q : List (ℕ × List (ℕ × Option L))) (hb : blocks = P ++ Q) :
    lastPlaced first P ∈ first :: rest := by
  obtain ⟨u, hu⟩ := exists_append_lastPlaced first P
  have : lastPlaced first P ∈ first :: P.flatMap Prod.snd := by rw [hu]; simp
  rcases List.mem_cons.1 this with h' | h'
  · simp [h']
  · refine List.mem_cons_of_mem _ ?_
    rw [← h.flatten, hb, List.flatMap_append]
    exact List.mem_append_left _ h'

/-- A slot of a block is no corner. -/
theorem block_notMem {P Q : List (ℕ × List (ℕ × Option L))} {x : ℕ} {B}
    (hb : blocks = P ++ (x, B) :: Q) {a : ℕ} (ha : a ∈ B.map Prod.fst) :
    a ∉ blocks.map Prod.fst := fun hc =>
  h.disjoint a hc (List.mem_cons_of_mem _ (h.block_subset (x := x) (by simp [hb]) ha))

/-- The anchors along an expanded corner. -/
theorem map_anchor_group {P Q : List (ℕ × List (ℕ × Option L))} {x : ℕ} {B}
    (hb : blocks = P ++ (x, B) :: Q) :
    (renameMark s first x :: B.map Prod.fst).map (circleAnchor s first blocks) =
      (lastPlaced first P).1 :: B.map Prod.fst := by
  rw [List.map_cons, h.anchor_corner hb]
  congr 1
  conv_rhs => rw [← List.map_id (B.map Prod.fst)]
  exact List.map_congr_left fun a ha => circleAnchor_of_notMem (h.block_notMem hb ha)

/-- The branes after gluing are those at the anchors. -/
theorem brane_anchor {y : ℕ} (hy : y ∈ itemSlots (insertCircle s first blocks R)) :
    braneAfter (insertCircle s first blocks R) y = braneAfter (withCircle e first rest ci s R)
        (circleAnchor s first blocks y) := by
  obtain ⟨x', hx', hyx⟩ := CellItem.mem_itemSlots.1 hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
  rw [word_modifyWord_flatMap] at hyx
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hyx
  rw [braneAfter_of_mem h.nodup_itemSlots hx' (z := w) (by rwa [word_modifyWord_flatMap])]
  obtain ⟨z, hz, hwz⟩ := List.mem_flatMap.1 hw
  have hxG : x ∈ (withCircle e first rest ci s R) := List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hx)
  by_cases hzc : z.1 ∈ blocks.map Prod.fst
  · obtain ⟨P, B, Q, hb⟩ := exists_split_corner hzc
    rw [h.expandSlot_corner hb, List.mem_cons] at hwz
    rcases hwz with rfl | hwB
    · rw [h.anchor_corner hb]
      exact (braneAfter_of_mem h.wellFormed.nodup_slots annulus_mem_before
        (h.lastPlaced_mem P _ hb)).symm
    · rw [circleAnchor_of_notMem (h.block_notMem hb (List.mem_map_of_mem hwB))]
      refine (braneAfter_of_mem h.wellFormed.nodup_slots annulus_mem_before
        (List.mem_cons_of_mem _ ?_)).symm
      rw [← h.flatten, hb]
      simp [hwB]
  · rw [expandSlot_of_notMem (s := s) (first := first) hzc, List.mem_singleton] at hwz
    subst hwz
    rw [circleAnchor_of_notMem hzc]
    exact (braneAfter_of_mem h.wellFormed.nodup_slots hxG hz).symm

/-- A step from off the circle stays off it. -/
theorem step_notMem_of_off {a : ℕ} (ha : a ∉ blocks.map Prod.fst) :
    boundaryStep (withCircle e first rest ci s R) a ∉ blocks.map Prod.fst := fun hc => ha
        (h.circle.mem_of_apply_mem hc)

/-- A slot off the circle and off the annulus keeps its next slot. -/
theorem nextSlot_off {a : ℕ} (ha : a ∈ itemSlots R) (hc : a ∉ blocks.map Prod.fst) :
    nextSlot (insertCircle s first blocks R) a = nextSlot (withCircle e first rest ci s R) a := by
  obtain ⟨x, hx, hax⟩ := CellItem.mem_itemSlots.1 ha
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hax
  rw [h.nextSlot_last hx hz (u := []) (a := z.1) (by simp
      [expandSlot_of_notMem (s := s) (first := first) hc]),
    renameMark_of_ne]
  intro hs
  refine hc (h.circle.mem_of_apply_mem ?_)
  rw [boundaryStep_apply, hs, h.wellFormed.oppositeEnd_eq_self (x := .closedIn ci s) (by simp) rfl]
  exact h.mark_mem

/-- The boundary steps after gluing inside an expanded corner. -/
theorem step_inner {x : CellItem L W CI OI OO} (hx : x ∈ R) {z : ℕ × Option L} (hz : z ∈ x.word)
    {P Q : List (ℕ × List (ℕ × Option L))} {B} (hb : blocks = P ++ (z.1, B) :: Q)
    {u v : List ℕ} {y b : ℕ} (he : renameMark s first z.1 :: B.map Prod.fst = u ++ y :: b :: v) :
    nextSlot (insertCircle s first blocks R) y = nextSlot (withCircle e first rest ci s R)
        (circleAnchor s first blocks y) ∧
      circleAnchor s first blocks y ∈ (first :: rest).map Prod.fst := by
  have hn : nextSlot (insertCircle s first blocks R) y = b :=
    h.nextSlot_inner hx hz (u := u) (v := v) (by rw [h.expandSlot_corner hb]; exact he)
  have hbB : b ∈ B.map Prod.fst := by
    cases u with
    | nil => rw [List.nil_append, List.cons.injEq] at he; simp [he.2]
    | cons a u => rw [List.cons_append, List.cons.injEq] at he; simp [he.2]
  have hpi : (lastPlaced first P).1 :: B.map Prod.fst =
      u.map (circleAnchor s first blocks) ++ circleAnchor s first blocks y :: b ::
        v.map (circleAnchor s first blocks) := by
    rw [← h.map_anchor_group hb, he, List.map_append, List.map_cons, List.map_cons,
      circleAnchor_of_notMem (h.block_notMem hb hbB)]
  obtain ⟨w, hw⟩ := exists_append_lastPlaced first P
  have hA : (first :: rest).map Prod.fst =
      w.map Prod.fst ++ ((lastPlaced first P).1 :: B.map Prod.fst) ++
        (Q.flatMap Prod.snd).map Prod.fst := by
    rw [← h.flatten, hb, List.flatMap_append, List.flatMap_cons, ← List.cons_append, hw]
    simp
  have hmem : circleAnchor s first blocks y ∈ (first :: rest).map Prod.fst := by
    rw [hA, hpi]; simp
  refine ⟨?_, hmem⟩
  rw [hn, nextSlot_of_mem h.wellFormed.nodup_slots annulus_mem_before hmem]
  refine (formPerm_eq_of_infix h.nodup_annulus ?_).symm
  refine List.IsInfix.trans ?_ (List.prefix_append _ _).isInfix
  rw [hA, hpi]
  exact ⟨w.map Prod.fst ++ u.map (circleAnchor s first blocks),
    v.map (circleAnchor s first blocks) ++ (Q.flatMap Prod.snd).map Prod.fst, by simp⟩

/-- The last slot of the last expanded corner steps like its anchor, the last slot of the
annulus. -/
theorem step_last {x : CellItem L W CI OI OO} (hx : x ∈ R) {z : ℕ × Option L} (hz : z ∈ x.word)
    {P : List (ℕ × List (ℕ × Option L))} {B} (hb : blocks = P ++ [(z.1, B)])
    {u : List ℕ} {y : ℕ} (he : renameMark s first z.1 :: B.map Prod.fst = u ++ [y]) :
    nextSlot (insertCircle s first blocks R) y = nextSlot (withCircle e first rest ci s R)
        (circleAnchor s first blocks y) ∧
      circleAnchor s first blocks y ∈ (first :: rest).map Prod.fst := by
  have hn := h.nextSlot_last hx hz (u := u) (a := y) (by rw [h.expandSlot_corner hb]; exact he)
  have hfs : boundaryStep (withCircle e first rest ci s R) z.1 = s :=
    h.circle.apply_last (P := P.map Prod.fst) (by simp [hb])
  have hns : nextSlot (withCircle e first rest ci s R) z.1 = s :=
      (oppositeEnd (withCircle e first rest ci s R)).injective <| by
    rw [← boundaryStep_apply, hfs,
      h.wellFormed.oppositeEnd_eq_self (x := .closedIn ci s) (by simp) rfl]
  rw [hns, renameMark, if_pos rfl] at hn
  obtain ⟨w, hw⟩ := exists_append_lastPlaced first P
  have hgroup := h.map_anchor_group hb
  rw [he, List.map_append, List.map_cons, List.map_nil] at hgroup
  have hA : (first :: rest).map Prod.fst = (w.map Prod.fst ++
      u.map (circleAnchor s first blocks)) ++ [circleAnchor s first blocks y] := by
    conv_lhs => rw [← h.flatten, hb, List.flatMap_append, ← List.cons_append, hw]
    conv_rhs => rw [List.append_assoc, hgroup]
    simp
  have hmem : circleAnchor s first blocks y ∈ (first :: rest).map Prod.fst := by
    rw [hA]; simp
  refine ⟨?_, hmem⟩
  rw [hn, nextSlot_of_mem h.wellFormed.nodup_slots annulus_mem_before hmem]
  refine (formPerm_eq_of_infix h.nodup_annulus
    ⟨w.map Prod.fst ++ u.map (circleAnchor s first blocks), rest.map Prod.fst, ?_⟩).symm
  conv_rhs => arg 1; rw [hA]
  simp

/-- The last slot of any other expanded corner crosses an edge to the next corner. -/
theorem step_cross {x : CellItem L W CI OI OO} (hx : x ∈ R) {z : ℕ × Option L} (hz : z ∈ x.word)
    {P Q : List (ℕ × List (ℕ × Option L))} {x' : ℕ} {B B'}
    (hb : blocks = P ++ (z.1, B) :: (x', B') :: Q)
    {u : List ℕ} {y : ℕ} (he : renameMark s first z.1 :: B.map Prod.fst = u ++ [y]) :
    boundaryStep (insertCircle s first blocks R) y = x' ∧ renameMark s first x' = x' ∧
      circleAnchor s first blocks x' = circleAnchor s first blocks y ∧
      ∃ p q, CellItem.edge p q ∈ R ∧ (nextSlot (insertCircle s first blocks R) y = p ∨ nextSlot
          (insertCircle s first blocks R) y = q) := by
  have hn := h.nextSlot_last hx hz (u := u) (a := y) (by rw [h.expandSlot_corner hb]; exact he)
  have hfx : boundaryStep (withCircle e first rest ci s R) z.1 = x' :=
    h.circle.apply_next (P := P.map Prod.fst) (Q := Q.map Prod.fst) (by simp [hb])
  have hne : x' ≠ s := by
    obtain ⟨C', hC'⟩ := h.circle.head
    have hnd := h.circle.nodup
    rw [hC'] at hnd
    intro hs
    refine (List.nodup_cons.1 hnd).1 (hs ▸ ?_)
    cases P with
    | nil => rw [hb, List.nil_append, List.map_cons, List.cons.injEq] at hC'; simp [← hC'.2]
    | cons p P => rw [hb, List.cons_append, List.map_cons, List.cons.injEq] at hC'; simp [← hC'.2]
  have hopp : oppositeEnd (withCircle e first rest ci s R) s = s :=
    h.wellFormed.oppositeEnd_eq_self (x := .closedIn ci s) (by simp) rfl
  have hns : nextSlot (withCircle e first rest ci s R) z.1 ≠ s := fun hs => hne
      (by rw [← hfx, boundaryStep_apply, hs, hopp])
  rw [renameMark_of_ne hns] at hn
  have hzc : z.1 ∈ blocks.map Prod.fst := by simp [hb]
  refine ⟨?_, renameMark_of_ne hne, ?_, ?_⟩
  · rw [boundaryStep_apply, hn, oppositeEnd_insertCircle (e := e) (rest := rest) (ci := ci), ←
      boundaryStep_apply, hfx]
  · have h' := h.anchor_corner (P := P ++ [(z.1, B)]) (x := x') (B := B') (Q := Q) (by simp [hb])
    rw [renameMark_of_ne hne] at h'
    rw [h']
    have hgroup := h.map_anchor_group hb
    rw [he, List.map_append, List.map_cons, List.map_nil] at hgroup
    have hl := congrArg List.getLast? hgroup
    rw [List.getLast?_concat, List.getLast?_cons] at hl
    rw [Option.some.inj hl, lastPlaced, lastPlaced, List.flatMap_append, List.getLast?_append]
    cases hB : B.getLast? <;> simp [List.getLast?_map, hB]
  · obtain ⟨hm, hno⟩ := h.corner_spec hzc
    rw [hn]
    rcases (h.wellFormed.step_of_none hm hno).2 with ⟨p, q, hpq, hp⟩ | ⟨c, hc⟩
    · exact ⟨p, q, by simpa using hpq, hp⟩
    · exfalso
      have hx' : x' = nextSlot (withCircle e first rest ci s R) z.1 := by
        rw [← hfx, boundaryStep_apply, h.wellFormed.oppositeEnd_eq_self hc rfl]
      rw [← hx'] at hc
      exact hne (h.wellFormed.closed_face_unique ci s (by simp) c x' hc
        (h.circle.sameCycle (by simp [hb]))).symm

/-- Every boundary step after gluing follows the step of the anchor or keeps the anchor, crossing
an edge. -/
theorem step_cases {y : ℕ} (hy : y ∈ itemSlots (insertCircle s first blocks R)) :
    (nextSlot (insertCircle s first blocks R) y = nextSlot (withCircle e first rest ci s R)
        (circleAnchor s first blocks y) ∧
        boundaryStep (insertCircle s first blocks R) y = boundaryStep
            (withCircle e first rest ci s R) (circleAnchor s first blocks y) ∧
        boundaryStep (withCircle e first rest ci s R) (circleAnchor s first blocks y) ∉ blocks.map
            Prod.fst) ∨
      (circleAnchor s first blocks (boundaryStep (insertCircle s first blocks R) y) = circleAnchor
          s first blocks y ∧
        ∃ p q, CellItem.edge p q ∈ R ∧ (nextSlot (insertCircle s first blocks R) y = p ∨ nextSlot
            (insertCircle s first blocks R) y = q)) := by
  obtain ⟨x', hx', hyx⟩ := CellItem.mem_itemSlots.1 hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
  rw [word_modifyWord_flatMap] at hyx
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hyx
  obtain ⟨z, hz, hwz⟩ := List.mem_flatMap.1 hw
  have follow : nextSlot (insertCircle s first blocks R) w.1 = nextSlot
      (withCircle e first rest ci s R) (circleAnchor s first blocks w.1) →
      circleAnchor s first blocks w.1 ∉ blocks.map Prod.fst →
      nextSlot (insertCircle s first blocks R) w.1 = nextSlot (withCircle e first rest ci s R)
          (circleAnchor s first blocks w.1) ∧
        boundaryStep (insertCircle s first blocks R) w.1 = boundaryStep
            (withCircle e first rest ci s R) (circleAnchor s first blocks w.1) ∧
        boundaryStep (withCircle e first rest ci s R) (circleAnchor s first blocks w.1) ∉
            blocks.map Prod.fst := fun hn hc =>
    ⟨hn, by rw [boundaryStep_apply, boundaryStep_apply, hn, oppositeEnd_insertCircle (e := e)
        (rest := rest) (ci := ci)],
      h.step_notMem_of_off hc⟩
  by_cases hzc : z.1 ∈ blocks.map Prod.fst
  · obtain ⟨P, B, Q, hb⟩ := exists_split_corner hzc
    have hmem : w.1 ∈ renameMark s first z.1 :: B.map Prod.fst := by
      rw [h.expandSlot_corner hb] at hwz
      simpa using List.mem_map_of_mem (f := Prod.fst) hwz
    obtain ⟨u, v, huv⟩ := List.append_of_mem hmem
    cases v with
    | cons b v =>
      obtain ⟨h₁, h₂⟩ := h.step_inner hx hz hb huv
      exact Or.inl (follow h₁ fun hc => h.disjoint _ hc h₂)
    | nil =>
      cases Q with
      | nil =>
        obtain ⟨h₁, h₂⟩ := h.step_last hx hz hb huv
        exact Or.inl (follow h₁ fun hc => h.disjoint _ hc h₂)
      | cons q Q =>
        obtain ⟨h₁, -, h₂, h₃⟩ := h.step_cross hx hz hb huv
        exact Or.inr ⟨by rw [h₁, h₂], h₃⟩
  · rw [expandSlot_of_notMem (s := s) (first := first) hzc, List.mem_singleton] at hwz
    subst hwz
    refine Or.inl (follow ?_ (by rwa [circleAnchor_of_notMem hzc]))
    rw [circleAnchor_of_notMem hzc,
      h.nextSlot_off (CellItem.mem_itemSlots.2 ⟨x, hx, List.mem_map_of_mem hz⟩) hzc]

/-- From every slot the boundary reaches the step of its anchor. -/
theorem sameCycle_step_anchor {y : ℕ} (hy : y ∈ itemSlots (insertCircle s first blocks R)) :
    (boundaryStep (insertCircle s first blocks R)).SameCycle y
        (boundaryStep (withCircle e first rest ci s R) (circleAnchor s first blocks y)) := by
  have one : ∀ a, nextSlot (insertCircle s first blocks R) a = nextSlot
      (withCircle e first rest ci s R) (circleAnchor s first blocks a) →
      (boundaryStep (insertCircle s first blocks R)).SameCycle a
          (boundaryStep (withCircle e first rest ci s R) (circleAnchor s first blocks a)) := by
    intro a ha
    have : boundaryStep (insertCircle s first blocks R) a = boundaryStep
        (withCircle e first rest ci s R) (circleAnchor s first blocks a) := by
      rw [boundaryStep_apply, boundaryStep_apply, ha, oppositeEnd_insertCircle (e := e)
          (rest := rest) (ci := ci)]
    rw [← this]
    exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
  have group : ∀ (Q P : List (ℕ × List (ℕ × Option L))) (x : ℕ) (B : List (ℕ × Option L)),
      blocks = P ++ (x, B) :: Q → ∀ a ∈ renameMark s first x :: B.map Prod.fst,
      (boundaryStep (insertCircle s first blocks R)).SameCycle a
          (boundaryStep (withCircle e first rest ci s R) (circleAnchor s first blocks a)) := by
    intro Q
    induction Q with
    | nil =>
      intro P x B hb a ha
      obtain ⟨i, hi, hiz⟩ := CellItem.mem_itemSlots.1 (h.corner_mem_others (x := x) (by simp [hb]))
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hiz
      obtain ⟨u, v, huv⟩ := List.append_of_mem ha
      cases v with
      | cons b v => exact one a (h.step_inner hi hz hb huv).1
      | nil => exact one a (h.step_last hi hz hb huv).1
    | cons q Q ih =>
      intro P x B hb a ha
      obtain ⟨i, hi, hiz⟩ := CellItem.mem_itemSlots.1 (h.corner_mem_others (x := x) (by simp [hb]))
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hiz
      obtain ⟨u, v, huv⟩ := List.append_of_mem ha
      cases v with
      | cons b v => exact one a (h.step_inner hi hz hb huv).1
      | nil =>
        obtain ⟨h₁, h₂, h₃, -⟩ := h.step_cross hi hz hb huv
        have := ih (P ++ [(z.1, B)]) q.1 q.2 (by simp [hb]) q.1 (by simp [h₂])
        rw [h₃] at this
        rw [← h₁] at this
        exact Equiv.Perm.sameCycle_apply_left.1 this
  obtain ⟨x', hx', hyx⟩ := CellItem.mem_itemSlots.1 hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
  rw [word_modifyWord_flatMap] at hyx
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hyx
  obtain ⟨z, hz, hwz⟩ := List.mem_flatMap.1 hw
  by_cases hzc : z.1 ∈ blocks.map Prod.fst
  · obtain ⟨P, B, Q, hb⟩ := exists_split_corner hzc
    refine group Q P z.1 B hb w.1 ?_
    rw [h.expandSlot_corner hb] at hwz
    simpa using List.mem_map_of_mem (f := Prod.fst) hwz
  · rw [expandSlot_of_notMem (s := s) (first := first) hzc, List.mem_singleton] at hwz
    subst hwz
    refine one _ ?_
    rw [circleAnchor_of_notMem hzc,
      h.nextSlot_off (CellItem.mem_itemSlots.2 ⟨x, hx, List.mem_map_of_mem hz⟩) hzc]

/-- Slots off the circle are slots after gluing. -/
theorem mem_of_off {a : ℕ} (ha : a ∈ itemSlots (withCircle e first rest ci s R))
    (hc : a ∉ blocks.map Prod.fst) :
    a ∈ itemSlots (insertCircle s first blocks R) :=
  h.mem_itemSlots_iff.2 ⟨ha, fun he => hc (he ▸ h.mark_mem)⟩

/-- Cycles of corners off the circle survive gluing. -/
theorem sameCycle_of_off {a b : ℕ} (ha : a ∈ itemSlots (withCircle e first rest ci s R))
    (hc : a ∉ blocks.map Prod.fst)
    (hab : (boundaryStep (withCircle e first rest ci s R)).SameCycle a b) :
    b ∉ blocks.map Prod.fst ∧ (boundaryStep (insertCircle s first blocks R)).SameCycle a b := by
  have fwd : ∀ v, v ∈ itemSlots (withCircle e first rest ci s R) → v ∉ blocks.map Prod.fst →
      (boundaryStep (insertCircle s first blocks R)).SameCycle v
          (boundaryStep (withCircle e first rest ci s R) v) := fun v hv hvc => by
    have := h.sameCycle_step_anchor (h.mem_of_off hv hvc)
    rwa [circleAnchor_of_notMem hvc] at this
  obtain ⟨n, hn⟩ := hab
  suffices key : ∀ n : ℤ, ((boundaryStep (withCircle e first rest ci s R)) ^ n) a ∈ itemSlots
      (withCircle e first rest ci s R) ∧
      ((boundaryStep (withCircle e first rest ci s R)) ^ n) a ∉ blocks.map Prod.fst ∧
      (boundaryStep (insertCircle s first blocks R)).SameCycle a
          (((boundaryStep (withCircle e first rest ci s R)) ^ n) a) by
    rw [← hn]; exact ⟨(key n).2.1, (key n).2.2⟩
  intro n
  induction n using Int.induction_on with
  | zero => exact ⟨ha, hc, Equiv.Perm.SameCycle.refl _ _⟩
  | succ k ih =>
    rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
    exact ⟨h.wellFormed.boundaryStep_mem ih.1, h.step_notMem_of_off ih.2.1,
      ih.2.2.trans (fwd _ ih.1 ih.2.1)⟩
  | pred k ih =>
    have hstep : boundaryStep (withCircle e first rest ci s R)
        (((boundaryStep (withCircle e first rest ci s R)) ^ (-(k : ℤ) - 1)) a) =
        ((boundaryStep (withCircle e first rest ci s R)) ^ (-(k : ℤ))) a := by
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add]
      congr 2
      ring
    set v := ((boundaryStep (withCircle e first rest ci s R)) ^ (-(k : ℤ) - 1)) a
    rw [← hstep] at ih
    have hv : v ∈ itemSlots (withCircle e first rest ci s R) := by
      by_contra hv
      exact hv ((h.wellFormed.boundaryStep_of_notMem hv) ▸ ih.1)
    have hvc : v ∉ blocks.map Prod.fst := fun hv' => ih.2.1 (h.circle.apply_mem hv')
    exact ⟨hv, hvc, ih.2.2.trans (fwd v hv hvc).symm⟩

/-- An edge is crossed without change of brane. -/
theorem brane_step_edge {p q y : ℕ} (hpq : CellItem.edge p q ∈ R)
    (hy : y ∈ itemSlots (insertCircle s first blocks R))
    (hn : nextSlot (insertCircle s first blocks R) y = p ∨ nextSlot (insertCircle s first blocks R)
        y = q) :
    braneAfter (insertCircle s first blocks R) (boundaryStep (insertCircle s first blocks R) y) =
        braneAfter (insertCircle s first blocks R) y := by
  have hG : CellItem.edge p q ∈ (withCircle e first rest ci s R) := List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hpq)
  obtain ⟨hp, hq⟩ := h.wellFormed.oppositeEnd_edge hG
  have hmem : ∀ a ∈ [p, q], a ∈ itemSlots (insertCircle s first blocks R) := fun a ha =>
    h.ends_perm.mem_iff.1 (List.mem_flatMap.2
      ⟨_, List.mem_map.2 ⟨_, hpq, rfl⟩, by rw [ends_modifyWord]; exact ha⟩)
  have hf : boundaryStep (insertCircle s first blocks R) y ∈ itemSlots
      (insertCircle s first blocks R) := by
    rw [boundaryStep_apply, oppositeEnd_insertCircle (e := e) (rest := rest) (ci := ci)]
    rcases hn with hn | hn <;> rw [hn]
    · rw [hp]; exact hmem q (by simp)
    · rw [hq]; exact hmem p (by simp)
  rw [h.brane_anchor hf, h.brane_anchor hy]
  rcases h.step_cases hy with ⟨h₁, h₂, h₃⟩ | ⟨h₁, -⟩
  · rw [h₂, circleAnchor_of_notMem h₃, boundaryStep_apply,
      ← braneBefore_nextSlot (withCircle e first rest ci s R) (circleAnchor s first blocks y)]
    obtain ⟨l₁, l₂⟩ := h.wellFormed.edge_labels p q hG
    rw [← h₁]
    rcases hn with hn | hn <;> rw [hn]
    · rw [hp, l₂]
    · rw [hq, l₁]
  · rw [h₁]

/-- A boundary other than `s` sits at no corner of the circle. -/
theorem notMem_of_single {x : CellItem L W CI OI OO} (hx : x ∈ R) {a : ℕ} (he : x.ends = [a]) :
    a ∉ blocks.map Prod.fst := by
  intro hc
  have hxG : x ∈ (withCircle e first rest ci s R) := List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hx)
  obtain ⟨P, Q, hC⟩ := List.append_of_mem hc
  rcases List.eq_nil_or_concat P with rfl | ⟨P', z, hP⟩
  · obtain ⟨C', hC'⟩ := h.circle.head
    rw [hC'] at hC
    obtain ⟨rfl, -⟩ := List.cons.inj hC
    have hn := h.wellFormed.nodup_ends
    simp only [List.map_cons, List.flatten_cons, CellItem.ends, List.nil_append,
      List.singleton_append, List.nodup_cons] at hn
    exact hn.1 (List.mem_flatten.2 ⟨x.ends, List.mem_map_of_mem hx, by simp [he]⟩)
  · rw [hP, List.concat_eq_append] at hC
    have hstep := h.circle.apply_next (P := P') (Q := Q) (x := z) (y := a) (by simpa using hC)
    obtain ⟨hm, hno⟩ := h.corner_spec (x := z) (by rw [hC]; simp)
    rcases (h.wellFormed.step_of_none hm hno).2 with ⟨p, q, hpq, hp⟩ | ⟨c, hc'⟩
    · obtain ⟨hpp, hqq⟩ := h.wellFormed.oppositeEnd_edge hpq
      have hmem : a ∈ [p, q] := by
        rw [← hstep, boundaryStep_apply]
        rcases hp with hp | hp <;> rw [hp] <;> simp [hpp, hqq]
      have := congrArg List.length (h.wellFormed.end_unique hpq hxG hmem (by simp [he]))
      rw [he] at this
      simp [CellItem.ends] at this
    · have hopp := h.wellFormed.oppositeEnd_eq_self hc' rfl
      rw [← boundaryStep_apply, hstep] at hopp
      rw [← hopp] at hc'
      have hs : s = a := h.wellFormed.closed_face_unique ci s (by simp) c a hc'
        (h.circle.sameCycle hc)
      have hn := h.wellFormed.nodup_ends
      simp only [List.map_cons, List.flatten_cons, CellItem.ends, List.nil_append,
        List.singleton_append, List.nodup_cons] at hn
      exact hn.1 (List.mem_flatten.2 ⟨x.ends, List.mem_map_of_mem hx, by simp [he, hs]⟩)

/-- Boundaries keep the branes on their two sides. -/
theorem brane_eq_of_ends {x : CellItem L W CI OI OO} (hx : x ∈ R) {a : ℕ} (he : x.ends = [a]) :
    braneBefore (insertCircle s first blocks R) a = braneBefore (withCircle e first rest ci s R) a
        ∧ braneAfter (insertCircle s first blocks R) a = braneAfter
            (withCircle e first rest ci s R) a := by
  have hxG : x ∈ (withCircle e first rest ci s R) := List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hx)
  have hc := h.notMem_of_single hx he
  have ha : a ∈ itemSlots (insertCircle s first blocks R) :=
    h.mem_of_off (h.wellFormed.end_mem_slots hxG (by simp [he])) hc
  refine ⟨?_, by rw [h.brane_anchor ha, circleAnchor_of_notMem hc]⟩
  obtain ⟨y, rfl⟩ := (nextSlot (insertCircle s first blocks R)).surjective a
  have hy : y ∈ itemSlots (insertCircle s first blocks R) := by
    by_contra hy
    exact hy (by rwa [CellItem.nextSlot_of_notMem hy] at ha)
  rw [braneBefore_nextSlot, h.brane_anchor hy]
  rcases h.step_cases hy with ⟨h₁, -, -⟩ | ⟨-, p, q, hpq, hp⟩
  · rw [h₁, braneBefore_nextSlot]
  · have hpqG : CellItem.edge p q ∈ (withCircle e first rest ci s R) := List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hpq)
    have := congrArg List.length (h.wellFormed.end_unique hpqG hxG
        (a := nextSlot (insertCircle s first blocks R) y)
      (by simpa [CellItem.ends] using hp) (by simp [he]))
    rw [he] at this
    simp [CellItem.ends] at this

/-- **Gluing an annulus along a circle keeps a list well formed.** -/
theorem isWellFormed : IsWellFormed (insertCircle s first blocks R) := by
  have hR : ∀ x ∈ R, x ∈ (withCircle e first rest ci s R) := fun x hx => List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hx)
  have lift : ∀ {y}, y ∈ (insertCircle s first blocks R) → ∃ x ∈ R,
      x.modifyWord (fun w => w.flatMap (expandSlot s first blocks)) = y :=
    fun hy => List.mem_map.1 hy
  have hne : ∀ w : List (ℕ × Option L), w ≠ [] → w.flatMap (expandSlot s first blocks) ≠ [] := by
    intro w hw
    cases w with
    | nil => exact absurd rfl hw
    | cons a w => simp [expandSlot]
  have fixed : ∀ a, a ∉ itemSlots (insertCircle s first blocks R) → boundaryStep
      (insertCircle s first blocks R) a = a := fun a ha => by
    rw [boundaryStep_apply, CellItem.nextSlot_of_notMem ha, CellItem.oppositeEnd_eq]
    exact prod_formPerm_apply_of_notMem fun hm =>
      ha (h.ends_perm.mem_iff.1 (by rwa [List.flatMap_def]))
  have proj : ∀ y, (boundaryStep (withCircle e first rest ci s R)).SameCycle
      (circleAnchor s first blocks y)
      (circleAnchor s first blocks (boundaryStep (insertCircle s first blocks R) y)) := fun y => by
    by_cases hy : y ∈ itemSlots (insertCircle s first blocks R)
    · rcases h.step_cases hy with ⟨-, h₂, h₃⟩ | ⟨h₁, -⟩
      · rw [h₂, circleAnchor_of_notMem h₃]
        exact Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)
      · rw [h₁]
    · rw [fixed y hy]
  have projCycle : ∀ a b, (boundaryStep (insertCircle s first blocks R)).SameCycle a b →
      (boundaryStep (withCircle e first rest ci s R)).SameCycle (circleAnchor s first blocks a)
        (circleAnchor s first blocks b) := by
    rintro a b ⟨n, rfl⟩
    induction n using Int.induction_on with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ k ih =>
      rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
      exact ih.trans (proj _)
    | pred k ih =>
      have := proj (((boundaryStep (insertCircle s first blocks R)) ^ (-(k : ℤ) - 1)) a)
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add, show 1 + (-(k : ℤ) - 1) = -(k : ℤ) by ring]
        at this
      exact ih.trans this.symm
  refine ⟨h.nodup_itemSlots, h.ends_perm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨x, hx, hxw⟩ := lift hw
    cases x <;> simp [CellItem.modifyWord] at hxw
    subst hxw
    exact hne _ (h.wellFormed.disc_ne_nil _ (hR _ hx))
  · intro c w hw
    obtain ⟨x, hx, hxw⟩ := lift hw
    cases x <;> simp [CellItem.modifyWord] at hxw
    obtain ⟨rfl, rfl⟩ := hxw
    exact hne _ (h.wellFormed.annulus_ne_nil _ _ (hR _ hx))
  · intro p q hpq
    obtain ⟨x, hx, hxw⟩ := lift hpq
    cases x <;> simp [CellItem.modifyWord] at hxw
    obtain ⟨hu₁, hu₂⟩ := hxw
    rw [hu₁, hu₂] at hx
    obtain ⟨hp, hq⟩ := h.wellFormed.oppositeEnd_edge (hR _ hx)
    have key : ∀ u v, (u = p ∨ u = q) → oppositeEnd (withCircle e first rest ci s R) u = v →
        braneAfter (insertCircle s first blocks R) v = braneBefore (insertCircle s first blocks R)
            u := by
      intro u v hu huv
      have hus : u ∈ itemSlots (insertCircle s first blocks R) := h.ends_perm.mem_iff.1
          (List.mem_flatMap.2
        ⟨_, hpq, by simpa [CellItem.ends] using hu⟩)
      obtain ⟨y, rfl⟩ := (nextSlot (insertCircle s first blocks R)).surjective u
      have hy : y ∈ itemSlots (insertCircle s first blocks R) := by
        by_contra hy
        exact hy (by rwa [CellItem.nextSlot_of_notMem hy] at hus)
      rw [braneBefore_nextSlot, ← h.brane_step_edge hx hy hu, boundaryStep_apply,
        oppositeEnd_insertCircle (e := e) (rest := rest) (ci := ci), huv]
    exact ⟨key q p (Or.inr rfl) hq, key p q (Or.inl rfl) hp⟩
  · intro o a ha
    obtain ⟨x, hx, hxw⟩ := lift ha
    cases x <;> simp [CellItem.modifyWord] at hxw
    obtain ⟨hu₁, hu₂⟩ := hxw
    rw [hu₁, hu₂] at hx
    obtain ⟨h₁, h₂⟩ := h.brane_eq_of_ends hx rfl
    rw [h₁, h₂]
    exact h.wellFormed.openIn_labels o a (hR _ hx)
  · intro o a ha
    obtain ⟨x, hx, hxw⟩ := lift ha
    cases x <;> simp [CellItem.modifyWord] at hxw
    obtain ⟨hu₁, hu₂⟩ := hxw
    rw [hu₁, hu₂] at hx
    obtain ⟨h₁, h₂⟩ := h.brane_eq_of_ends hx rfl
    rw [h₁, h₂]
    exact h.wellFormed.openOut_labels o a (hR _ hx)
  · intro c a ha
    obtain ⟨x, hx, hxw⟩ := lift ha
    cases x <;> simp [CellItem.modifyWord] at hxw
    obtain ⟨hu₁, hu₂⟩ := hxw
    rw [hu₁, hu₂] at hx
    obtain ⟨h₁, h₂⟩ := h.brane_eq_of_ends hx rfl
    rw [h₁, h₂]
    exact h.wellFormed.closedIn_labels c a (hR _ hx)
  · intro a ha hna
    rw [h.brane_anchor ha] at hna
    have hoff : circleAnchor s first blocks a ∈ itemSlots (withCircle e first rest ci s R) ∧
        circleAnchor s first blocks a ∉ blocks.map Prod.fst := by
      by_cases hc : a ∈ blocks.map Prod.fst
      · obtain ⟨P, B, Q, hb⟩ := exists_split_corner hc
        have hs := (h.mem_itemSlots_iff.1 ha).2
        have he := h.anchor_corner hb
        rw [renameMark_of_ne hs] at he
        rw [he]
        have hm : (lastPlaced first P).1 ∈ (first :: rest).map Prod.fst :=
          List.mem_map_of_mem (h.lastPlaced_mem P _ hb)
        exact ⟨by rw [itemSlots_before]; exact List.mem_append_left _ hm,
          fun hc' => h.disjoint _ hc' hm⟩
      · rw [circleAnchor_of_notMem hc]
        exact ⟨(h.mem_itemSlots_iff.1 ha).1, hc⟩
    obtain ⟨c, b, hb, hcyc⟩ := h.wellFormed.closed_face _ hoff.1 hna
    obtain ⟨hbc, -⟩ := h.sameCycle_of_off hoff.1 hoff.2 hcyc
    have hbR : CellItem.closedIn c b ∈ R := by
      rcases List.mem_cons.1 hb with hb | hb
      · cases hb
      · rcases List.mem_cons.1 hb with hb | hb
        · cases hb; exact absurd h.mark_mem hbc
        · exact hb
    refine ⟨c, b, List.mem_map.2 ⟨_, hbR, rfl⟩, (h.sameCycle_step_anchor ha).trans ?_⟩
    exact (h.sameCycle_of_off (h.wellFormed.boundaryStep_mem hoff.1)
      (h.step_notMem_of_off hoff.2) (Equiv.Perm.sameCycle_apply_left.2 hcyc)).2
  · intro c a ha c' b hb hab
    obtain ⟨x, hx, hxw⟩ := lift ha
    cases x <;> simp [CellItem.modifyWord] at hxw
    obtain ⟨hu₁, hu₂⟩ := hxw
    rw [hu₁, hu₂] at hx
    obtain ⟨x', hx', hxw'⟩ := lift hb
    cases x' <;> simp [CellItem.modifyWord] at hxw'
    obtain ⟨hv₁, hv₂⟩ := hxw'
    rw [hv₁, hv₂] at hx'
    have := projCycle _ _ hab
    rw [circleAnchor_of_notMem (h.notMem_of_single hx rfl), circleAnchor_of_notMem
        (h.notMem_of_single hx' rfl)]
      at this
    exact h.wellFormed.closed_face_unique c a (hR _ hx) c' b (hR _ hx') this

end IsCircleInsertion

end ChainFactorization
