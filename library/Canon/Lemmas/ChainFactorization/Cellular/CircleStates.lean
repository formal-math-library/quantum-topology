/-
Lists of items with circles still to be glued.
-/
import Canon.Lemmas.ChainFactorization.Cellular.CircleInsertion
import Canon.Lemmas.ChainFactorization.Cellular.ClosedGlueTerm
import Canon.Lemmas.ChainFactorization.Cellular.Fillings

/-!
# States of gluing

A circle of a list of items is given by the index of an annulus and the index of a closed incoming
boundary, and everything about it is read in the list itself.  Gluing it leaves in its place a
thin annulus carrying that boundary, so that neither the length of the list nor the place of an
item changes and the circles can be glued in any order.

* `ChainFactorization.glueCircle`: the lists got by gluing one circle.
* `ChainFactorization.HasCircle`: the circle is in the list.
* `ChainFactorization.HasCircle.isWellFormed_glued`: gluing keeps a list well formed.
* `ChainFactorization.HasCircle.hasRoom_glued`: room after gluing.
-/

universe u

namespace ChainFactorization

open CellItem

variable {L : Type u} {W CI OI OO : Type}

/-- Whether the slot `x` lies on a component with room. -/
def hasRoom (G : List (CellItem L W CI OI OO)) (x : ℕ) : Bool :=
  G.any fun y => y.isStable && y.word.any fun z => z.1 = x

/-- The corners along the circle of `s`. -/
def cornersOf (G : List (CellItem L W CI OI OO)) (s : ℕ) : List ℕ :=
  s :: ((List.range (itemSlots G).length).map fun k => (⇑(boundaryStep G))^[k + 1] s).takeWhile
    fun x => x != s

/-- In a list without repeated slots room at a slot is room on its component. -/
theorem hasRoom_of_mem {g : List (CellItem L W CI OI OO)} (hn : (itemSlots g).Nodup)
    {y : CellItem L W CI OI OO} (hy : y ∈ g) {x : ℕ} (hx : x ∈ y.word.map Prod.fst) :
    hasRoom g x = y.isStable := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
  by_cases hs : y.isStable = true
  · rw [hs, hasRoom, List.any_eq_true]
    exact ⟨y, hy, by simpa [hs] using ⟨_, hz⟩⟩
  · rw [Bool.not_eq_true] at hs
    rw [hs, hasRoom, List.any_eq_false]
    intro w hw hwz
    simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hwz
    obtain ⟨hws, v, hv, hvz⟩ := hwz
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hy
    have hdis : ∀ u ∈ A ++ B, z.1 ∉ u.word.map Prod.fst := fun u hu hzu => by
      rw [itemSlots_eq_flatten] at hn
      have hp : (((A ++ y :: B).map fun x => x.word.map Prod.fst).flatten).Perm
          (y.word.map Prod.fst ++ ((A ++ B).map fun x => x.word.map Prod.fst).flatten) :=
        (List.perm_middle.map _).flatten.trans (List.Perm.of_eq (by simp))
      exact (List.nodup_append.1 (hp.nodup_iff.1 hn)).2.2 z.1 (List.mem_map_of_mem hz) z.1
        (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨u, hu, rfl⟩, hzu⟩) rfl
    rcases List.mem_cons.1 ((List.perm_middle (l₁ := A) (l₂ := B) (a := y)).mem_iff.1 hw) with
      rfl | hw
    · simp [hs] at hws
    · exact hdis w hw (hvz ▸ List.mem_map_of_mem hv)

/-- A closed chain of distinct steps from `s` is the circle of `s`. -/
theorem isCircleList_of_isChain {f : Equiv.Perm ℕ} {s : ℕ} {C : List ℕ} (hn : (s :: C).Nodup)
    (h : List.IsChain (fun a b => f a = b) ((s :: C) ++ [s])) : IsCircleList f s (s :: C) := by
  refine ⟨⟨C, rfl⟩, hn, fun x hx => ?_⟩
  obtain ⟨P, Q, hPQ⟩ := List.append_of_mem hx
  rw [hPQ] at h hn
  cases Q with
  | cons y Q =>
    have e : P ++ x :: y :: Q ++ [s] = P ++ x :: y :: (Q ++ [s]) := by simp
    rw [e] at h
    rw [(List.isChain_cons_cons.1 (List.isChain_append.1 h).2.1).1, hPQ]
    exact (formPerm_eq_of_infix hn ⟨P, Q ++ (P ++ x :: y :: Q), by simp⟩).symm
  | nil =>
    have e : P ++ [x] ++ [s] = P ++ x :: [s] := by simp
    rw [e] at h
    rw [(List.isChain_cons_cons.1 (List.isChain_append.1 h).2.1).1, hPQ]
    refine (formPerm_eq_of_infix hn ⟨P, C, ?_⟩).symm
    conv_rhs => arg 2; rw [← hPQ]
    simp

namespace IsCircleList

variable {f : Equiv.Perm ℕ} {s : ℕ} {C : List ℕ}

/-- The entries of a circle are the iterates of the step. -/
theorem getElem_eq (h : IsCircleList f s C) (i : ℕ) (hi : i < C.length) : C[i] = f^[i] s := by
  induction i with
  | zero =>
    obtain ⟨C', rfl⟩ := h.head
    rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← ih (by omega), h.step _ (List.getElem_mem _),
      List.formPerm_apply_getElem _ h.nodup]
    congr 1
    rw [Nat.mod_eq_of_lt hi]

/-- There is one circle through a point. -/
theorem eq {C' : List ℕ} (h : IsCircleList f s C) (h' : IsCircleList f s C') : C = C' := by
  have key : ∀ {A B : List ℕ}, IsCircleList f s A → IsCircleList f s B → B.length ≤ A.length := by
    intro A B hA hB
    by_contra hlt
    have hpos : 0 < A.length := by
      obtain ⟨A', rfl⟩ := hA.head
      simp
    have hclose : f^[A.length] s = s := by
      have e := hA.step _ (List.getElem_mem (l := A) (n := A.length - 1) (by omega))
      rw [List.formPerm_apply_getElem _ hA.nodup, hA.getElem_eq (A.length - 1) (by omega),
        ← Function.iterate_succ_apply' f, show (A.length - 1).succ = A.length by omega] at e
      rw [e, hA.getElem_eq, Nat.sub_add_cancel hpos, Nat.mod_self]
      rfl
    have := (hB.nodup.getElem_inj_iff (i := A.length) (j := 0) (hi := by omega) (hj := by omega)).1
      (by rw [hB.getElem_eq, hB.getElem_eq, hclose]; rfl)
    omega
  refine List.ext_getElem (le_antisymm (key h' h) (key h h')) fun i hi hi' => ?_
  rw [h.getElem_eq, h'.getElem_eq]

/-- A step that agrees on the circle has the same circle. -/
theorem congr {g : Equiv.Perm ℕ} (h : IsCircleList f s C) (hg : ∀ x ∈ C, g x = f x) :
    IsCircleList g s C :=
  ⟨h.head, h.nodup, fun x hx => (hg x hx).trans (h.step x hx)⟩

end IsCircleList

variable [DecidableEq W] [DecidableEq CI]

/-- The word of the annulus with index `a`. -/
def wordAt (G : List (CellItem L W CI OI OO)) (a : W) : List (ℕ × Option L) :=
  ((G.find? fun x => decide (x.annulusIndex = some a)).map CellItem.word).getD []

/-- The slot of the closed incoming boundary with index `b`. -/
def slotAt (G : List (CellItem L W CI OI OO)) (b : CI) : ℕ :=
  ((G.filterMap CellItem.closedInIndex).lookup b).getD 0

/-- An item after the annulus `a` has been glued at `s` with the blocks `P`. -/
def glueItem (a : W) (s : ℕ) (first : ℕ × Option L) (P : List (ℕ × List (ℕ × Option L)))
    (x : CellItem L W CI OI OO) : CellItem L W CI OI OO :=
  if x.annulusIndex = some a then .annulus a [(s, none)]
  else x.modifyWord fun w => w.flatMap (expandSlot s first P)

/-- All lists got by gluing the circle `t`, a thin annulus staying in its place. -/
def glueCircle (t : W × CI) (G : List (CellItem L W CI OI OO)) :
    List (List (CellItem L W CI OI OO)) :=
  match wordAt G t.1 with
  | [] => []
  | first :: rest =>
    (fillings (hasRoom G) (cornersOf G (slotAt G t.2)) rest).map fun P =>
      G.map (glueItem t.1 (slotAt G t.2) first P)

/-- Whether an item is neither the annulus nor the boundary of the circle `t`. -/
def offCircle (t : W × CI) (x : CellItem L W CI OI OO) : Bool :=
  decide (x.annulusIndex ≠ some t.1) && decide (x.closedInIndex.map Prod.fst ≠ some t.2)

/-- A well formed list with one annulus and one closed incoming boundary of the circle `t`. -/
structure HasCircle (t : W × CI) (G : List (CellItem L W CI OI OO)) : Prop where
  wellFormed : IsWellFormed G
  perm : ∃ w s, G.Perm (.annulus t.1 w :: .closedIn t.2 s :: G.filter (offCircle t))

/-- The corners of the circle `t` avoid the annulus of `u`. -/
def CornersOff (t u : W × CI) (G : List (CellItem L W CI OI OO)) : Prop :=
  ∀ x ∈ cornersOf G (slotAt G t.2), x ∉ (wordAt G u.1).map Prod.fst

omit [DecidableEq W] [DecidableEq CI] in
/-- The corners are the circle through their first entry. -/
theorem isCircleList_cornersOf {G : List (CellItem L W CI OI OO)} (hG : IsWellFormed G) {s : ℕ}
    (hs : s ∈ itemSlots G) : IsCircleList (boundaryStep G) s (cornersOf G s) :=
  isCircleList_takeWhile hs fun _ ha => hG.boundaryStep_mem ha

omit [DecidableEq W] [DecidableEq CI] in
/-- A thin annulus with its boundary at a new slot keeps a list well formed, with the same steps
and branes. -/
theorem isWellFormed_cons_thin {g : List (CellItem L W CI OI OO)} (hg : IsWellFormed g) (a : W)
    (b : CI) {s : ℕ} (hs : s ∉ itemSlots g) :
    IsWellFormed (.annulus a [(s, none)] :: .closedIn b s :: g) ∧
      boundaryStep (.annulus a [(s, none)] :: .closedIn b s :: g) = boundaryStep g := by
  have hn : nextSlot (.annulus a [(s, none)] :: .closedIn b s :: g) = nextSlot g := by
    simp [nextSlot, CellItem.word]
  have ho : oppositeEnd (.annulus a [(s, none)] :: .closedIn b s :: g) = oppositeEnd g := by
    simp [oppositeEnd, CellItem.flip]
  have hstep : boundaryStep (.annulus a [(s, none)] :: .closedIn b s :: g) = boundaryStep g := by
    rw [boundaryStep, boundaryStep, hn, ho]
  have hlook : (g.flatMap CellItem.word).lookup s = none := List.lookup_eq_none_iff.2 fun p hp => by
    simp only [bne_iff_ne, ne_eq]
    exact fun he => hs (List.mem_map.2 ⟨p, hp, he.symm⟩)
  have hb : braneAfter (.annulus a [(s, none)] :: .closedIn b s :: g) = braneAfter g :=
    funext fun x => by
      by_cases hx : x = s
      · simp [braneAfter, CellItem.word, hx, hlook]
      · simp [braneAfter, CellItem.word, List.lookup_cons, beq_eq_false_iff_ne.2 hx]
  have hbb : braneBefore (.annulus a [(s, none)] :: .closedIn b s :: g) = braneBefore g :=
    funext fun x => by rw [braneBefore, braneBefore, hn, hb]
  have hslots : itemSlots (.annulus a [(s, none)] :: .closedIn b s :: g) = s :: itemSlots g := by
    simp [itemSlots, CellItem.word]
  have hfix : boundaryStep g s = s := hg.boundaryStep_of_notMem hs
  have hnone : braneAfter g s = none ∧ braneBefore g s = none := by
    refine ⟨by simp [braneAfter, hlook], ?_⟩
    have : (nextSlot g).symm s = s := by
      rw [Equiv.symm_apply_eq, nextSlot_of_notMem hs]
    simp [braneBefore, this, braneAfter, hlook]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hstep⟩
  · rw [hslots]; exact List.nodup_cons.2 ⟨hs, hg.nodup_slots⟩
  · rw [hslots]; simpa [CellItem.ends] using hg.ends_perm
  · exact fun w hw => hg.disc_ne_nil w (by simpa using hw)
  · intro c w hw
    rcases List.mem_cons.1 hw with hw | hw
    · cases hw; simp
    · exact hg.annulus_ne_nil c w (by simpa using hw)
  · rw [hb, hbb]; exact fun p q hm => hg.edge_labels p q (by simpa using hm)
  · rw [hb, hbb]; exact fun o p hm => hg.openIn_labels o p (by simpa using hm)
  · rw [hb, hbb]; exact fun o p hm => hg.openOut_labels o p (by simpa using hm)
  · rw [hb, hbb]
    intro c p hm
    simp only [List.mem_cons, reduceCtorEq, false_or] at hm
    rcases hm with hm | hm
    · cases hm; exact ⟨hnone.2, hnone.1⟩
    · exact hg.closedIn_labels c p hm
  · rw [hb, hstep, hslots]
    intro p hp hnp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨b, p, by simp, Equiv.Perm.SameCycle.refl _ _⟩
    · obtain ⟨c, q, hm, hc⟩ := hg.closed_face p hp hnp
      exact ⟨c, q, by simp [hm], hc⟩
  · rw [hstep]
    intro c p hm c' q hm' hc
    simp only [List.mem_cons, reduceCtorEq, false_or] at hm hm'
    rcases hm with hm | hm <;> rcases hm' with hm' | hm'
    · cases hm; cases hm'; rfl
    · cases hm
      exact absurd (hg.end_mem_slots hm' (by simp [CellItem.ends]))
        ((hc.eq_of_left hfix) ▸ hs)
    · cases hm'
      exact absurd (hg.end_mem_slots hm (by simp [CellItem.ends]))
        ((hc.eq_of_right hfix).symm ▸ hs)
    · exact hg.closed_face_unique c p hm c' q hm' hc

namespace HasCircle

variable {t : W × CI} {G : List (CellItem L W CI OI OO)} (h : HasCircle t G)
include h

/-- The circle has one annulus and one boundary. -/
theorem perm_wordAt :
    G.Perm (.annulus t.1 (wordAt G t.1) :: .closedIn t.2 (slotAt G t.2) ::
      G.filter (offCircle t)) := by
  obtain ⟨w, s, hp⟩ := h.perm
  have hw : wordAt G t.1 = w := by
    have hsome : (G.find? fun x => decide (x.annulusIndex = some t.1)).isSome :=
      List.find?_isSome.2 ⟨.annulus t.1 w, hp.mem_iff.2 List.mem_cons_self,
        by simp [CellItem.annulusIndex]⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hsome
    have hy2 := List.find?_some hy
    have hy1 := List.mem_of_find?_eq_some hy
    rw [hp.mem_iff] at hy1
    rcases List.mem_cons.1 hy1 with rfl | hy1
    · simp [wordAt, hy, CellItem.word]
    rcases List.mem_cons.1 hy1 with rfl | hy1
    · simp [CellItem.annulusIndex] at hy2
    · simp only [List.mem_filter, offCircle, Bool.and_eq_true, decide_eq_true_eq] at hy1 hy2
      exact absurd hy2 hy1.2.1
  have hs : slotAt G t.2 = s := by
    have hsome : ((G.filterMap CellItem.closedInIndex).lookup t.2).isSome := by
      rw [List.lookup_isSome_iff]
      exact ⟨(t.2, s), List.mem_filterMap.2
        ⟨.closedIn t.2 s, hp.mem_iff.2 (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩, by simp⟩
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hsome
    obtain ⟨l₁, l₂, he, -⟩ := List.lookup_eq_some_iff.1 hr
    have hm : (t.2, r) ∈ G.filterMap CellItem.closedInIndex := by simp [he]
    obtain ⟨y, hy1, hy2⟩ := List.mem_filterMap.1 hm
    rw [hp.mem_iff] at hy1
    rcases List.mem_cons.1 hy1 with rfl | hy1
    · simp [CellItem.closedInIndex] at hy2
    rcases List.mem_cons.1 hy1 with rfl | hy1
    · simp only [CellItem.closedInIndex, Option.some.injEq, Prod.mk.injEq, true_and] at hy2
      simp [slotAt, hr, hy2]
    · simp only [List.mem_filter, offCircle, Bool.and_eq_true, decide_eq_true_eq] at hy1
      exact absurd (by rw [hy2]; rfl) hy1.2.2
  rwa [hw, hs]

theorem annulus_mem : CellItem.annulus t.1 (wordAt G t.1) ∈ G :=
  h.perm_wordAt.mem_iff.2 List.mem_cons_self

theorem closedIn_mem : CellItem.closedIn t.2 (slotAt G t.2) ∈ G :=
  h.perm_wordAt.mem_iff.2 (List.mem_cons_of_mem _ List.mem_cons_self)

/-- An item is the annulus, the boundary or off the circle. -/
theorem cases_mem {x : CellItem L W CI OI OO} (hx : x ∈ G) :
    x = .annulus t.1 (wordAt G t.1) ∨ x = .closedIn t.2 (slotAt G t.2) ∨
      offCircle t x = true := by
  have := h.perm_wordAt.mem_iff.1 hx
  simp only [List.mem_cons, List.mem_filter] at this
  tauto

theorem slot_mem : slotAt G t.2 ∈ itemSlots G :=
  h.wellFormed.end_mem_slots h.closedIn_mem (by simp [CellItem.ends])

/-- The corners of the circle. -/
theorem circle :
    IsCircleList (boundaryStep G) (slotAt G t.2) (cornersOf G (slotAt G t.2)) :=
  isCircleList_cornersOf h.wellFormed h.slot_mem

theorem exists_word : ∃ first rest, wordAt G t.1 = first :: rest :=
  List.exists_cons_of_ne_nil (h.wellFormed.annulus_ne_nil _ _ h.annulus_mem)

/-- Only the annulus of the circle meets its word. -/
theorem notMem_word {x : CellItem L W CI OI OO} (hx : x ∈ G) (ha : x.annulusIndex ≠ some t.1)
    {z : ℕ × Option L} (hz : z ∈ x.word) : z.1 ∉ (wordAt G t.1).map Prod.fst := by
  rcases h.cases_mem hx with rfl | rfl | hx'
  · exact absurd rfl ha
  · simp [CellItem.word] at hz
  · have hn := h.wellFormed.nodup_slots
    rw [itemSlots, ((h.perm_wordAt.flatMap_right CellItem.word).map Prod.fst).nodup_iff] at hn
    simp only [List.flatMap_cons, CellItem.word, List.nil_append, List.map_append,
      List.nodup_append] at hn
    exact fun hm => hn.2.2 z.1 hm z.1
      (List.mem_map_of_mem (List.mem_flatMap.2 ⟨x, List.mem_filter.2 ⟨hx, hx'⟩, hz⟩)) rfl

omit h in
/-- Different circles have disjoint corners. -/
theorem corners_disjoint {u : W × CI} (ht : HasCircle t G) (hu : HasCircle u G) (hne : t.2 ≠ u.2)
    {x : ℕ} (hx : x ∈ cornersOf G (slotAt G t.2)) : x ∉ cornersOf G (slotAt G u.2) := fun hx' => by
  have he : slotAt G t.2 = slotAt G u.2 := ht.wellFormed.closed_face_unique _ _ ht.closedIn_mem
    _ _ hu.closedIn_mem ((ht.circle.sameCycle hx).trans (hu.circle.sameCycle hx').symm)
  obtain ⟨A, B, hAB⟩ := List.append_of_mem ht.closedIn_mem
  have hu' : CellItem.closedIn u.2 (slotAt G u.2) ∈ A ++ B := by
    have hG : ∀ z, z ∈ G → z ∈ CellItem.closedIn t.2 (slotAt G t.2) :: (A ++ B) := fun z hz => by
      rw [hAB] at hz
      exact List.perm_middle.mem_iff.1 hz
    have := hG _ hu.closedIn_mem
    refine (List.mem_cons.1 this).resolve_left fun e => ?_
    simp only [CellItem.closedIn.injEq] at e
    exact hne e.1.symm
  have hn := ht.wellFormed.ends_perm.nodup_iff.2 ht.wellFormed.nodup_slots
  rw [hAB, ((List.perm_middle (l₁ := A) (l₂ := B)).flatMap_right _).nodup_iff] at hn
  simp only [List.flatMap_cons, CellItem.ends, List.singleton_append, List.nodup_cons] at hn
  exact hn.1 (List.mem_flatMap.2 ⟨_, hu', by simp [CellItem.ends, he]⟩)

section Glued

variable {first : ℕ × Option L} {rest : List (ℕ × Option L)}
  (hw : wordAt G t.1 = first :: rest) (hoff : CornersOff t t G)
  {P : List (ℕ × List (ℕ × Option L))}
  (hP : P ∈ fillings (hasRoom G) (cornersOf G (slotAt G t.2)) rest)
include hw hoff hP

/-- A filling of the corners is an insertion along the circle. -/
theorem insertion :
    IsCircleInsertion t.1 first rest t.2 (slotAt G t.2) (G.filter (offCircle t)) P := by
  obtain ⟨hk, hf, -⟩ := mem_fillings.1 hP
  have hp := h.perm_wordAt
  rw [hw] at hp
  refine ⟨h.wellFormed.perm hp, ?_, hf, ?_⟩
  · obtain ⟨hn, ho, -⟩ := h.wellFormed.perm_data hp
    have e : boundaryStep (CellItem.annulus t.1 (first :: rest) ::
        CellItem.closedIn t.2 (slotAt G t.2) :: G.filter (offCircle t)) = boundaryStep G := by
      rw [boundaryStep, boundaryStep, hn, ho]
    rw [hk, e]
    exact h.circle
  · rw [hk, ← hw]
    exact hoff

omit hw hoff hP in
/-- Up to order the glued list is the insertion and a thin annulus. -/
theorem glued_perm :
    (G.map (glueItem t.1 (slotAt G t.2) first P)).Perm
      (.annulus t.1 [(slotAt G t.2, none)] :: .closedIn t.2 (slotAt G t.2) ::
        insertCircle (slotAt G t.2) first P (G.filter (offCircle t))) := by
  refine (h.perm_wordAt.map _).trans (List.Perm.of_eq ?_)
  simp only [List.map_cons, glueItem, CellItem.annulusIndex, if_pos, reduceCtorEq, if_false,
    CellItem.modifyWord, insertCircle]
  refine congrArg (fun l => _ :: _ :: l) (List.map_congr_left fun x hx => ?_)
  simp only [List.mem_filter, offCircle, Bool.and_eq_true, decide_eq_true_eq] at hx
  rw [glueItem, if_neg hx.2.1]

/-- The marked slot is none of the slots after insertion. -/
theorem slot_notMem_insertCircle :
    slotAt G t.2 ∉ itemSlots (insertCircle (slotAt G t.2) first P (G.filter (offCircle t))) :=
  fun hm => ((h.insertion hw hoff hP).mem_itemSlots_iff.1 hm).2 rfl

/-- **Gluing keeps a list well formed.** -/
theorem isWellFormed_glued : IsWellFormed (G.map (glueItem t.1 (slotAt G t.2) first P)) :=
  (isWellFormed_cons_thin (h.insertion hw hoff hP).isWellFormed t.1 t.2
    (h.slot_notMem_insertCircle hw hoff hP)).1.perm (h.glued_perm).symm

/-- The boundary steps after gluing are those of the insertion. -/
theorem boundaryStep_glued : boundaryStep (G.map (glueItem t.1 (slotAt G t.2) first P)) =
    boundaryStep (insertCircle (slotAt G t.2) first P (G.filter (offCircle t))) := by
  obtain ⟨hwf, hs⟩ := isWellFormed_cons_thin (h.insertion hw hoff hP).isWellFormed t.1 t.2
    (h.slot_notMem_insertCircle hw hoff hP)
  obtain ⟨hn, ho, -⟩ := hwf.perm_data (h.glued_perm).symm
  rw [← hs, boundaryStep, boundaryStep, hn, ho]

/-- A slot off the circle and off its annulus keeps its boundary step. -/
theorem boundaryStep_glued_off {x : ℕ} (hx : x ∈ itemSlots G)
    (hc : x ∉ cornersOf G (slotAt G t.2)) (hx' : x ∉ (first :: rest).map Prod.fst) :
    boundaryStep (G.map (glueItem t.1 (slotAt G t.2) first P)) x = boundaryStep G x := by
  have hi := h.insertion hw hoff hP
  have hp := h.perm_wordAt
  rw [hw] at hp
  obtain ⟨hn, ho, -⟩ := h.wellFormed.perm_data hp
  have hxR : x ∈ itemSlots (G.filter (offCircle t)) := by
    have := ((hp.flatMap_right CellItem.word).map Prod.fst).mem_iff.1 hx
    simp only [List.flatMap_cons, CellItem.word, List.map_append, List.mem_append, List.map_nil,
      List.not_mem_nil, false_or] at this
    exact this.resolve_left hx'
  rw [h.boundaryStep_glued hw hoff hP, boundaryStep_apply, boundaryStep_apply,
    hi.nextSlot_off hxR (by rw [(mem_fillings.1 hP).1]; exact hc), hn,
    IsCircleInsertion.oppositeEnd_insertCircle (e := t.1) (rest := rest) (ci := t.2), ho]

/-- Another circle stays, its word widened along the glued one. -/
theorem hasCircle_glued {u : W × CI} (hu : HasCircle u G) (hne : u.1 ≠ t.1) :
    HasCircle u (G.map (glueItem t.1 (slotAt G t.2) first P)) ∧
      wordAt (G.map (glueItem t.1 (slotAt G t.2) first P)) u.1 =
        (wordAt G u.1).flatMap (expandSlot (slotAt G t.2) first P) ∧
      slotAt (G.map (glueItem t.1 (slotAt G t.2) first P)) u.2 = slotAt G u.2 := by
  set G' := G.map (glueItem t.1 (slotAt G t.2) first P) with hG'
  have hoff' : ∀ x : CellItem L W CI OI OO,
      offCircle u (glueItem t.1 (slotAt G t.2) first P x) = offCircle u x := fun x => by
    unfold glueItem offCircle
    split
    · next hx => cases x <;> simp_all [CellItem.annulusIndex, CellItem.closedInIndex]
    · cases x <;> simp [CellItem.annulusIndex, CellItem.closedInIndex, CellItem.modifyWord]
  have hp : G'.Perm (.annulus u.1 ((wordAt G u.1).flatMap (expandSlot (slotAt G t.2) first P)) ::
      .closedIn u.2 (slotAt G u.2) :: G'.filter (offCircle u)) := by
    refine (hu.perm_wordAt.map _).trans (List.Perm.of_eq ?_)
    rw [hG', List.filter_map, List.map_cons, List.map_cons,
      show offCircle u ∘ glueItem t.1 (slotAt G t.2) first P = offCircle u from funext hoff']
    simp [glueItem, CellItem.annulusIndex, CellItem.modifyWord, hne]
  have hc : HasCircle u G' := ⟨h.isWellFormed_glued hw hoff hP, _, _, hp⟩
  refine ⟨hc, ?_, ?_⟩
  · have h1 := hc.annulus_mem
    rw [hp.mem_iff] at h1
    simpa [List.mem_filter, offCircle, CellItem.annulusIndex] using h1
  · have h1 := hc.closedIn_mem
    rw [hp.mem_iff] at h1
    simpa [List.mem_filter, offCircle, CellItem.closedInIndex] using h1

/-- Another circle that avoids the glued one keeps its corners. -/
theorem cornersOf_glued {u : W × CI} (hu : HasCircle u G) (hne₁ : u.1 ≠ t.1) (hne₂ : u.2 ≠ t.2)
    (hav : CornersOff u t G) :
    cornersOf (G.map (glueItem t.1 (slotAt G t.2) first P)) (slotAt G u.2) =
      cornersOf G (slotAt G u.2) := by
  obtain ⟨hc, -, hs⟩ := h.hasCircle_glued hw hoff hP hu hne₁
  have h1 := hc.circle
  rw [hs] at h1
  refine h1.eq (hu.circle.congr fun x hx => ?_)
  refine h.boundaryStep_glued_off hw hoff hP ?_ (hu.corners_disjoint h hne₂ hx) (hw ▸ hav x hx)
  by_contra hn
  have hfix := hu.wellFormed.boundaryStep_of_notMem hn
  have hcyc : (boundaryStep G).SameCycle (slotAt G u.2) x := hu.circle.sameCycle hx
  exact hn (hcyc.eq_of_right hfix ▸ hu.slot_mem)

/-- Every slot after gluing has the room of the slot it comes from. -/
theorem hasRoom_glued {y : CellItem L W CI OI OO} (hy : y ∈ G) (ha : y.annulusIndex ≠ some t.1)
    {z : ℕ × Option L} (hz : z ∈ y.word) {x : ℕ}
    (hx : x ∈ (expandSlot (slotAt G t.2) first P z).map Prod.fst) :
    hasRoom (G.map (glueItem t.1 (slotAt G t.2) first P)) x = hasRoom G z.1 := by
  have hi := h.insertion hw hoff hP
  have hmem : (y.modifyWord fun w => w.flatMap (expandSlot (slotAt G t.2) first P)) ∈
      G.map (glueItem t.1 (slotAt G t.2) first P) :=
    List.mem_map.2 ⟨y, hy, if_neg ha⟩
  have hx' : x ∈ (y.modifyWord fun w => w.flatMap (expandSlot (slotAt G t.2) first P)).word.map
      Prod.fst := by
    rw [word_modifyWord_flatMap, List.map_flatMap]
    exact List.mem_flatMap.2 ⟨z, hz, hx⟩
  rw [hasRoom_of_mem (h.isWellFormed_glued hw hoff hP).nodup_slots hmem hx',
    hasRoom_of_mem h.wellFormed.nodup_slots hy (List.mem_map_of_mem hz)]
  have hlen : y.isStable = false →
      (y.word.flatMap (expandSlot (slotAt G t.2) first P)).length = y.word.length := by
    intro hst
    have hnil : ∀ v ∈ y.word, blockAt P v.1 = [] := fun v hv => by
      by_cases hc : v.1 ∈ P.map Prod.fst
      · obtain ⟨A, B, Q, hb⟩ := IsCircleInsertion.exists_split_corner hc
        rw [hi.blockAt_corner hb]
        refine (mem_fillings.1 hP).2.2 (v.1, B) (by simp [hb]) ?_
        rw [hasRoom_of_mem h.wellFormed.nodup_slots hy (List.mem_map_of_mem hv), hst]
      · exact IsCircleInsertion.blockAt_of_notMem hc
    revert hnil
    generalize y.word = w
    intro hnil
    induction w with
    | nil => rfl
    | cons v w ih =>
      rw [List.flatMap_cons, List.length_append, ih fun u hu => hnil u (List.mem_cons_of_mem _ hu),
        List.length_cons, expandSlot, hnil v List.mem_cons_self]
      simp [Nat.add_comm]
  cases y with
  | disc w =>
    by_cases hlw : 3 ≤ w.length
    · have : w.length ≤ (w.flatMap (expandSlot (slotAt G t.2) first P)).length := by
        clear hlen hmem hx' hz ha hy hlw
        induction w with
        | nil => simp
        | cons v w ih => simp [expandSlot]; omega
      simp only [CellItem.modifyWord, isStable, decide_eq_decide]
      exact iff_of_true (hlw.trans this) hlw
    · have := hlen (by simp [isStable, hlw])
      simp only [CellItem.word] at this
      simp [CellItem.modifyWord, isStable, this]
  | _ => rfl

end Glued

end HasCircle

end ChainFactorization
