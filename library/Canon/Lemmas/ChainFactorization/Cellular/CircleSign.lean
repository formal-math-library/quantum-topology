/-
The exponent of gluing a circle.
-/
import Canon.Lemmas.ChainFactorization.Cellular.CircleStates
import Canon.Lemmas.ChainFactorization.Cellular.GlueFactor
import Canon.Lemmas.ChainFactorization.Cellular.MarkerSign

/-!
# The exponent of gluing a circle is a difference of potentials

Gluing a circle moves the markers of its annulus to the corners, takes away the first one with the
line of the annulus and puts it in the place of the marked corner.  With the thin annulus left in
its place the exponent is one more than the change of `markerParity`, so several circles glued in
different orders with the same result have exponents of the same parity.

* `ChainFactorization.HasCircle.cast_exponent`: the exponent of gluing one circle.
* `ChainFactorization.markerParity_map_add`: renaming two arrangements of the same markers.
* `ChainFactorization.foldr_insertAfter_filter`, `foldr_insertAfter_add`: insertions in a shorter
  list, and from another exponent.
-/

universe u

namespace ChainFactorization

open CellItem

variable {L : Type u} {W CI OI OO : Type}

section Letters

private theorem two_zmod : (2 : ZMod 2) = 0 := rfl

/-- The markers of renamed letters. -/
@[simp] theorem markersOf_map (f : ℕ → ℕ) (X : List (ℕ ⊕ ℤ)) :
    markersOf (X.map (Sum.map f id)) = (markersOf X).map f := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    cases a with
    | inl a => exact congrArg (f a :: ·) ih
    | inr k => exact ih

/-- Renaming keeps the lines. -/
@[simp] theorem linesDegree_map (f : ℕ → ℕ) (X : List (ℕ ⊕ ℤ)) :
    linesDegree (X.map (Sum.map f id)) = linesDegree X := by
  induction X with
  | nil => rfl
  | cons a X ih => cases a <;> simp [linesDegree, ih]

/-- Renaming changes the parity through the order of the markers alone. -/
theorem markerParity_map_lines (f : ℕ → ℕ) (X : List (ℕ ⊕ ℤ)) :
    markerParity (X.map (Sum.map f id)) + markerParity X =
      markerParity (((markersOf X).map f).map Sum.inl) +
        markerParity ((markersOf X).map Sum.inl) := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    have hm : (X.map (Sum.map f id)).filterMap Sum.getLeft? =
        (X.filterMap Sum.getLeft?).map f := markersOf_map f X
    cases a with
    | inl a =>
      have e := markersOf_map_inl (X.filterMap Sum.getLeft?)
      have e' := markersOf_map_inl ((X.filterMap Sum.getLeft?).map f)
      simp only [markersOf] at ih e e'
      simp only [List.map_cons, Sum.map_inl, markerParity, markersOf, List.filterMap_cons,
        Sum.getLeft?, hm, e, e']
      linear_combination ih
    | inr k =>
      simp only [markersOf] at ih
      simp only [List.map_cons, Sum.map_inr, id_eq, markerParity, markersOf, List.filterMap_cons,
        Sum.getLeft?, hm, List.length_map]
      linear_combination (norm := (ring_nf; simp [two_zmod])) ih

/-- An injective renaming changes the inversions by a number that depends on the markers alone. -/
theorem markerParity_map_inl_perm {f : ℕ → ℕ} (hf : Function.Injective f) {A B : List ℕ}
    (h : A.Perm B) :
    markerParity ((A.map f).map Sum.inl) + markerParity (A.map Sum.inl) =
      markerParity ((B.map f).map Sum.inl) + markerParity (B.map Sum.inl) := by
  induction h with
  | nil => rfl
  | cons a h ih =>
    simp only [List.map_cons, markerParity, markersOf_map_inl, (h.map f).countP_eq, h.countP_eq]
    linear_combination ih
  | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | swap a b l =>
    simp only [List.map_cons, markerParity, markersOf, List.filterMap_cons, Sum.getLeft?,
      List.countP_cons]
    rcases lt_trichotomy a b with h | rfl | h
    · rcases Nat.lt_or_gt_of_ne (hf.ne h.ne) with h' | h' <;>
        simp [h, h', h.not_gt, h'.not_gt] <;> (ring_nf; try simp [two_zmod])
    · rfl
    · rcases Nat.lt_or_gt_of_ne (hf.ne h.ne) with h' | h' <;>
        simp [h, h', h.not_gt, h'.not_gt] <;> (ring_nf; try simp [two_zmod])

/-- **Renaming two arrangements of the same markers** changes their parities alike. -/
theorem markerParity_map_add {f : ℕ → ℕ} (hf : Function.Injective f) {X Y : List (ℕ ⊕ ℤ)}
    (h : (markersOf X).Perm (markersOf Y)) :
    markerParity (X.map (Sum.map f id)) + markerParity (Y.map (Sum.map f id)) =
      markerParity X + markerParity Y := by
  linear_combination (norm := (ring_nf; simp [two_zmod])) markerParity_map_lines f X +
    markerParity_map_lines f Y + markerParity_map_inl_perm hf h

/-- Renaming one of the markers, wherever it stands. -/
theorem markerParity_map_rename {X : List (ℕ ⊕ ℤ)} {s m : ℕ} (hn : (markersOf X).Nodup)
    (hs : s ∈ markersOf X) (hm : m ∉ markersOf X) :
    ∃ N, (markersOf X).Perm (s :: N) ∧
      ((markersOf X).map fun x => if x = s then m else x).Perm (m :: N) ∧ s ∉ N ∧ m ∉ N ∧
      markerParity (X.map (Sum.map (fun x => if x = s then m else x) id)) =
        markerParity X + (countBelow m N + countBelow s N) := by
  obtain ⟨x, hx, hxs⟩ := List.mem_filterMap.1 hs
  cases x with
  | inr k => simp at hxs
  | inl x =>
    obtain rfl : x = s := by simpa using hxs
    obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
    have hmk : markersOf (A ++ Sum.inl x :: B) = markersOf A ++ x :: markersOf B := by
      simp [markersOf]
    rw [hmk] at hn hm
    rw [List.nodup_middle, List.nodup_cons] at hn
    rw [List.perm_middle.mem_iff, List.mem_cons, not_or] at hm
    have hfix : ∀ {Y : List (ℕ ⊕ ℤ)}, (∀ y ∈ markersOf Y, y ≠ x) →
        Y.map (Sum.map (fun y => if y = x then m else y) id) = Y := fun {Y} hY => by
      refine (List.map_congr_left fun y hy => ?_).trans (List.map_id Y)
      cases y with
      | inr k => rfl
      | inl y => simp [hY y (List.mem_filterMap.2 ⟨_, hy, rfl⟩)]
    have hA : ∀ y ∈ markersOf A, y ≠ x := fun y hy e =>
      hn.1 (List.mem_append_left _ (e ▸ hy))
    have hB : ∀ y ∈ markersOf B, y ≠ x := fun y hy e =>
      hn.1 (List.mem_append_right _ (e ▸ hy))
    refine ⟨markersOf (A ++ B), ?_, ?_, by simpa using hn.1, by simpa using hm.2, ?_⟩
    · rw [hmk, markersOf_append]
      exact List.perm_middle
    · rw [hmk, List.map_append, List.map_cons, if_pos rfl, markersOf_append]
      refine (List.Perm.of_eq ?_).trans List.perm_middle
      exact congrArg₂ (fun u v => u ++ m :: v)
        ((List.map_congr_left fun y hy => if_neg (hA y hy)).trans (List.map_id _))
        ((List.map_congr_left fun y hy => if_neg (hB y hy)).trans (List.map_id _))
    · rw [List.map_append, List.map_cons, hfix hA, hfix hB, Sum.map_inl, if_pos rfl]
      exact markerParity_rename A B (by simpa using hn.1) (by simpa using hm.2)

/-- The markers of a list of items are its slots. -/
theorem markersOf_itemLetters_eq (d : ℤ) (g : List (CellItem L W CI OI OO)) :
    markersOf (itemLetters d g) = itemSlots g := by
  rw [markersOf_itemLetters, itemSlots, List.map_flatMap]

/-- The line of a stable component stays when its word grows. -/
theorem degree_sub_length (d : ℤ) {y : CellItem L W CI OI OO}
    {F : List (ℕ × Option L) → List (ℕ × Option L)} (h : y.isStable = true)
    (hle : y.word.length ≤ (F y.word).length) :
    (y.modifyWord F).degree d - ((F y.word).length : ℕ) = y.degree d - (y.word.length : ℕ) := by
  cases y <;> simp [isStable] at h <;>
    simp [CellItem.modifyWord, CellItem.word, CellItem.degree, cellDim, detCount] at hle ⊢
  omega

/-- The markers of a word carry no line. -/
theorem linesDegree_map_inl_fst (w : List (ℕ × Option L)) :
    linesDegree (w.map fun z => Sum.inl z.1) = 0 := by
  induction w <;> simp_all [linesDegree]

end Letters

section Insertions

variable (d : ℤ)

/-- The initial exponent is added to the exponent of a family of insertions. -/
theorem foldr_insertAfter_add (blocks : List (ℕ × List (ℕ × Option L))) (e : ℤ)
    (g : List (CellItem L W CI OI OO)) :
    blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2)) (e, g) =
      (e + (blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
          (0, g)).1,
        (blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
          (0, g)).2) := by
  induction blocks with
  | nil => simp
  | cons b blocks ih => simp [List.foldr_cons, ih, add_assoc]

/-- An insertion beside items of degree zero without its slot. -/
theorem insertAfter_filter {p : CellItem L W CI OI OO → Bool}
    (hp : ∀ (y : CellItem L W CI OI OO) F, p (y.modifyWord F) = p y) {x : ℕ}
    (B : List (ℕ × Option L)) {g : List (CellItem L W CI OI OO)}
    (hg : ∀ y ∈ g, p y = false → y.degree d = 0 ∧ x ∉ y.word.map Prod.fst) :
    insertAfter d x B (g.filter p) =
        ((insertAfter d x B g).1, (insertAfter d x B g).2.filter p) ∧
      ∀ y ∈ (insertAfter d x B g).2, p y = false → y ∈ g := by
  induction g with
  | nil => exact ⟨rfl, fun y hy => by simp [insertAfter] at hy⟩
  | cons y g ih =>
    obtain ⟨e, hm⟩ := ih fun z hz => hg z (List.mem_cons_of_mem _ hz)
    by_cases hy : p y = true
    · rw [List.filter_cons_of_pos hy]
      by_cases hx : x ∈ y.word.map Prod.fst
      · obtain ⟨a, l, c, hw, ha⟩ := exists_split hx
        rw [insertAfter_cons_split d B g hw ha, insertAfter_cons_split d B _ hw ha]
        refine ⟨by rw [List.filter_cons_of_pos (by rw [hp, hy])], fun z hz hzp => ?_⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · rw [hp, hy] at hzp; cases hzp
        · exact List.mem_cons_of_mem _ hz
      · rw [insertAfter_cons_of_notMem d B g hx, insertAfter_cons_of_notMem d B _ hx, e]
        refine ⟨by rw [List.filter_cons_of_pos hy], fun z hz hzp => ?_⟩
        rcases List.mem_cons.1 hz with rfl | hz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hm z hz hzp)
    · rw [Bool.not_eq_true] at hy
      obtain ⟨hd, hx⟩ := hg y List.mem_cons_self hy
      rw [List.filter_cons_of_neg (by simp [hy]), e, insertAfter_cons_of_notMem d B g hx]
      refine ⟨by simp [hd, hy], fun z hz hzp => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hm z hz hzp)

/-- A family of insertions beside items of degree zero without its slots. -/
theorem foldr_insertAfter_filter {p : CellItem L W CI OI OO → Bool}
    (hp : ∀ (y : CellItem L W CI OI OO) F, p (y.modifyWord F) = p y)
    (blocks : List (ℕ × List (ℕ × Option L))) (e : ℤ) {g : List (CellItem L W CI OI OO)}
    (hg : ∀ y ∈ g, p y = false →
      y.degree d = 0 ∧ ∀ x ∈ blocks.map Prod.fst, x ∉ y.word.map Prod.fst) :
    blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
          (e, g.filter p) =
        ((blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
          (e, g)).1,
        (blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
          (e, g)).2.filter p) ∧
      ∀ y ∈ (blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
          (e, g)).2, p y = false → y ∈ g := by
  induction blocks with
  | nil => exact ⟨rfl, fun y hy _ => hy⟩
  | cons b blocks ih =>
    obtain ⟨e₁, hm⟩ := ih fun y hy hyp => ⟨(hg y hy hyp).1, fun x hx =>
      (hg y hy hyp).2 x (List.mem_cons_of_mem _ hx)⟩
    obtain ⟨e₂, hm₂⟩ := insertAfter_filter d hp b.2 (x := b.1) fun y hy hyp =>
      ⟨(hg y (hm y hy hyp) hyp).1, (hg y (hm y hy hyp) hyp).2 b.1 List.mem_cons_self⟩
    simp only [List.foldr_cons, e₁, e₂]
    exact ⟨trivial, fun y hy hyp => hm y (hm₂ y hy hyp) hyp⟩

/-- **The exponent of a family of insertions** is the change of the parity from all blocks in
front to the blocks in their places. -/
theorem cast_foldr_insertAfter (blocks : List (ℕ × List (ℕ × Option L)))
    {g : List (CellItem L W CI OI OO)} (hb : ∀ b ∈ blocks, b.2 = [] ∨ IsStableSlot g b.1)
    (hn : ((blocks.flatMap Prod.snd).map Prod.fst ++ itemSlots g).Nodup) :
    ((blocks.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
        (0, g)).1 : ZMod 2) =
      markerParity (((blocks.flatMap Prod.snd).map fun z => Sum.inl z.1) ++ itemLetters d g) +
        markerParity (itemLetters d (blocks.foldr
          (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2)) (0, g)).2) := by
  induction blocks with
  | nil =>
    simp only [List.foldr_nil, List.flatMap_nil, List.map_nil, List.nil_append, Int.cast_zero,
      CharTwo.add_self_eq_zero]
  | cons b blocks ih =>
    have hb' := fun c hc => hb c (List.mem_cons_of_mem _ hc)
    rw [List.flatMap_cons, List.map_append, List.append_assoc, List.nodup_append] at hn
    have ih := ih hb' hn.2.1
    rcases hb b List.mem_cons_self with h0 | h0
    · simpa [h0, insertAfter_nil] using ih
    · have hst := (degree_foldr_insertAfter d blocks 0 hb').2 _ h0
      have hperm := slots_foldr_insertAfter d blocks 0 hb'
      have hg : itemSlots g = g.flatMap fun y => y.word.map Prod.fst := by
        rw [itemSlots, List.map_flatMap]
      rw [← hg] at hperm
      have e := cast_insertAfter_fst d b.2 hst fun z hz hm =>
        hn.2.2 z.1 (List.mem_map_of_mem hz) z.1 (hperm.mem_iff.1 hm) rfl
      have e' := markerParity_append_perm (b.2.map fun z => (Sum.inl z.1 : ℕ ⊕ ℤ))
        (P := ((blocks.flatMap Prod.snd).map fun z => Sum.inl z.1) ++ itemLetters d g)
        (Q := itemLetters d (blocks.foldr
          (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2)) (0, g)).2)
        (by
          rw [markersOf_append, markersOf_itemLetters, markersOf_itemLetters, ← hg]
          refine (List.Perm.of_eq ?_).trans hperm.symm
          rw [show ((blocks.flatMap Prod.snd).map fun z => (Sum.inl z.1 : ℕ ⊕ ℤ)) =
            ((blocks.flatMap Prod.snd).map Prod.fst).map Sum.inl by simp, markersOf_map_inl])
      simp only [List.foldr_cons, Int.cast_add, List.flatMap_cons, List.map_append,
        List.append_assoc, e, ih]
      linear_combination (norm := (ring_nf; simp [two_zmod])) e'

end Insertions

namespace HasCircle

variable [DecidableEq W] [DecidableEq CI] {t : W × CI} {G : List (CellItem L W CI OI OO)}
  (h : HasCircle t G) {first : ℕ × Option L} {rest : List (ℕ × Option L)}
  (hw : wordAt G t.1 = first :: rest) (hoff : CornersOff t t G)
  {P : List (ℕ × List (ℕ × Option L))}
  (hP : P ∈ fillings (hasRoom G) (cornersOf G (slotAt G t.2)) rest)
  {pre post : List (CellItem L W CI OI OO)}
  (hG : G = pre ++ .annulus t.1 (first :: rest) :: post)

include h hw hoff hP hG in
/-- **The exponent of gluing a circle** is one more than the change of `markerParity`. -/
theorem cast_exponent (d : ℤ) :
    ((((rest.length : ℤ) * ((pre.map (CellItem.degree d)).sum + 1) +
      (P.foldr (fun b acc => let r := insertAfter d b.1 b.2 acc.2; (acc.1 + r.1, r.2))
        (0, pre ++ post)).1 : ℤ)) : ZMod 2) =
      markerParity (itemLetters d G) +
        markerParity (itemLetters d (G.map (glueItem t.1 (slotAt G t.2) first P))) + 1 := by
  classical
  set s := slotAt G t.2 with hs
  obtain ⟨hk, hf, hroom⟩ := mem_fillings.1 hP
  have hi := h.insertion hw hoff hP
  have hslots : itemSlots G =
      itemSlots pre ++ (first.1 :: rest.map Prod.fst ++ itemSlots post) := by
    rw [hG]
    simp [itemSlots, CellItem.word]
  have hnd := h.wellFormed.nodup_slots
  have hn : ((first.1 :: rest.map Prod.fst) ++ itemSlots (pre ++ post)).Nodup := by
    refine (List.Perm.nodup_iff ?_).1 hnd
    rw [hslots, show itemSlots (pre ++ post) = itemSlots pre ++ itemSlots post by simp [itemSlots],
      ← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  obtain ⟨hfr, hn₂⟩ : first.1 ∉ rest.map Prod.fst ++ itemSlots (pre ++ post) ∧
      (rest.map Prod.fst ++ itemSlots (pre ++ post)).Nodup := List.nodup_cons.1 hn
  have hsfirst : s ≠ first.1 := fun e => hi.disjoint s hi.mark_mem (by rw [e]; simp)
  have hsrest : s ∉ rest.map Prod.fst := fun e =>
    hi.disjoint s hi.mark_mem (by simp only [List.map_cons, List.mem_cons]; exact .inr e)
  have hne : ∀ y ∈ pre ++ post, y.annulusIndex ≠ some t.1 := fun y hy ha => by
    have hyG : y ∈ G := by
      rw [hG]
      exact List.perm_middle.mem_iff.2 (List.mem_cons_of_mem _ hy)
    rcases h.cases_mem hyG with rfl | rfl | hy'
    · rw [hw] at hy
      refine hfr (List.mem_append_right _ (mem_itemSlots.2 ⟨_, hy, ?_⟩))
      simp [CellItem.word]
    · simp [CellItem.annulusIndex] at ha
    · simp [offCircle, ha] at hy'
  have hmem : ∀ y ∈ pre ++ post, y ∈ G := fun y hy => by
    rw [hG]
    exact List.perm_middle.mem_iff.2 (List.mem_cons_of_mem _ hy)
  have hkey : ∀ x ∈ P.map Prod.fst, x ∈ itemSlots (pre ++ post) := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := mem_itemSlots.1 (hi.corner_mem_others hx)
    obtain ⟨hy, hyo⟩ := List.mem_filter.1 hy
    rw [hG, List.perm_middle.mem_iff, List.mem_cons] at hy
    refine mem_itemSlots.2 ⟨y, hy.resolve_left fun e => ?_, hxy⟩
    simp [e, offCircle, CellItem.annulusIndex] at hyo
  have hstab : ∀ b ∈ P, b.2 = [] ∨ IsStableSlot (pre ++ post) b.1 := fun b hb => by
    by_cases hr : hasRoom G b.1 = true
    · refine .inr ⟨?_, fun y hy hyb => ?_⟩
      · obtain ⟨y, hy, hyb⟩ := mem_itemSlots.1 (hkey b.1 (List.mem_map_of_mem hb))
        exact ⟨y, hy, hyb⟩
      · rw [← hasRoom_of_mem hnd (hmem y hy) hyb, hr]
    · exact .inl (hroom b hb (by simpa using hr))
  -- the exponent up to the list with the blocks in their places
  have e₁ := cast_foldr_insertAfter d P hstab (by rw [hf]; exact hn₂)
  have hslotsP := slots_foldr_insertAfter d P 0 hstab
  rw [hf] at e₁ hslotsP
  have hsnd := foldr_insertAfter_snd d P 0
    (hk ▸ h.circle.nodup) (fun x hx => by
      rw [hf]
      exact fun e => hi.disjoint x hx (List.mem_cons_of_mem _ e))
    (List.nodup_append.1 hn₂).2.1
  rw [hsnd] at e₁ hslotsP
  set blk : CellItem L W CI OI OO → CellItem L W CI OI OO :=
    CellItem.modifyWord fun w => w.flatMap fun z => z :: blockAt P z.1 with hblk
  set ρ : ℕ → ℕ := fun x => if x = s then first.1 else x with hρ
  have hblock : ∀ y ∈ pre ++ post, y.isStable = false → blk y = y := fun y hy hst => by
    refine y.modifyWord_eq_self ?_
    have : ∀ z ∈ y.word, blockAt P z.1 = [] := fun z hz => by
      unfold blockAt
      cases hl : P.lookup z.1 with
      | none => rfl
      | some B =>
        obtain ⟨l₁, l₂, hb, -⟩ := List.lookup_eq_some_iff.1 hl
        rcases hstab (z.1, B) (by simp [hb]) with h0 | h0
        · simpa using h0
        · have := h0.2 y hy (List.mem_map_of_mem hz)
          rw [hst] at this
          cases this
    conv_rhs => rw [← List.flatMap_singleton' y.word]
    rw [List.flatMap_def, List.flatMap_def]
    exact congrArg List.flatten (List.map_congr_left fun z hz => by rw [this z hz])
  have hexp : ∀ y ∈ pre ++ post, (glueItem t.1 s first P y).letters d =
      ((blk y).letters d).map (Sum.map ρ id) := fun y hy => by
    rw [glueItem, if_neg (hne y hy)]
    have hdeg : (y.modifyWord fun w => w.flatMap (expandSlot s first P)).degree d =
        (blk y).degree d := by
      cases y <;>
        simp [hblk, CellItem.modifyWord, CellItem.degree, cellDim, detCount, expandSlot]
    have hlen : (y.modifyWord fun w => w.flatMap (expandSlot s first P)).word.length =
        (blk y).word.length := by
      simp [hblk, word_modifyWord_flatMap, expandSlot]
    rw [CellItem.letters, CellItem.letters, hdeg, hlen, List.map_append, List.map_cons,
      List.map_nil, Sum.map_inr, id_eq, List.map_map]
    refine congrArg (· ++ _) ?_
    rw [hblk, word_modifyWord_flatMap, word_modifyWord_flatMap, List.map_flatMap,
      List.map_flatMap]
    refine congrArg (fun F => y.word.flatMap F) (funext fun z => ?_)
    simp only [expandSlot, List.map_cons, Function.comp_apply, Sum.map_inl]
    refine congrArg₂ List.cons (congrArg Sum.inl (hi.cornerRelabel_fst z))
      (List.map_congr_left fun a ha => ?_)
    have har : a.1 ∈ rest.map Prod.fst :=
      List.mem_map_of_mem (hf ▸ mem_flatMap_of_mem_blockAt ha)
    simp only [hρ, Function.comp_apply, Sum.map_inl]
    rw [if_neg fun e : a.1 = s => hsrest (e ▸ har)]
  have hlines : ∀ g : List (CellItem L W CI OI OO), (∀ y ∈ g, y ∈ pre ++ post) →
      linesDegree (itemLetters d (g.map blk)) = linesDegree (itemLetters d g) := by
    intro g hg
    induction g with
    | nil => rfl
    | cons y g ih =>
      have hy : linesDegree ((blk y).letters d) = linesDegree (y.letters d) := by
        by_cases hst : y.isStable = true
        · have hge : y.word.length ≤
              (y.word.flatMap fun z => z :: blockAt P z.1).length := by
            generalize y.word = w
            induction w with
            | nil => simp
            | cons z w ih => simp; omega
          have e := degree_sub_length d (F := fun w => w.flatMap fun z => z :: blockAt P z.1)
            hst hge
          simp only [CellItem.letters, linesDegree_append, linesDegree_map_inl_fst, linesDegree,
            hblk, word_modifyWord_flatMap, e]
        · rw [hblock y (hg y List.mem_cons_self) (by simpa using hst)]
      simp only [itemLetters, List.map_cons, List.flatMap_cons, linesDegree_append] at ih ⊢
      rw [hy, ih fun z hz => hg z (List.mem_cons_of_mem _ hz)]
  have hglued : ∀ g : List (CellItem L W CI OI OO), (∀ y ∈ g, y ∈ pre ++ post) →
      itemLetters d (g.map (glueItem t.1 s first P)) =
        (itemLetters d (g.map blk)).map (Sum.map ρ id) := fun g hg => by
    rw [itemLetters, itemLetters, List.flatMap_map, List.flatMap_map, List.map_flatMap,
      List.flatMap_def, List.flatMap_def]
    exact congrArg List.flatten (List.map_congr_left fun y hy => hexp y (hg y hy))
  set A := itemLetters d (pre.map blk) with hA
  set B := itemLetters d (post.map blk) with hB
  have hAB : itemLetters d ((pre ++ post).map blk) = A ++ B := by
    simp [hA, hB, itemLetters]
  rw [hAB] at e₁
  have hmAB : (markersOf (A ++ B)).Perm (rest.map Prod.fst ++ itemSlots (pre ++ post)) := by
    rw [← hAB, markersOf_itemLetters, itemSlots, List.map_flatMap]
    exact hslotsP
  obtain ⟨N, hN, hN', hsN, hfN, hren⟩ := markerParity_map_rename (m := first.1)
    (hmAB.nodup_iff.2 hn₂)
    (hmAB.mem_iff.2 (List.mem_append_right _ (hkey s (hk ▸ h.circle.self_mem))))
    (fun e => hfr (hmAB.mem_iff.1 e))
  rw [List.map_append] at hren
  -- the list before and the list after
  have hLG : itemLetters d G = itemLetters d pre ++ Sum.inl first.1 ::
      ((rest.map Prod.fst).map Sum.inl ++ Sum.inr (-1) :: itemLetters d post) := by
    rw [hG]
    simp [itemLetters, CellItem.letters, CellItem.word, CellItem.degree, cellDim, detCount]
  have hLG' : itemLetters d (G.map (glueItem t.1 s first P)) = A.map (Sum.map ρ id) ++
      Sum.inl s :: Sum.inr (-1) :: B.map (Sum.map ρ id) := by
    rw [hA, hB, ← hglued pre fun y hy => List.mem_append_left _ hy,
      ← hglued post fun y hy => List.mem_append_right _ hy, hG]
    simp [itemLetters, CellItem.letters, CellItem.word, CellItem.degree, cellDim, detCount,
      glueItem, CellItem.annulusIndex]
  have e₂ := markerParity_move [] (itemLetters d pre ++ [Sum.inl first.1])
    (Sum.inr (-1) :: itemLetters d post) (B := rest.map Prod.fst) fun m hm hm' => by
      simp only [markersOf_append, markersOf_itemLetters_eq, List.mem_append] at hm'
      rcases hm' with hm' | hm'
      · exact (List.nodup_append.1 hn₂).2.2 m hm m (by simp [itemSlots] at hm' ⊢; exact .inl hm')
          rfl
      · simp [markersOf] at hm'
        exact hfr (hm' ▸ List.mem_append_left _ hm)
  have e₃ := markerParity_remove ((rest.map Prod.fst).map Sum.inl ++ itemLetters d pre)
    (itemLetters d post) (m := first.1) (k := -1) (by decide)
    fun hm => hfr (List.mem_append_right _ (by
      rw [markersOf_itemLetters_eq] at hm
      simp [itemSlots] at hm ⊢
      tauto))
  have e₄ := markerParity_remove (A.map (Sum.map ρ id)) (B.map (Sum.map ρ id)) (m := s) (k := -1)
    (by decide) fun hm => by
      rw [markersOf_map, List.mem_map] at hm
      obtain ⟨x, -, hx⟩ := hm
      simp only [hρ] at hx
      split_ifs at hx with hxs
      · exact hsfirst hx.symm
      · exact hxs hx
  have hdeg : ((pre.map (CellItem.degree d)).sum : ZMod 2) =
      (markersOf (itemLetters d pre)).length + linesDegree (itemLetters d pre) :=
    (degree_itemLetters d pre).symm
  have hN0 : (rest.map Prod.fst ++ itemSlots (pre ++ post)).Perm (s :: N) := hmAB.symm.trans hN
  have hca : countAbove first.1 (markersOf ((rest.map Prod.fst).map Sum.inl ++
        itemLetters d pre ++ itemLetters d post)) =
      countAbove first.1 [s] + countAbove first.1 N := by
    rw [← countAbove_append, List.singleton_append]
    refine countAbove_perm (List.Perm.trans (List.Perm.of_eq ?_) hN0)
    rw [markersOf_append, markersOf_append, markersOf_map_inl, markersOf_itemLetters_eq,
      markersOf_itemLetters_eq]
    simp [itemSlots]
  have hca' : countAbove s (markersOf (A.map (Sum.map ρ id) ++ B.map (Sum.map ρ id))) =
      countAbove s [first.1] + countAbove s N := by
    rw [← countAbove_append, List.singleton_append, ← List.map_append, markersOf_map]
    exact countAbove_perm hN'
  have hb₁ := countBelow_add_countAbove hsN
  have hb₂ := countBelow_add_countAbove hfN
  have hone : countAbove first.1 [s] + countAbove s [first.1] = (1 : ZMod 2) := by
    rcases Nat.lt_or_gt_of_ne hsfirst with hlt | hlt <;>
      simp [countAbove, hlt, hlt.not_gt]
  have hlinesA : linesDegree (A.map (Sum.map ρ id)) = linesDegree (itemLetters d pre) := by
    rw [linesDegree_map, hA, hlines pre fun y hy => List.mem_append_left _ hy]
  rw [hLG, hLG']
  simp only [List.nil_append, List.append_assoc, List.cons_append, markersOf_append,
    linesDegree_append, linesDegree_map_inl, markersOf_map_inl, List.length_append,
    List.length_map] at e₂ e₃ e₄ hca hca' ⊢
  simp only [show markersOf [(Sum.inl first.1 : ℕ ⊕ ℤ)] = [first.1] from rfl, linesDegree,
    List.length_cons, List.length_nil] at e₂
  rw [show itemLetters d (pre ++ post) = itemLetters d pre ++ itemLetters d post by
    simp [itemLetters]] at e₁
  rw [hlinesA] at e₄
  rw [show ((rest.map fun z => (Sum.inl z.1 : ℕ ⊕ ℤ))) = (rest.map Prod.fst).map Sum.inl by
    simp] at e₁
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, hdeg, e₁] at e₂ ⊢
  simp only [hρ] at e₄ hca' ⊢
  linear_combination (norm := (ring_nf; simp [two_zmod]; ring_nf; simp [two_zmod]))
    e₂ + e₃ + e₄ + hren + hca + hca' + hb₁ + hb₂ + hone

end HasCircle

end ChainFactorization
