import Canon.Bridge.Proofs.Diagram.ClosureNumbering
import Canon.Bridge.Proofs.Diagram.SlicedTrace
import Canon.Bridge.Proofs.Hopf.UniversalInvariant
import Canon.Lemmas.Diagram.BottomLinkingSymm
import Canon.Other.Proofs.Lemmas.Knot.BottomTangleCrossings
import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm

/-!
# The components of a bottom tangle word as colours of its slices

Every point of a line of a bottom tangle word lies on one component. The slices of the word with
each strand coloured by its component give a colouring of the bottom tangle diagram of the word,
and the crossing numbers of the colours form the linking matrix of the word.

## Main definitions

* `Diagram.Sliced.componentOf T m e`: the component on which the directed entrance `e` lies.
* `Diagram.Sliced.componentDir T m`: the component and the direction of the strand at a point.

## Main results

* `Diagram.Sliced.IsBottomTangle.isPath_colouredSlices`: the coloured slices colour the diagram.
* `Diagram.Sliced.IsBottomTangle.labelCrossings_colouredSlices`: their crossing numbers form the
  linking matrix.
* `Diagram.Sliced.IsBottomTangle.hasZeroLinkingMatrix_toDiagram`: zero linking matrix of a word
  gives zero linking matrix of its diagram.
-/

noncomputable section

namespace Diagram

namespace Sliced

open Canon Canon.SlicedTangle Canon.BottomTangleDiagram

variable {T : List (List Elementary)} {m : ℕ} {P : Piece}

/-- The entrances on the component of the closure that starts at the right end point `2 i + 1`. -/
def componentEnds (T : List (List Elementary)) (m : ℕ) (i : Fin m) : List (ℕ × Bool × ℕ) :=
  orbit (closure T m) (T.length - 1, false, 2 * i.1 + 1)

open Classical in
/-- The component on which an entrance lies; `0` for entrances on none. -/
def componentOf (T : List (List Elementary)) (m : ℕ) [NeZero m] (e : ℕ × Bool × ℕ) : Fin m :=
  if h : ∃ i, e ∈ componentEnds T m i then h.choose else 0

/-- The component and the direction of the strand at a point of a line. -/
def componentDir (T : List (List Elementary)) (m : ℕ) [NeZero m] (pt : ℕ × ℕ) : TangleEnd (Fin m) :=
  (componentOf T m (pointEnt T m pt), lineUp T m pt.1 pt.2)

/-- The slices of a word with the strands coloured by the components. -/
def colouredSlices (T : List (List Elementary)) (m : ℕ) [NeZero m] :
    List (Slice (Fin m) (NoCoupon (Fin m))) :=
  toSlices (componentDir T m) (wordPieces 0 T)

/-- The recoloured slices of a piece are its slices for the recoloured directions. -/
theorem Piece.map_colourStrands_slices {κ κ' : Type*} (f : κ → κ') (dir : ℕ × ℕ → TangleEnd κ)
    (P : Piece) : (P.slices dir).map (Slice.colourStrands f) =
      P.slices fun pt => (f (dir pt).1, (dir pt).2) := by
  obtain ⟨j, l, e, r⟩ := P
  cases e <;>
    simp [Piece.slices, Piece.gen, Slice.colourStrands, Generator.colourStrands,
      Function.comp_def, Prod.map]

/-- Neighbouring pairs along a line whose points have the colours and directions of `pairEnds`. -/
theorem map_range_eq_pairEnds {κ : Type*} :
    ∀ {n : ℕ} (c : Fin n → κ) (f : ℕ → TangleEnd κ),
      (∀ i : Fin n, f (2 * i.1) = (c i, false) ∧ f (2 * i.1 + 1) = (c i, true)) →
      (List.range (2 * n)).map f = pairEnds c
  | 0, _, _, _ => rfl
  | n + 1, c, f, h => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, List.range_succ_eq_map, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map]
    obtain ⟨h₀, h₁⟩ := h 0
    rw [show Function.comp f (Nat.succ ∘ Nat.succ) = fun q => f (q + 2) from rfl,
      map_range_eq_pairEnds (fun i => c i.succ) (fun q => f (q + 2)) fun i => by
        simpa [Nat.mul_add, add_assoc] using h i.succ]
    simp only [Fin.val_zero, Nat.mul_zero, Nat.zero_add] at h₀ h₁
    rw [h₀, pairEnds]
    exact congrArg (_ :: · :: _) h₁

/-- Every forward entrance lies on a component. -/
theorem exists_mem_componentEnds {e : ℕ × Bool × ℕ} (he : e ∈ forwardEnds T m) :
    ∃ i, e ∈ componentEnds T m i := by
  obtain ⟨g, hg, heg⟩ := List.mem_flatMap.1 he
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
  exact ⟨⟨j, List.mem_range.1 hj⟩, heg⟩

namespace IsBottomTangle

variable [NeZero m] (hT : IsBottomTangle T m)

include hT

/-- An entrance lies on the component it lies on. -/
theorem componentOf_eq {i : Fin m} {e : ℕ × Bool × ℕ} (he : e ∈ componentEnds T m i) :
    componentOf T m e = i := by
  have h : ∃ i, e ∈ componentEnds T m i := ⟨i, he⟩
  rw [componentOf, dif_pos h]
  by_contra hne
  have hb := hT.forward_basePoints
  have hmem : ∀ j : Fin m, (T.length - 1, false, 2 * j.1 + 1) ∈
      (List.range m).map fun j => (T.length - 1, false, 2 * j + 1) := fun j =>
    List.mem_map.2 ⟨j.1, List.mem_range.2 j.2, rfl⟩
  exact (hb.2.2.2.1 _ (hmem h.choose) _ (hmem i) fun e' => hne (Fin.ext (by simpa using e'))).1
    (Hennings.mem_orbit_of_common hb.1 (hb.isEnd (hmem _)) (hb.isEnd (hmem _)) h.choose_spec he)

/-- The walk stays on its component. -/
theorem componentOf_next {e : ℕ × Bool × ℕ} (he : e ∈ forwardEnds T m) (hrow : e.1 < T.length) :
    componentOf T m (next T e) = componentOf T m e := by
  obtain ⟨i, hi⟩ := exists_mem_componentEnds he
  rw [hT.componentOf_eq hi]
  refine hT.componentOf_eq ?_
  rw [← next_closure_of_lt T m hrow]
  have hb := hT.forward_basePoints
  have hg : (T.length - 1, false, 2 * i.1 + 1) ∈
      (List.range m).map fun j => (T.length - 1, false, 2 * j + 1) :=
    List.mem_map.2 ⟨i.1, List.mem_range.2 i.2, rfl⟩
  obtain ⟨-, -, -, hclose, hself⟩ := (hb.isEnd hg).orbit_closed hb.1
  obtain ⟨a, ha, hae⟩ := List.mem_iff_getElem.1 hi
  subst hae
  unfold componentEnds at ha hi ⊢
  by_cases ha' : a + 1 < (orbit (Sliced.closure T m) (T.length - 1, false, 2 * i.1 + 1)).length
  · exact (List.isChain_iff_getElem.1 (isChain_orbit _ _) a ha').symm ▸ List.getElem_mem ha'
  · rw [List.getLast?_eq_getElem?,
      show (orbit (Sliced.closure T m) (T.length - 1, false, 2 * i.1 + 1)).length - 1 = a by omega,
      List.getElem?_eq_getElem ha, Option.map_some, Option.some.injEq] at hclose
    rwa [hclose]

omit [NeZero m] in
/-- A strand that enters a piece does so at a forward end. -/
theorem endOf_mem_forwardEnds (hP : P.Mem T) {side : Bool} {loc : ℕ}
    (hl : loc < P.kind.ends side) (hd : (pointDir T m (P.pointOf side loc)).2 = !side) :
    P.endOf side loc ∈ forwardEnds T m := by
  refine (hT.mem_forwardEnds_iff (r := P.row) (side := side) (hP.isEnd hl)).2 ?_
  cases side <;>
    simpa [pointDir, Piece.pointOf, Piece.upperPoint, Piece.lowerPoint] using hd

/-- The two ends of a strand of a piece lie on one component. -/
theorem componentDir_through (hP : P.Mem T) {side : Bool} {loc : ℕ} (hl : loc < P.kind.ends side) :
    (componentDir T m (P.pointOf (P.kind.through (side, loc)).1 (P.kind.through (side, loc)).2)).1 =
      (componentDir T m (P.pointOf side loc)).1 := by
  have key : ∀ s l, l < P.kind.ends s → (pointDir T m (P.pointOf s l)).2 = !s →
      componentOf T m
        (pointEnt T m (P.pointOf (P.kind.through (s, l)).1 (P.kind.through (s, l)).2)) =
        componentOf T m (pointEnt T m (P.pointOf s l)) := by
    intro s l hl hd
    obtain ⟨-, -, h⟩ := hT.isSegment_through hP hl hd
    rw [← (show Sliced.next T (P.endOf s l) = _ from h), P.pointEnt_of_enters T m hd]
    exact hT.componentOf_next (hT.endOf_mem_forwardEnds hP hl hd) hP.row_lt
  by_cases hd : (pointDir T m (P.pointOf side loc)).2 = !side
  · exact key side loc hl hd
  · have hd' := hT.dir_through hP hl
    obtain ⟨hl', hback⟩ : (P.kind.through (side, loc)).2 <
          P.kind.ends (P.kind.through (side, loc)).1 ∧
        P.kind.through (P.kind.through (side, loc)) = (side, loc) := by
      obtain ⟨j, l, e, r⟩ := P
      cases e <;> cases side <;> simp [Elementary.ends, Elementary.through] at hl ⊢ <;> omega
    generalize hq : P.kind.through (side, loc) = q at hd' hl' hback
    obtain ⟨s', l'⟩ := q
    have := key s' l' hl' ?_
    · rw [hback] at this
      exact this.symm
    · simp only at hd'
      rw [hd']
      cases side <;> cases s' <;> simp at hd ⊢ <;> simp [hd]

/-- The coloured directions fit every piece. -/
theorem oriented_componentDir (hP : P.Mem T) : P.Oriented (componentDir T m) := by
  have key := fun side loc hl => hT.componentDir_through hP (side := side) (loc := loc) hl
  have hdir := hT.oriented hP
  obtain ⟨j, l, e, r⟩ := P
  cases e <;> simp only [Piece.Oriented, Prod.ext_iff, TangleEnd.flip] at hdir ⊢
  case id => exact ⟨(key false 0 Nat.one_pos).symm, hdir.2⟩
  case max => exact ⟨key false 0 Nat.two_pos, hdir.2⟩
  case min => exact ⟨key true 0 Nat.two_pos, hdir.2⟩
  all_goals
    exact ⟨⟨(key false 0 Nat.two_pos).symm, hdir.1.2⟩,
      ⟨(key false 1 Nat.one_lt_two).symm, hdir.2.2⟩⟩

/-- The colours at the bottom line. -/
theorem map_componentDir_bottom :
    (linePoints T.length (2 * m)).map (componentDir T m) =
      pairEnds (_root_.id : Fin m → Fin m) := by
  rw [linePoints, List.map_map]
  refine map_range_eq_pairEnds _ _ fun i => ?_
  obtain ⟨h₁, h₂⟩ := hT.lineUp_bottom i.2
  simp only [Function.comp_apply, componentDir, pointEnt, h₁, h₂, Bool.false_eq_true, if_false,
    if_true, Prod.mk.injEq, and_true, id_eq]
  have horb : componentEnds T m i = orbit T (T.length - 1, false, 2 * i.1 + 1) ++
      [(T.length, true, 2 * i.1)] := hT.orbit_closure_eq_append i.2
  refine ⟨hT.componentOf_eq (by simp [horb]), hT.componentOf_eq ?_⟩
  have hg : (T.length - 1, false, 2 * i.1 + 1) ∈
      (List.range m).map fun j => (T.length - 1, false, 2 * j + 1) :=
    List.mem_map.2 ⟨i.1, List.mem_range.2 i.2, rfl⟩
  exact ((hT.forward_basePoints.isEnd hg).orbit_closed hT.forward_basePoints.1).2.2.2.2

/-- The coloured slices lead from the coloured bottom line to the empty line. -/
theorem isPath_colouredSlices :
    IsPath (pairEnds (_root_.id : Fin m → Fin m)) (colouredSlices T m) [] := by
  have h := isPath_toSlices (isPieceChain_wordPieces T 0 (2 * m) 0 hT.1) (dir := componentDir T m)
    fun P hP => hT.oriented_componentDir (mem_of_mem_wordPieces hP)
  rw [Nat.zero_add, hT.map_componentDir_bottom] at h
  simpa [linePoints, colouredSlices] using h

/-- Forgetting the colours gives back the diagram of the word. -/
theorem map_colouredSlices :
    (colouredSlices T m).map (Slice.colourStrands fun _ => ()) =
      hT.toDiagram.diagram.slices := by
  show (toSlices (componentDir T m) _).map _ = toSlices (pointDir T m) _
  simp only [toSlices, List.map_flatMap, Piece.map_colourStrands_slices]
  rfl

omit hT in
/-- The crossing of a piece, counted for the components of its lower and its upper strand. -/
theorem labelCrossing_slices (P : Piece) (i j : Fin m) :
    labelCrossings (P.slices (componentDir T m)) (i, j) =
      if P.kind.isCross = true ∧
          (componentDir T m (P.lowerPoint (if P.kind = .crossPos then 1 else 0))).1 = i ∧
          (componentDir T m (P.lowerPoint (if P.kind = .crossPos then 0 else 1))).1 = j
        then crossingUnit (componentDir T m (P.lowerPoint 0)) (componentDir T m (P.lowerPoint 1))
          (P.kind == .crossPos)
        else 0 := by
  obtain ⟨r, l, e, r'⟩ := P
  cases e <;>
    simp [Piece.slices, Piece.gen, Slice.labelCrossing, Elementary.isCross, Finsupp.single_apply,
      Prod.ext_iff, show (Elementary.crossNeg == Elementary.crossPos) = false from rfl]

/-- Every strand of a crossing gives one bead of the component it lies on. -/
theorem exists_mem_beadSlots (hP : P.Mem T) (hk : P.kind.isCross = true) (second : Bool) :
    ∃ loc : ℕ, loc < 2 ∧ P.kind.over (false, loc) = second ∧
      ((componentDir T m (P.lowerPoint loc)).1.1, (Sum.inl (P.key, second, P.kind == .crossNeg,
          (componentDir T m (P.lowerPoint loc)).2) : Bead)) ∈
        Hopf.beadSlots (Hopf.tangleBeads T m) := by
  obtain ⟨loc, hloc, hover⟩ : ∃ loc < 2, P.kind.over (false, loc) = second := by
    revert hk
    cases P.kind <;> intro hk
    all_goals first
      | exact absurd hk (by decide)
      | (cases second <;> first
          | exact ⟨0, Nat.two_pos, rfl⟩
          | exact ⟨1, Nat.one_lt_two, rfl⟩)
  refine ⟨loc, hloc, hover, ?_⟩
  have hl : loc < P.kind.ends false := by
    revert hk; cases P.kind <;> simp [Elementary.isCross, Elementary.ends, hloc]
  -- the end at which the strand enters
  obtain ⟨side, a, ha, hd, harc, hover', hanti⟩ : ∃ side a, a < P.kind.ends side ∧
      (pointDir T m (P.pointOf side a)).2 = !side ∧
      componentOf T m (pointEnt T m (P.pointOf side a)) = (componentDir T m (P.lowerPoint loc)).1 ∧
      P.kind.over (side, a) = second ∧ (!side) = (componentDir T m (P.lowerPoint loc)).2 := by
    cases hb : (pointDir T m (P.lowerPoint loc)).2
    · refine ⟨true, 1 - loc, ?_, ?_, ?_, ?_, by simpa [pointDir, componentDir] using hb.symm⟩
      · revert hk; cases P.kind <;> simp [Elementary.isCross, Elementary.ends]
      · have h := hT.dir_through hP hl
        revert hk h
        cases P.kind <;>
          simp [Elementary.isCross, Elementary.through, Piece.pointOf, hb]
      · have h := hT.componentDir_through hP hl
        revert hk h
        cases P.kind <;>
          simp [Elementary.isCross, Elementary.through, Piece.pointOf, componentDir]
      · revert hk hover
        cases P.kind <;> simp [Elementary.isCross, Elementary.over] <;>
          obtain rfl | rfl : loc = 0 ∨ loc = 1 := by omega
        all_goals simp
    · exact ⟨false, loc, hl, by simpa [Piece.pointOf] using hb, rfl, hover,
        by simpa [pointDir, componentDir] using hb.symm⟩
  -- the component passes the entrance
  obtain ⟨i, hi⟩ := exists_mem_componentEnds (hT.endOf_mem_forwardEnds hP ha hd)
  rw [P.pointEnt_of_enters T m hd, hT.componentOf_eq hi] at harc
  rw [← harc]
  have hmem : P.endOf side a ∈ orbit T (T.length - 1, false, 2 * i.1 + 1) := by
    rw [show componentEnds T m i = _ from hT.orbit_closure_eq_append i.2] at hi
    rcases List.mem_append.1 hi with h | h
    · exact h
    · exact absurd (congrArg Prod.fst (List.mem_singleton.1 h)) (Nat.ne_of_lt hP.row_lt)
  refine List.mem_flatMap.2 ⟨((((orbit T (T.length - 1, false, 2 * i.1 + 1)).flatMap
    (Hopf.tangleBeadAt T)).reverse), i.1), ?_, List.mem_map.2 ⟨_, List.mem_reverse.2
      (List.mem_flatMap.2 ⟨_, hmem, ?_⟩), rfl⟩⟩
  · exact List.mk_mem_zipIdx_iff_getElem?.2 (by
      simp [Hopf.tangleBeads])
  · rw [← hanti, ← hover', Hopf.tangleBeadAt, hP.pieceAt_endOf ha]
    obtain ⟨r, l, e, r'⟩ := P
    cases e <;> simp [Elementary.isCross, Piece.endOf, Piece.key] at hk ⊢

omit [NeZero m] in
/-- A sum over all beads is a sum over the two strands of the crossings, for a summand that
vanishes off the crossings. -/
theorem sum_beadSlots (F : ℕ × Bead → ℤ) (hF : ∀ i b, F (i, Sum.inr b) = 0)
    (L : Piece → Bool → ℕ × Bead)
    (hL : ∀ P, P.Mem T → P.kind.isCross = true → ∀ s,
      L P s ∈ Hopf.beadSlots (Hopf.tangleBeads T m) ∧ Hopf.isLeg P.key s (L P s) = true) :
    ((Hopf.beadSlots (Hopf.tangleBeads T m)).map F).sum =
      (((wordPieces 0 T).filter fun P => P.kind.isCross).map fun P =>
        F (L P false) + F (L P true)).sum := by
  set slots := Hopf.beadSlots (Hopf.tangleBeads T m) with hslots
  set cs := (wordPieces 0 T).filter fun P => P.kind.isCross with hcs
  have hperm : List.Perm (slots.filter fun x => x.2.isLeft)
      (cs.flatMap fun P => [L P false, L P true]) := by
    have hkey : ∀ P ∈ cs, P.Mem T ∧ P.kind.isCross = true := fun P hP =>
      ⟨mem_of_mem_wordPieces (List.mem_filter.1 hP).1, (List.mem_filter.1 hP).2⟩
    have huniq : ∀ P ∈ cs, ∀ s, ∀ x ∈ slots, Hopf.isLeg P.key s x = true → x = L P s := by
      intro P hP s x hx hleg
      obtain ⟨h₁, h₂⟩ := hkey P hP
      obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hx
      obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 (hL P h₁ h₂ s).1
      obtain rfl := Hopf.eq_of_countP_eq_one (hT.hasLegs_tangleBeads h₁ h₂ s) ha hb hleg
        (hL P h₁ h₂ s).2
      exact Option.some.inj (ha.symm.trans hb)
    refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · refine List.pairwise_filter.2 (List.pairwise_iff_getElem.2 fun a b ha hb hab hxa _ he => ?_)
      rcases hx : slots[a] with ⟨i, ⟨c, s, inv, anti⟩ | z⟩
      · obtain ⟨P, hP, rfl, hk⟩ :=
          hT.exists_piece_of_mem_beadSlots (hx ▸ List.getElem_mem ha)
        have hcross : P.kind.isCross = true := by cases inv <;> simp [hk, Elementary.isCross]
        exact hab.ne (Hopf.eq_of_countP_eq_one
          (hT.hasLegs_tangleBeads (mem_of_mem_wordPieces hP) hcross s)
          (List.getElem?_eq_getElem ha) (List.getElem?_eq_getElem hb)
          (by simp [hx, Hopf.isLeg]) (by simp [← he, hx, Hopf.isLeg]))
      · simp [hx] at hxa
    · refine List.nodup_flatMap.2 ⟨fun P hP => ?_, ?_⟩
      · refine List.nodup_cons.2 ⟨?_, List.nodup_singleton _⟩
        intro h
        obtain ⟨h₁, h₂⟩ := hkey P hP
        have a := (hL P h₁ h₂ false).2
        have b := (hL P h₁ h₂ true).2
        rw [List.mem_singleton.1 h] at a
        revert a b
        rcases L P true with ⟨i, ⟨c, s, inv, anti⟩ | x⟩
        · cases s <;> simp [Hopf.isLeg]
        · simp [Hopf.isLeg]
      · have hnd : (cs.map Piece.key).Nodup :=
          (nodup_key_wordPieces T 0).sublist (List.filter_sublist.map _)
        refine (List.pairwise_map.1 hnd).imp_of_mem fun {P Q} hP hQ hne x hx hx' => ?_
        obtain ⟨s, rfl⟩ : ∃ s, L P s = x := by
          rcases List.mem_cons.1 hx with rfl | hx
          exacts [⟨false, rfl⟩, ⟨true, (List.mem_singleton.1 hx).symm⟩]
        obtain ⟨t, ht⟩ : ∃ t, L Q t = L P s := by
          rcases List.mem_cons.1 hx' with h | h
          exacts [⟨false, h.symm⟩, ⟨true, (List.mem_singleton.1 h).symm⟩]
        have a := (hL P (hkey P hP).1 (hkey P hP).2 s).2
        have b := (hL Q (hkey Q hQ).1 (hkey Q hQ).2 t).2
        rw [ht] at b
        revert a b
        rcases L P s with ⟨i, ⟨c, u, inv, anti⟩ | z⟩ <;> simp [Hopf.isLeg]
        exact fun h₁ _ h₂ => absurd (h₁.symm.trans h₂) hne
    · obtain ⟨hx, hleft⟩ := List.mem_filter.1 hx
      obtain ⟨i, ⟨c, s, inv, anti⟩ | b⟩ := x
      · obtain ⟨P, hP, rfl, hk⟩ := hT.exists_piece_of_mem_beadSlots hx
        have hPcs : P ∈ cs := List.mem_filter.2
          ⟨hP, by cases inv <;> simp [hk, Elementary.isCross]⟩
        refine List.mem_flatMap.2 ⟨P, hPcs, ?_⟩
        rw [huniq P hPcs s _ hx (by simp [Hopf.isLeg])]
        cases s <;> simp
      · simp at hleft
    · obtain ⟨P, hP, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨h₁, h₂⟩ := hkey P hP
      obtain ⟨s, rfl⟩ : ∃ s, L P s = x := by
        rcases List.mem_cons.1 hx with rfl | hx
        exacts [⟨false, rfl⟩, ⟨true, (List.mem_singleton.1 hx).symm⟩]
      refine List.mem_filter.2 ⟨(hL P h₁ h₂ s).1, ?_⟩
      have := (hL P h₁ h₂ s).2
      revert this
      rcases L P s with ⟨i, ⟨c, u, inv, anti⟩ | z⟩ <;> simp [Hopf.isLeg]
  have hfilter : ∀ l : List (ℕ × Bead), (l.map F).sum =
      ((l.filter fun x => x.2.isLeft).map F).sum := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => obtain ⟨i, b | b⟩ := a <;> simp [List.filter_cons, ih, hF]
  rw [hfilter, (hperm.map F).sum_eq]
  simp [List.flatMap_def, List.sum_flatten, List.map_map, Function.comp_def]

omit hT in
/-- The crossing numbers of the colours as sums over the crossings of the word. -/
theorem labelCrossings_colouredSlices_eq_sum (a b : Fin m) :
    labelCrossings (colouredSlices T m) (a, b) =
      (((wordPieces 0 T).filter fun P => P.kind.isCross).map fun P =>
        labelCrossings (P.slices (componentDir T m)) (a, b)).sum := by
  rw [colouredSlices]
  induction wordPieces 0 T with
  | nil => simp [toSlices]
  | cons P l ih =>
    rw [toSlices, List.flatMap_cons, labelCrossings_append, Finsupp.add_apply]
    rw [toSlices] at ih
    rw [ih]
    by_cases hk : P.kind.isCross = true
    · simp [hk]
    · simp [hk, labelCrossing_slices]

omit hT in
/-- A crossing seen from both its strands contributes both ways round. -/
theorem pairSign_eq (P : Piece) (hk : P.kind.isCross = true) {u o : ℕ} (hu : u < 2) (ho : o < 2)
    (hu' : P.kind.over (false, u) = false) (ho' : P.kind.over (false, o) = true) (i j : Fin m) :
    (if (componentDir T m (P.lowerPoint u)).1 = i ∧ (componentDir T m (P.lowerPoint o)).1 = j
      then beadPairSign (Sum.inl (P.key, false, P.kind == .crossNeg,
          (componentDir T m (P.lowerPoint u)).2))
        (Sum.inl (P.key, true, P.kind == .crossNeg, (componentDir T m (P.lowerPoint o)).2))
      else 0) +
      (if (componentDir T m (P.lowerPoint o)).1 = i ∧ (componentDir T m (P.lowerPoint u)).1 = j
      then beadPairSign (Sum.inl (P.key, true, P.kind == .crossNeg,
          (componentDir T m (P.lowerPoint o)).2))
        (Sum.inl (P.key, false, P.kind == .crossNeg, (componentDir T m (P.lowerPoint u)).2))
      else 0) =
    labelCrossings (P.slices (componentDir T m)) (i, j) +
      labelCrossings (P.slices (componentDir T m)) (j, i) := by
  rw [labelCrossing_slices, labelCrossing_slices]
  generalize componentDir T m = dir
  obtain ⟨r, l, e, r'⟩ := P
  cases e
  case id | max | min => simp [Elementary.isCross] at hk
  all_goals
    obtain rfl | rfl : u = 0 ∨ u = 1 := by omega
  all_goals obtain rfl | rfl : o = 0 ∨ o = 1 := by omega
  all_goals simp [Elementary.over] at hu' ho'
  all_goals
    simp only [beadPairSign, crossingUnit, crossingIsPositive, Elementary.isCross,
      reduceCtorEq, if_true, if_false]
    generalize dir (Piece.lowerPoint _ 0) = x
    generalize dir (Piece.lowerPoint _ 1) = y
    obtain ⟨x, bx⟩ := x
    obtain ⟨y, by'⟩ := y
    cases bx <;> cases by' <;>
      simp [show (Elementary.crossPos == Elementary.crossNeg) = false from rfl,
        show (Elementary.crossNeg == Elementary.crossPos) = false from rfl, and_comm, add_comm]

omit [NeZero m] hT in
/-- A sum over the beads of one component as one over all slots. -/
theorem sum_getD_eq_sum_beadSlots (g : Bead → ℤ) (code : List (List Bead)) (b : ℕ) :
    ((code.getD b []).map g).sum =
      ((Hopf.beadSlots code).map fun x => if x.1 = b then g x.2 else 0).sum := by
  suffices h : ∀ (code : List (List Bead)) (b o : ℕ),
      (((code.zipIdx o).flatMap fun p => p.1.map fun z => (p.2, z)).map
        fun x => if x.1 = o + b then g x.2 else 0).sum = ((code.getD b []).map g).sum by
    simpa [Hopf.beadSlots] using (h code b 0).symm
  clear code b
  intro code
  induction code with
  | nil => simp
  | cons c code ih =>
    intro b o
    rw [List.zipIdx_cons, List.flatMap_cons, List.map_append, List.sum_append, List.map_map]
    cases b with
    | zero =>
      have h0 : (((code.zipIdx (o + 1)).flatMap fun p => p.1.map fun z => (p.2, z)).map
          fun x => if x.1 = o + 0 then g x.2 else 0).sum = 0 := by
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
        obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
        have := (List.mem_zipIdx hp).1
        rw [if_neg (by omega)]
      rw [h0]
      simp [Function.comp_def]
    | succ b =>
      have h0 : (c.map ((fun x => if x.1 = o + (b + 1) then g x.2 else 0) ∘
          fun z => (o, z))).sum = 0 := by
        simp [Function.comp_def]
      rw [h0, zero_add, List.getD_cons_succ, ← ih b (o + 1),
        show o + 1 + b = o + (b + 1) by omega]

/-- Twice the linking matrix of a word counts each crossing both ways round. -/
theorem sum_beadPairSign (i j : Fin m) :
    (((Hopf.tangleBeads T m).getD i.1 []).map fun b =>
      (((Hopf.tangleBeads T m).getD j.1 []).map fun b' => beadPairSign b b').sum).sum =
      labelCrossings (colouredSlices T m) (i, j) + labelCrossings (colouredSlices T m) (j, i) := by
  classical
  let L : Piece → Bool → ℕ × Bead := fun P s =>
    if h : P.Mem T ∧ P.kind.isCross = true then
      ((componentDir T m (P.lowerPoint (hT.exists_mem_beadSlots h.1 h.2 s).choose)).1.1,
        Sum.inl (P.key, s, P.kind == .crossNeg,
          (componentDir T m (P.lowerPoint (hT.exists_mem_beadSlots h.1 h.2 s).choose)).2))
    else (0, Sum.inr false)
  have hL : ∀ P, P.Mem T → P.kind.isCross = true → ∀ s,
      L P s ∈ Hopf.beadSlots (Hopf.tangleBeads T m) ∧ Hopf.isLeg P.key s (L P s) = true :=
    fun P hP hk s => by
      simp only [L, dif_pos (And.intro hP hk)]
      exact ⟨(hT.exists_mem_beadSlots hP hk s).choose_spec.2.2, by simp [Hopf.isLeg]⟩
  rw [labelCrossings_colouredSlices_eq_sum, labelCrossings_colouredSlices_eq_sum,
    sum_getD_eq_sum_beadSlots]
  simp only [sum_getD_eq_sum_beadSlots _ _ j.1]
  rw [hT.sum_beadSlots _ (fun a b => by simp [beadPairSign]) L hL, ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun P hP => ?_)
  obtain ⟨hP', hk⟩ := List.mem_filter.1 hP
  have hmem := mem_of_mem_wordPieces hP'
  have hzero : ∀ s a b, (if (a, (Sum.inr b : Bead)).1 = j.1 then
      beadPairSign (L P s).2 (a, (Sum.inr b : Bead)).2 else 0) = 0 := fun s a b => by
    rcases (L P s).2 with ⟨c, s', inv, anti⟩ | z <;> simp [beadPairSign]
  rw [hT.sum_beadSlots _ (hzero false) L hL, hT.sum_beadSlots _ (hzero true) L hL]
  have hother : ∀ Q ∈ (wordPieces 0 T).filter (fun Q => Q.kind.isCross), Q ≠ P →
      ∀ s t, beadPairSign (L P s).2 (L Q t).2 = 0 := by
    intro Q hQ hne s t
    obtain ⟨hQ', hkQ⟩ := List.mem_filter.1 hQ
    have hkey : P.key ≠ Q.key := fun e => hne (List.inj_on_of_nodup_map
      (nodup_key_wordPieces T 0) hQ' hP' e.symm)
    simp [L, hmem, hk, mem_of_mem_wordPieces hQ', hkQ, beadPairSign, hkey]
  have hnd : ((wordPieces 0 T).filter fun Q => Q.kind.isCross).Nodup :=
    (List.Nodup.of_map _ (nodup_key_wordPieces T 0)).filter _
  have hsingle : ∀ s, ((((wordPieces 0 T).filter fun Q => Q.kind.isCross).map fun Q =>
      (if (L Q false).1 = j.1 then beadPairSign (L P s).2 (L Q false).2 else 0) +
        (if (L Q true).1 = j.1 then beadPairSign (L P s).2 (L Q true).2 else 0))).sum =
      (if (L P false).1 = j.1 then beadPairSign (L P s).2 (L P false).2 else 0) +
        (if (L P true).1 = j.1 then beadPairSign (L P s).2 (L P true).2 else 0) := fun s => by
    rw [List.sum_map_eq_nsmul_single P _ fun Q hne hQ => by simp [hother Q hQ hne],
      List.count_eq_one_of_mem hnd hP, one_smul]
  rw [hsingle, hsingle]
  obtain ⟨hu, hu', -⟩ := (hT.exists_mem_beadSlots hmem hk false).choose_spec
  obtain ⟨ho, ho', -⟩ := (hT.exists_mem_beadSlots hmem hk true).choose_spec
  refine Eq.trans ?_ (pairSign_eq P hk hu ho hu' ho' i j)
  have hsame : ∀ s, beadPairSign (L P s).2 (L P s).2 = 0 := fun s => by
    simp [L, hmem, hk, beadPairSign]
  simp only [hsame, ite_self, zero_add, add_zero]
  simp only [L, dif_pos (And.intro hmem hk), Fin.val_inj, ite_and]

/-- The crossing numbers of the colours are symmetric. -/
theorem labelCrossings_colouredSlices_symm (i j : Fin m) :
    labelCrossings (colouredSlices T m) (i, j) = labelCrossings (colouredSlices T m) (j, i) := by
  obtain ⟨N, M, -, hM⟩ := LinkDiagram.IsPlanar.exists_represents
    (SlicedTangle.isPlanar_linkDiagram (hT.toDiagram.framedClosure 0))
  let d : SlicedTangle (Fin m) (NoCoupon (Fin m)) [] [] :=
    ⟨_, (isPath_colouredArcs _root_.id (0 : Fin m → ℤ)).append hT.isPath_colouredSlices⟩
  have hd : (d.colourStrands fun _ => () : SlicedTangle Unit (NoCoupon Unit) [] []) =
      hT.toDiagram.framedClosure 0 := by
    refine SlicedTangle.ext ?_
    show (colouredArcs _root_.id 0 ++ colouredSlices T m).map _ = _
    rw [List.map_append, colourStrands_colouredArcs, hT.map_colouredSlices]
    exact congrArg (· ++ _) (colouredArcs_unit 0)
  have hF : d.linkDiagram.RepresentsFramed (M.blackboard hM.1.immersed) := by
    have h := linkDiagram_colourStrands_isIso (fun _ => ()) d
    rw [hd] at h
    exact LinkDiagram.RepresentsFramed.of_isIso ⟨M, hM, SpatialFramedLink.isIsotopic_refl _⟩ h.symm
  obtain ⟨σ, hσ⟩ := (hT.toDiagram.isComponentLabelled_colouredArcs hT.map_colouredSlices 0
    d.isPath).exists_isNumberedDiagram hF
  have hval : ∀ a b, labelCrossings ((d.slices).map (Slice.colourStrands σ) :
      List (Slice _ (NoCoupon _))) (σ a, σ b) = labelCrossings (colouredSlices T m) (a, b) :=
    fun a b => by
    rw [labelCrossings_map_colourStrands, show (σ a, σ b) = Prod.map σ σ (a, b) from rfl,
      Finsupp.mapDomain_apply (σ.injective.prodMap σ.injective),
      show d.slices = colouredArcs _root_.id 0 ++ colouredSlices T m from rfl,
      labelCrossings_append, labelCrossings_colouredArcs, zero_add]
  rw [← hval, ← hval]
  exact ((hσ.labelCrossings_eq (σ i) (σ j)).trans
    ((SpatialFramedLink.isSymm_linkingMatrix _).apply (σ i) (σ j))).trans
      (hσ.labelCrossings_eq (σ j) (σ i)).symm

/-- The crossing numbers of the colours form the linking matrix of the word. -/
theorem labelCrossings_colouredSlices (i j : Fin m) :
    labelCrossings (colouredSlices T m) (i, j) = bottomLinkingMatrix T m i j := by
  have h : bottomLinkingMatrix T m i j =
      ((((Hopf.tangleBeads T m).getD i.1 []).map fun b =>
        (((Hopf.tangleBeads T m).getD j.1 []).map fun b' => beadPairSign b b').sum).sum) / 2 := by
    rw [Hopf.tangleBeads_eq_bottomBeads hT]
    rfl
  rw [h, hT.sum_beadPairSign, hT.labelCrossings_colouredSlices_symm j i, ← two_mul,
    Int.mul_ediv_cancel_left _ two_ne_zero]

end IsBottomTangle

/-- A word with zero linking matrix has a diagram with zero linking matrix. -/
theorem IsBottomTangle.hasZeroLinkingMatrix_toDiagram (hT : IsBottomTangle T m)
    (h0 : bottomLinkingMatrix T m = 0) : hT.toDiagram.HasZeroLinkingMatrix := by
  cases m with
  | zero =>
    obtain ⟨u, hu, hrec, -⟩ := hT.toDiagram.exists_componentColouring
    exact hasZeroLinkingMatrix_of_labelCrossings_eq_zero hu hrec
      (Finsupp.ext fun x => Fin.elim0 x.1)
  | succ m =>
    refine hasZeroLinkingMatrix_of_labelCrossings_eq_zero hT.isPath_colouredSlices
      hT.map_colouredSlices (Finsupp.ext fun ⟨i, j⟩ => ?_)
    rw [hT.labelCrossings_colouredSlices, h0]
    rfl

end Sliced

end Diagram

end
