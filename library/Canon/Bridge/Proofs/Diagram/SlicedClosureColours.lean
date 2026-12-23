import Canon.Bridge.Proofs.Diagram.SlicedClosureCode
import Canon.Bridge.Proofs.Diagram.SlicedColours

/-!
# The components of a bottom tangle word at the crossings of the code of its closure

At every crossing of the slices of a bottom tangle word the colours are the components of the
darts of the upper and of the lower strand of the code of the closed word.

## Main results

* `Diagram.Sliced.IsBottomTangle.exists_colouring_crossingEquiv`: a colouring of the bottom tangle
  diagram of a word, its crossings matched with those of the code of the closed word.
-/

namespace Diagram

namespace Sliced

open Canon Canon.SlicedTangle Canon.BottomTangleDiagram

variable {T : List (List Elementary)} {m : ℕ}

/-- The colours at the crossings of the slices of pieces, those of the upper strand first. -/
theorem crossingLabels_toSlices {κ : Type} (dir : ℕ × ℕ → TangleEnd κ) : ∀ l : List Piece,
    (toSlices dir l).filterMap Slice.crossingLabels =
      (l.filter fun P => P.kind.isCross).map fun P =>
        if P.kind == Elementary.crossPos then ((dir (P.lowerPoint 0)).1, (dir (P.lowerPoint 1)).1)
        else ((dir (P.lowerPoint 1)).1, (dir (P.lowerPoint 0)).1)
  | [] => rfl
  | P :: l => by
    have h := crossingLabels_toSlices dir l
    simp only [toSlices, List.flatMap_cons, List.filterMap_append] at h ⊢
    rw [h]
    obtain ⟨j, s, e, r⟩ := P
    cases e <;> simp [Piece.slices, Piece.gen, Slice.crossingLabels, Elementary.isCross]

namespace IsBottomTangle

/-- An entrance on a component is forward. -/
theorem mem_forwardEnds_of_componentEnds {i : Fin m} {z : ℕ × Bool × ℕ}
    (hz : z ∈ componentEnds T m i) : z ∈ forwardEnds T m :=
  List.mem_flatMap.2 ⟨_, List.mem_map_of_mem (List.mem_range.2 i.2), hz⟩

/-- A component is closed under going back along it. -/
theorem mem_componentEnds_of_next (hT : IsBottomTangle T m) {i : Fin m}
    {z : ℕ × Bool × ℕ} (hz : z ∈ forwardEnds T m) (hrow : z.1 < T.length)
    (h : Sliced.next (Sliced.closure T m) z ∈ componentEnds T m i) :
    z ∈ componentEnds T m i := by
  have : NeZero m := ⟨Nat.ne_zero_of_lt i.2⟩
  obtain ⟨j, hj⟩ := exists_mem_componentEnds hz
  rw [next_closure_of_lt T m hrow] at h
  rwa [← hT.componentOf_eq h, hT.componentOf_next hz hrow, hT.componentOf_eq hj]

/-- Followed against its direction a component is met at the exits of its entrances, at ends
of pieces of the word. -/
theorem isEnd_and_exit_mem_componentEnds (hT : IsBottomTangle T m) {i : Fin m}
    {y : ℕ × Bool × ℕ} (hy : y ∈ bottomPath T i) :
    IsEnd T y ∧ Sliced.exit T y ∈ componentEnds T m i := by
  have hW : IsSliced (Sliced.closure T m) 0 0 := isSliced_closure_of_isSliced hT.1
  obtain ⟨h₁, h₂⟩ := hT.bottom_mem_forwardEnds i.2
  have hlast : (T.length, true, 2 * i.1) ∈ componentEnds T m i := by
    rw [componentEnds, hT.orbit_closure_eq_append i.2]
    simp
  have hlen : 0 < T.length := by
    have := hT.isSegment_orbit i.2
    cases hl : orbit T (T.length - 1, false, 2 * i.1 + 1) with
    | nil =>
      rw [hl] at this
      exact absurd this (by simp [IsSegment])
    | cons x l =>
      rw [hl] at this
      exact Nat.zero_lt_of_lt this.2.1
  have hx0 : IsEnd T (T.length - 1, false, 2 * i.1) := by
    have := hT.isEnd_of_mem_forwardEnds h₁
    rw [IsEnd, layer_closure_of_lt T m (by show T.length - 1 < T.length; omega)] at this
    show 2 * i.1 < _
    simp at this ⊢
    omega
  -- the step from an entrance against the direction
  have step : ∀ x : ℕ × Bool × ℕ, IsEnd T x → Sliced.cross x ∈ componentEnds T m i →
      Sliced.exit T x ∈ componentEnds T m i := by
    intro x hxE hx
    have hxW := hxE.closure m
    have hexit : Sliced.exit (Sliced.closure T m) x = Sliced.exit T x := by
      simp only [Sliced.exit, layer_closure_of_lt T m (lt_length_of_lt_simpleEnds hxE)]
    have hxF : x ∉ forwardEnds T m :=
      (hT.cross_mem_forwardEnds_iff hxW).1 (mem_forwardEnds_of_componentEnds hx)
    rw [← hexit]
    refine hT.mem_componentEnds_of_next ((hT.exit_mem_forwardEnds_iff hxW).2 hxF) ?_ ?_
    · rw [hexit]
      exact lt_length_of_lt_simpleEnds hxE.exit
    rwa [Sliced.next, hxW.exit_exit]
  have key : ∀ (k : ℕ) (x : ℕ × Bool × ℕ), IsEnd T x → Sliced.cross x ∈ componentEnds T m i →
      ∀ y ∈ orbitAux T (T.length - 1, false, 2 * i.1) k x,
        IsEnd T y ∧ Sliced.exit T y ∈ componentEnds T m i := by
    intro k
    induction k with
    | zero => intro x _ _ y hy; simp [orbitAux] at hy
    | succ k ih =>
      intro x hxE hx y hy
      rw [orbitAux_succ, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ⟨hxE, step y hxE hx⟩
      · have he := step x hxE hx
        split_ifs at hy with hc
        · simp at hy
        · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hc
          have hrow : (Sliced.next T x).1 < T.length := by
            have h1 := lt_length_of_lt_simpleEnds hxE.exit
            have h2 := hc.1
            unfold Sliced.next Sliced.cross
            unfold Sliced.isOuter at h2
            split_ifs with hs
            · show (Sliced.exit T x).1 - 1 < T.length
              omega
            · rw [if_neg hs] at h2
              simp at h2
              show (Sliced.exit T x).1 + 1 < T.length
              omega
          have hE : IsEnd T (Sliced.next T x) := by
            have := (hxE.exit.closure m).cross hW
            rwa [IsEnd, show (Sliced.cross (Sliced.exit T x)).1 = (Sliced.next T x).1 from rfl,
              layer_closure_of_lt T m hrow] at this
          refine ih _ hE ?_ y hy
          rwa [Sliced.next, (hxE.exit.closure m).cross_cross hW]
  refine key _ _ hx0 ?_ y hy
  rwa [Sliced.cross, if_neg (by simp), show T.length - 1 + 1 = T.length by omega]

/-- A colouring of the bottom tangle diagram of a word whose crossings are matched with those of
the code of the closed word: the signs and the arcs agree, and the colours of a crossing are the
components of the darts of the upper and of the lower strand, for every assignment of components
to darts that is constant along the two strands of a crossing and gives a dart leaving its
crossing the component it is on. The crossing numbers of the colours form the linking matrix. -/
theorem exists_colouring_crossingEquiv (hT : IsBottomTangle T m)
    (o : (toPD (Sliced.closure T m)).Orientation)
    (ho : ∀ d, o.out d = true → ∃ i : Fin m, closureDartEnd T m d ∈ bottomPath T i)
    (comp : (toPD (Sliced.closure T m)).Dart → Fin m)
    (hover : ∀ c a b, (toPD (Sliced.closure T m)).isOver (c, a) =
      (toPD (Sliced.closure T m)).isOver (c, b) → comp (c, a) = comp (c, b))
    (hcomp : ∀ d (i : Fin m), o.out d = true → closureDartEnd T m d ∈ bottomPath T i →
      comp d = i) :
    ∃ v : List (Slice (Fin m) (NoCoupon (Fin m))), IsPath (pairEnds _root_.id) v [] ∧
      v.map (Slice.colourStrands fun _ => ()) = hT.toDiagram.diagram.slices ∧
      (∀ i j, labelCrossings v (i, j) = bottomLinkingMatrix T m i j) ∧
      ∃ e : Fin (hT.toDiagram.framedClosure 0).linkDiagram.numCrossings ≃
          Fin (toPD (Sliced.closure T m)).numCrossings,
        (∀ c, ((toPD (Sliced.closure T m)).toLinkDiagram o).isPositive (e c) =
          (hT.toDiagram.framedClosure 0).linkDiagram.isPositive c) ∧
        (∀ x, Prod.map e id ((hT.toDiagram.framedClosure 0).linkDiagram.edge x) =
          ((toPD (Sliced.closure T m)).toLinkDiagram o).edge (Prod.map e id x)) ∧
        ∀ c, (v.filterMap Slice.crossingLabels)[c.1]? =
          some (comp ((toPD (Sliced.closure T m)).slotDart o (e c, 1)),
            comp ((toPD (Sliced.closure T m)).slotDart o (e c, 0))) := by
  have hout : ∀ d, o.out d = true → ∃ i : Fin m, comp d = i ∧ IsEnd T (closureDartEnd T m d) ∧
      Sliced.exit T (closureDartEnd T m d) ∈ componentEnds T m i := fun d hd => by
    obtain ⟨i, hi⟩ := ho d hd
    exact ⟨i, hcomp d i hd hi, hT.isEnd_and_exit_mem_componentEnds hi⟩
  have hoF : ∀ d, o.out d = true → closureDartEnd T m d ∉ forwardEnds T m := fun d hd => by
    obtain ⟨i, -, hE, hi⟩ := hout d hd
    refine (hT.exit_mem_forwardEnds_iff (hE.closure m)).1
      (mem_forwardEnds_of_componentEnds (i := i) ?_)
    rwa [show Sliced.exit (Sliced.closure T m) (closureDartEnd T m d) =
        Sliced.exit T (closureDartEnd T m d) by
      simp only [Sliced.exit, layer_closure_of_lt T m (lt_length_of_lt_simpleEnds hE)]]
  obtain ⟨e, hpos, hedge, hend⟩ := hT.exists_linkDiagram_crossingEquiv o hoF
  cases m with
  | zero =>
    obtain ⟨v, hv, hrec, -⟩ := hT.toDiagram.exists_componentColouring
    exact ⟨v, hv, hrec, fun i => i.elim0, e, hpos, hedge,
      fun c => (comp ((toPD (Sliced.closure T 0)).slotDart o (e c, 0))).elim0⟩
  | succ n =>
    refine ⟨colouredSlices T (n + 1), hT.isPath_colouredSlices, hT.map_colouredSlices,
      fun i j => hT.labelCrossings_colouredSlices i j, e, hpos, hedge, fun c => ?_⟩
    obtain ⟨P, hPc, -⟩ := Option.map_eq_some_iff.1 ((List.getElem?_map ..).symm.trans (hend c 1))
    obtain ⟨hP, hk⟩ : P.Mem T ∧ P.kind.isCross = true := by
      obtain ⟨h₁, h₂⟩ := List.mem_filter.1 (List.mem_of_getElem? hPc)
      exact ⟨mem_of_mem_wordPieces h₁, h₂⟩
    have hslot : ∀ k, P.slotEnd (pointDir T (n + 1)) k =
        closureDartEnd T (n + 1) ((toPD (Sliced.closure T (n + 1))).slotDart o (e c, k)) := by
      intro k
      have := hend c k
      rw [List.getElem?_map, hPc] at this
      exact Option.some.inj this
    have hl : ∀ side i, i < 2 → i < P.kind.ends side := fun side i hi => by
      revert hk
      cases P.kind <;> simp [Elementary.isCross, Elementary.ends]
      all_goals cases side <;> omega
    have ht : ∀ side loc, P.kind.through (side, loc) = (!side, 1 - loc) := fun side loc => by
      revert hk
      cases P.kind <;> simp [Elementary.isCross, Elementary.through]
    -- the colour of the strand at a slot whose dart leaves
    have hcol : ∀ k side loc, loc < 2 →
        o.out ((toPD (Sliced.closure T (n + 1))).slotDart o (e c, k)) = true →
        P.slotEnd (pointDir T (n + 1)) k = P.endOf side loc →
        comp ((toPD (Sliced.closure T (n + 1))).slotDart o (e c, k)) =
          (componentDir T (n + 1) (P.pointOf side loc)).1 := by
      intro k side loc hloc hk' he
      obtain ⟨i, hi, -, hmem⟩ := hout _ hk'
      rw [← hslot, he, hP.exit_endOf (hl side loc hloc)] at hmem
      have hd : (pointDir T (n + 1) (P.pointOf (P.kind.through (side, loc)).1
          (P.kind.through (side, loc)).2)).2 = !(P.kind.through (side, loc)).1 := by
        have := (hT.mem_forwardEnds_iff (r := P.row) (side := (P.kind.through (side, loc)).1)
          (q := simpleEnds P.left (P.kind.through (side, loc)).1 + (P.kind.through (side, loc)).2)
          (hP.isEnd (Elementary.through_snd_lt (hl side loc hloc)))).1
          (mem_forwardEnds_of_componentEnds hmem)
        rw [ht] at this ⊢
        cases side <;>
          simpa [pointDir, Piece.pointOf, Piece.lowerPoint, Piece.upperPoint] using this
      rw [hi, ← hT.componentDir_through hP (hl side loc hloc), componentDir,
        P.pointEnt_of_enters T _ hd, hT.componentOf_eq hmem]
    -- the colour of the strand at any slot
    have key : ∀ k, comp ((toPD (Sliced.closure T (n + 1))).slotDart o (e c, k)) =
        ![(componentDir T (n + 1) (P.lowerPoint 1)).1, (componentDir T (n + 1) (P.lowerPoint 0)).1,
          (componentDir T (n + 1) (P.lowerPoint 1)).1,
          (componentDir T (n + 1) (P.lowerPoint 0)).1] (k + P.slotShift (pointDir T (n + 1))) := by
      have hlow : ∀ i, i < 2 → (componentDir T (n + 1) (P.pointOf true (1 - i))).1 =
          (componentDir T (n + 1) (P.lowerPoint i)).1 := fun i hi => by
        simpa [ht, Piece.pointOf, Piece.lowerPoint] using
          hT.componentDir_through hP (hl false i hi)
      have hsame : ∀ k, comp ((toPD (Sliced.closure T (n + 1))).slotDart o (e c, k + 2)) =
          comp ((toPD (Sliced.closure T (n + 1))).slotDart o (e c, k)) := fun k => by
        refine hover (e c) _ _ ?_
        exact ((PD.isOver_slotDart _ o (e c, k + 2)).trans ((by decide : ∀ k : Fin 4,
          decide (k + 2 = 1 ∨ k + 2 = 3) = decide (k = 1 ∨ k = 3)) k)).trans
          (PD.isOver_slotDart _ o (e c, k)).symm
      intro k
      wlog h : o.out ((toPD (Sliced.closure T (n + 1))).slotDart o (e c, k)) = true generalizing k
      · have := this (k + 2) (by
          rw [PD.out_slotDart] at h ⊢
          revert h
          dsimp only
          generalize PD.isPositiveAt _ o (e c) = b
          exact (by decide : ∀ (k : Fin 4) (b : Bool), ¬![false, b, true, !b] k = true →
            ![false, b, true, !b] (k + 2) = true) k b)
        rw [hsame] at this
        rw [this]
        generalize P.slotShift (pointDir T (n + 1)) = q
        fin_cases k <;> fin_cases q <;> rfl
      obtain ⟨q, hq⟩ : ∃ q, k + P.slotShift (pointDir T (n + 1)) = q := ⟨_, rfl⟩
      have he : P.slotEnd (pointDir T (n + 1)) k =
          ![P.endOf false 1, P.endOf true 1, P.endOf true 0, P.endOf false 0] q := by
        rw [← hq]; rfl
      rw [hq]
      fin_cases q
      · exact hcol k false 1 (by omega) h he
      · exact (hcol k true 1 (by omega) h he).trans (hlow 0 (by omega))
      · exact (hcol k true 0 (by omega) h he).trans (hlow 1 (by omega))
      · exact hcol k false 0 (by omega) h he
    rw [colouredSlices, crossingLabels_toSlices, List.getElem?_map, hPc, Option.map_some,
      Option.some.injEq, key, key, Piece.slotShift]
    generalize (componentDir T (n + 1) (P.lowerPoint 0)).1 = x₀
    generalize (componentDir T (n + 1) (P.lowerPoint 1)).1 = x₁
    generalize pointDir T (n + 1) (P.lowerPoint 0) = a
    generalize pointDir T (n + 1) (P.lowerPoint 1) = b
    obtain ⟨⟨⟩, a⟩ := a
    obtain ⟨⟨⟩, b⟩ := b
    cases (P.kind == Elementary.crossPos) <;> cases a <;> cases b <;> rfl

end IsBottomTangle

end Sliced

end Diagram
