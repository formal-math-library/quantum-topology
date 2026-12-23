import Canon.Bridge.Proofs.Diagram.OrientedCode
import Canon.Bridge.Proofs.Diagram.SlicedCodeJoins
import Canon.Bridge.Proofs.Diagram.SlicedTrace
import Canon.Diagram.BottomClosure
import Canon.Lemmas.Diagram.SlicedPlanar
import Canon.Other.Proofs.Knot.Tangle.BottomTangleClosure
import Canon.Other.Proofs.Lemmas.Knot.Tangle.RoundClosureCode
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BottomTangle.Evaluation

/-!
# The two codes of the closure of a bottom tangle

The code of the slices of the closed bottom tangle diagram of a word is the code of the closed
word, directed along the components and translated to fixed slots. The crossings of the slices
are numbered from the bottom up and those of the word in reading order.

## Main results

* `Diagram.Sliced.slices_framedArcs_zero`: the arcs without curls are minima, one after the other.
* `Diagram.Sliced.IsBottomTangle.exists_linkDiagram_crossingEquiv`: the crossings correspond.
-/

namespace Diagram

namespace Sliced

open Canon Canon.SlicedTangle Canon.SlicedTangle.PartialCode Canon.BottomTangleDiagram

/-- The slices of the arcs without curls: minima from the left to the right. -/
theorem slices_framedArcs_zero : ∀ n : ℕ,
    (framedArcs (0 : Fin n → ℤ)).slices = (List.range n).map fun i =>
      ⟨bottomEnds i, Generator.cup ((), false), []⟩
  | 0 => rfl
  | n + 1 => by
    show ((framedArc 0).tensor (framedArcs (0 : Fin n → ℤ))).slices = _
    rw [SlicedTangle.tensor, List.range_succ_eq_map, List.map_cons, List.map_map]
    show ((framedArc 0).slices.map (Slice.whisker · [] [])) ++
      (framedArcs (0 : Fin n → ℤ)).slices.map (Slice.whisker · (bottomEnds 1) []) = _
    rw [slices_framedArcs_zero n, List.map_map]
    refine congrArg₂ (· ++ ·) (show _ = [_] from ?_) (List.map_congr_left fun i _ => ?_)
    · simp [framedArc, curls, SlicedTangle.comp, SlicedTangle.id, Slice.whisker, bottomEnds]
    · simp [Slice.whisker, bottomEnds, List.replicate_succ]

namespace IsBottomTangle

variable {T : List (List Elementary)} {m : ℕ}

/-- Above the minima of the closing row the code pairs the end points of each component. -/
theorem followed_arcs :
    ∀ (k i : ℕ), i + k = m → ∀ {t u : List (TangleEnd Unit)}
      {w : List (Slice Unit (NoCoupon Unit))}, t = bottomEnds i →
      w = (List.range' i k).map (fun a => ⟨bottomEnds a, Generator.cup ((), false), []⟩) →
      ∀ (h : IsPath t w u) (p : PartialCode ([] : List (TangleEnd Unit)) t),
        Followed (Sliced.closure T m) (pointDir T m) p (linePoints T.length (2 * i)) [] →
        Followed (Sliced.closure T m) (pointDir T m) (p.addWord w h)
          (linePoints T.length (2 * m)) [] := by
  intro k
  induction k with
  | zero =>
    intro i hik t u w _ hw h p hf
    obtain rfl : i = m := hik
    obtain rfl : w = [] := hw
    obtain rfl : t = u := h
    exact hf
  | succ k ih =>
    intro i hik t u w ht hw h p hf
    rw [List.range'_succ, List.map_cons] at hw
    subst hw
    obtain ⟨h₁, h₂⟩ := h
    cases h₁
    refine ih (i + 1) (by omega) ?_ rfl h₂ _ ?_
    · show bottomEnds i ++ ([((), false), ((), true)] ++ []) = _
      simp [bottomEnds, List.replicate_succ']
    · have hlen : (linePoints T.length (2 * i)).length = (bottomEnds i).length := by
        simp [linePoints, bottomEnds, Nat.mul_comm]
      have hP : (⟨T.length, List.replicate i Elementary.min, Elementary.min,
          List.replicate k Elementary.min⟩ : Piece).Mem (Sliced.closure T m) := by
        show _ = some _
        rw [← hik, closure_getElem?_length, ← List.replicate_succ, List.replicate_append_replicate]
      have := Followed.addCup (B := []) (A := linePoints T.length (2 * i)) (a := ((), false))
        (l := bottomEnds i) (r := []) (p := p) hP rfl hlen
        ((List.append_nil (linePoints T.length (2 * i))).symm ▸ hf)
      have hu : ∀ a, (⟨T.length, List.replicate i Elementary.min, Elementary.min,
          List.replicate k Elementary.min⟩ : Piece).upperPoint a =
            (T.length, 2 * i + a) := fun a => by
        simp [Piece.upperPoint, simpleEnds, Elementary.ends, Nat.mul_comm]
      rw [hu, hu] at this
      rw [show linePoints T.length (2 * (i + 1)) = linePoints T.length (2 * i) ++
          ([(T.length, 2 * i + 0), (T.length, 2 * i + 1)] ++ []) by
        rw [show 2 * (i + 1) = 2 * i + 2 by omega, linePoints_add]
        simp [List.range_succ]]
      exact this

variable (hT : IsBottomTangle T m)

include hT

/-- The code of the slices of the closed diagram follows the strands of the closed word. -/
theorem followed_framedClosure :
    Followed (Sliced.closure T m) (pointDir T m)
      ((PartialCode.initial []).addWord (hT.toDiagram.framedClosure 0).slices
        (hT.toDiagram.framedClosure 0).isPath) []
      ((wordPieces 0 T).filter fun P => P.kind.isCross) := by
  have h₀ : Followed (Sliced.closure T m) (pointDir T m)
      (PartialCode.initial ([] : List (TangleEnd Unit))) (linePoints T.length (2 * 0)) [] := by
    refine ⟨rfl, rfl, rfl, fun x hx => ?_⟩
    rcases x with x | j <;> exact absurd hx (Nat.not_lt_zero _)
  have harcs := followed_arcs (T := T) (m := m) m 0 (Nat.zero_add m) (t := [])
    (w := (framedArcs (0 : Fin m → ℤ)).slices) rfl
    (by rw [slices_framedArcs_zero, List.range_eq_range']) (framedArcs (0 : Fin m → ℤ)).isPath
    _ h₀
  have hmem : ∀ {P : Piece}, P.Mem T → P.Mem (Sliced.closure T m) := fun {P} hP => by
    rwa [Piece.Mem, closure_getElem?_of_lt T m hP.row_lt]
  have hdir : ∀ P : Piece, P.Mem (Sliced.closure T m) → P.Oriented (pointDir T m) := by
    intro P hP
    by_cases hr : P.row < T.length
    · refine hT.oriented (P := P) ?_
      rwa [Piece.Mem, closure_getElem?_of_lt T m hr] at hP
    · have hlt := hP.row_lt
      rw [Sliced.closure, List.length_append] at hlt
      have hrow : P.row = T.length := by simp at hlt; omega
      have hP' : List.replicate m Elementary.min = P.left ++ P.kind :: P.right := by
        rw [Piece.Mem, hrow, closure_getElem?_length] at hP
        exact Option.some.inj hP
      have hk : P.kind = Elementary.min :=
        List.eq_of_mem_replicate (hP'.symm ▸ by simp : P.kind ∈ List.replicate m Elementary.min)
      have hl : P.left = List.replicate P.left.length Elementary.min :=
        List.eq_replicate_iff.2 ⟨rfl, fun b hb => List.eq_of_mem_replicate
          (hP'.symm ▸ List.mem_append_left _ hb : b ∈ List.replicate m Elementary.min)⟩
      have hj : P.left.length < m := by
        have := congrArg List.length hP'
        simp at this
        omega
      obtain ⟨d₀, d₁⟩ := hT.lineUp_bottom hj
      have hu : ∀ a, P.upperPoint a = (T.length, 2 * P.left.length + a) := fun a => by
        rw [Piece.upperPoint, hrow, hl]
        simp [simpleEnds, Elementary.ends, Nat.mul_comm]
      simp only [Piece.Oriented, hk, hu, pointDir, Nat.add_zero, d₀, d₁]
      rfl
  have hword := Followed.addWord hdir (wordPieces 0 T)
    (isPieceChain_wordPieces T 0 (2 * m) 0 hT.1)
    (fun P hP => hmem (mem_of_mem_wordPieces hP)) (t := bottomEnds m)
    (by rw [Nat.zero_add]; exact hT.pointDir_bottom.symm) (rfl : hT.sliced.slices = _)
    hT.sliced.isPath _ (by rw [Nat.zero_add]; exact harcs)
  have happ := PartialCode.addWord_append (framedArcs (0 : Fin m → ℤ)).slices hT.sliced.slices
    (framedArcs (0 : Fin m → ℤ)).isPath hT.sliced.isPath (PartialCode.initial [])
  rw [← happ] at hword
  exact hword

/-- Following the closed word keeps whether an entrance is forward. -/
theorem next_mem_forwardEnds_iff {z : ℕ × Bool × ℕ} (hz : IsEnd (Sliced.closure T m) z) :
    Sliced.next (Sliced.closure T m) z ∈ forwardEnds T m ↔ z ∈ forwardEnds T m := by
  rw [Sliced.next, hT.cross_mem_forwardEnds_iff hz.exit, hT.exit_mem_forwardEnds_iff hz, not_not]

/-- The arcs of the closed word pair the ends of its crossings, each with another one. -/
theorem edgeFun_closure :
    (∀ d, edgeFun (Sliced.closure T m) (edgeFun (Sliced.closure T m) d) = d) ∧
      ∀ d, edgeFun (Sliced.closure T m) d ≠ d := by
  have hW : IsSliced (Sliced.closure T m) 0 0 := isSliced_closure_of_isSliced hT.1
  refine ⟨fun d => dartEnd_injective ?_, fun d hd => ?_⟩
  · obtain ⟨h₁, h₂⟩ := mem_dartEnds_iff.1 (dartEnd_mem d)
    obtain ⟨h₃, h₄⟩ := mem_dartEnds_iff.1 (dartEnd_mem (edgeFun (Sliced.closure T m) d))
    rw [dartEnd_edgeFun hW, dartEnd_edgeFun hW]
    rw [dartEnd_edgeFun hW] at h₃ h₄
    refine (firstCross_walk hW h₃ h₄).unique ?_
    exact ((firstCross_walk hW h₁ h₂).reverse hW h₁ _).2 (firstCross_self h₂)
  · obtain ⟨h₁, h₂⟩ := mem_dartEnds_iff.1 (dartEnd_mem d)
    have h := firstCross_walk hW h₁ h₂
    rw [← dartEnd_edgeFun hW, hd] at h
    obtain ⟨k, -, -, hk⟩ := h
    have key : ∀ i, ((Sliced.next (Sliced.closure T m))^[i]
        (Sliced.cross (dartEnd (Sliced.closure T m) d))) ∈ forwardEnds T m ↔
        dartEnd (Sliced.closure T m) d ∉ forwardEnds T m := by
      intro i
      induction i with
      | zero => exact hT.cross_mem_forwardEnds_iff h₁
      | succ i ih =>
        rw [Function.iterate_succ_apply',
          hT.next_mem_forwardEnds_iff ((h₁.cross hW).iterate_next hW i)]
        exact ih
    have := key k
    rw [hk] at this
    exact iff_not_self this

omit hT in
/-- The crossing pieces of a word are the crossings of the code of its closure. -/
theorem exists_crossingEquiv {cs : List Piece}
    (hcs : ((wordPieces 0 T).filter fun P => P.kind.isCross) = cs) :
    ∃ e : Fin cs.length ≃ Fin ((dartEnds (Sliced.closure T m)).length / 4),
      ∀ c : Fin cs.length, dartEnd (Sliced.closure T m) (e c, 0) = cs[c.1].endOf false 0 ∧
        dartEnd (Sliced.closure T m) (e c, 1) = cs[c.1].endOf false 1 ∧
        dartEnd (Sliced.closure T m) (e c, 2) = cs[c.1].endOf true 1 ∧
        dartEnd (Sliced.closure T m) (e c, 3) = cs[c.1].endOf true 0 := by
  have hmem : ∀ P ∈ (wordPieces 0 T).filter fun P => P.kind.isCross,
      P.Mem (Sliced.closure T m) ∧ P.kind.isCross = true := fun P hP => by
    obtain ⟨h₁, h₂⟩ := List.mem_filter.1 hP
    have := mem_of_mem_wordPieces h₁
    exact ⟨by rwa [Piece.Mem, closure_getElem?_of_lt T m this.row_lt], h₂⟩
  rw [hcs] at hmem
  have hφ : ∀ c : Fin cs.length, ∃ c' : Fin ((dartEnds (Sliced.closure T m)).length / 4),
      dartEnd _ (c', 0) = cs[c.1].endOf false 0 ∧ dartEnd _ (c', 1) = cs[c.1].endOf false 1 ∧
        dartEnd _ (c', 2) = cs[c.1].endOf true 1 ∧ dartEnd _ (c', 3) = cs[c.1].endOf true 0 :=
    fun c => exists_crossing_dartEnd (hmem _ (List.getElem_mem c.2)).1
      (hmem _ (List.getElem_mem c.2)).2
  choose φ hφ using hφ
  have hbij : Function.Bijective φ := by
    refine ⟨fun c c' h => ?_, fun c' => ?_⟩
    · have h0 : cs[c.1].endOf false 0 = cs[c'.1].endOf false 0 := by
        rw [← (hφ c).1, h, (hφ c').1]
      have hl : ∀ {P : Piece}, P.kind.isCross = true → 0 < P.kind.ends false := fun {P} h => by
        revert h; cases P.kind <;> simp [Elementary.isCross, Elementary.ends]
      obtain ⟨hc, hk⟩ := hmem _ (List.getElem_mem c.2)
      obtain ⟨hc', hk'⟩ := hmem _ (List.getElem_mem c'.2)
      have hat := hc.pieceAt_endOf (hl hk)
      rw [h0, hc'.pieceAt_endOf (hl hk')] at hat
      simp only [Option.some.injEq, Prod.mk.injEq] at hat
      have hkey : cs[c.1].key = cs[c'.1].key := Prod.ext (congrArg Prod.fst h0 :) hat.1.symm
      have hnd : (cs.map Piece.key).Nodup :=
        hcs ▸ (nodup_key_wordPieces T 0).sublist (List.filter_sublist.map _)
      exact Fin.ext ((hnd.getElem_inj_iff (hi := by simp) (hj := by simp)).1
        (by simpa using hkey))
    · obtain ⟨j, s₁, e, s₂, hrow, he, h0, -⟩ := exists_piece_dartEnd c'
      have hj : j < T.length := by
        by_contra hj
        have hlt := (List.getElem?_eq_some_iff.1 hrow).1
        rw [Sliced.closure, List.length_append] at hlt
        obtain rfl : j = T.length := by simp at hlt; omega
        rw [closure_getElem?_length, Option.some.injEq] at hrow
        have := List.eq_of_mem_replicate
          (hrow.symm ▸ by simp : e ∈ List.replicate m Elementary.min)
        simp [this, Elementary.isCross] at he
      rw [closure_getElem?_of_lt T m hj] at hrow
      have hP : (⟨0 + j, s₁, e, s₂⟩ : Piece) ∈ cs :=
        hcs ▸ List.mem_filter.2 ⟨mem_wordPieces_of_getElem? hrow, he⟩
      obtain ⟨i, hi, hiP⟩ := List.mem_iff_getElem.1 hP
      refine ⟨⟨i, hi⟩, ?_⟩
      have := ((hφ ⟨i, hi⟩).1).trans (show _ = dartEnd (Sliced.closure T m) (c', 0) by
        simp [h0, hiP, Piece.endOf])
      exact congrArg Prod.fst (dartEnd_injective this)
  exact ⟨Equiv.ofBijective φ hbij, hφ⟩

/-- A crossing of a code that sits at a piece, its darts at the four ends: the slots of the
translation are those of the slice of the piece, and so is the sign. -/
theorem slotDart_piece {Q : PD} (o : Q.Orientation) (f : Q.Dart → ℕ × Bool × ℕ) (c : Q.Crossing)
    {P : Piece} (hP : P.Mem T) (hk : P.kind.isCross = true)
    (h0 : f (c, 0) = P.endOf false 0) (h1 : f (c, 1) = P.endOf false 1)
    (h2 : f (c, 2) = P.endOf true 1) (h3 : f (c, 3) = P.endOf true 0)
    (ho : ∀ d, o.out d = true → f d ∉ forwardEnds T m)
    (hodd : Q.oddOver c = isNegEnd (Sliced.closure T m) (P.endOf false 0)) :
    Q.isPositiveAt o c = P.isPositive (pointDir T m) ∧
      ∀ k, f (Q.slotDart o (c, k)) = P.slotEnd (pointDir T m) k := by
  have hl : ∀ side i, i < 2 → i < P.kind.ends side := fun side i hi => by
    revert hk
    cases P.kind <;> simp [Elementary.isCross, Elementary.ends]
    all_goals cases side <;> omega
  have hodd' : Q.oddOver c = !(P.kind == Elementary.crossPos) := by
    have hP' : P.Mem (Sliced.closure T m) := by
      rwa [Piece.Mem, closure_getElem?_of_lt T m hP.row_lt]
    rw [hodd, isNegEnd, hP'.pieceAt_endOf (hl false 0 (by omega))]
    revert hk
    cases P.kind <;> simp [Elementary.isCross]
  have e : pointDir T m (P.lowerPoint 0) = pointDir T m (P.upperPoint 1) ∧
      pointDir T m (P.lowerPoint 1) = pointDir T m (P.upperPoint 0) := by
    have hor := hT.oriented hP
    revert hk hor
    unfold Piece.Oriented
    cases P.kind <;> simp [Elementary.isCross]
  have low : ∀ i, i < 2 → (P.endOf false i ∈ forwardEnds T m ↔
      (pointDir T m (P.lowerPoint i)).2 = true) := fun i hi =>
    hT.mem_forwardEnds_iff (side := false) (hP.isEnd (hl false i hi))
  have up : ∀ i, i < 2 → (P.endOf true i ∈ forwardEnds T m ↔
      (pointDir T m (P.upperPoint i)).2 = false) := fun i hi =>
    hT.mem_forwardEnds_iff (side := true) (hP.isEnd (hl true i hi))
  have o0 : o.out (c, 0) = !(pointDir T m (P.lowerPoint 0)).2 := by
    have a := ho (c, 0)
    have b := ho (c, 2)
    rw [h0, low 0 (by omega)] at a
    rw [h2, up 1 (by omega), ← e.1, show o.out (c, 2) = !o.out (c, 0) from o.out_opp (c, 0)] at b
    revert a b
    cases o.out (c, 0) <;> cases (pointDir T m (P.lowerPoint 0)).2 <;> simp
  have o1 : o.out (c, 1) = !(pointDir T m (P.lowerPoint 1)).2 := by
    have a := ho (c, 1)
    have b := ho (c, 3)
    rw [h1, low 1 (by omega)] at a
    rw [h3, up 0 (by omega), ← e.2, show o.out (c, 3) = !o.out (c, 1) from o.out_opp (c, 1)] at b
    revert a b
    cases o.out (c, 1) <;> cases (pointDir T m (P.lowerPoint 1)).2 <;> simp
  refine ⟨?_, fun k => ?_⟩
  · rw [PD.isPositiveAt, o0, o1, hodd', Piece.isPositive, crossingIsPositive]
    cases (P.kind == Elementary.crossPos) <;> cases (pointDir T m (P.lowerPoint 0)).2 <;>
      cases (pointDir T m (P.lowerPoint 1)).2 <;> rfl
  · show f (c, Q.underInPos o c + ZMod.finEquiv 4 k) = _
    rw [PD.underInPos, hodd', o0, o1, Piece.slotEnd, Piece.slotShift, firstSlot]
    cases (P.kind == Elementary.crossPos) <;> cases (pointDir T m (P.lowerPoint 0)).2 <;>
      cases (pointDir T m (P.lowerPoint 1)).2 <;> fin_cases k
    all_goals first
      | exact h0
      | exact h1
      | exact h2
      | exact h3

/-- The crossings of the code of the slices of the closed diagram are those of the code of the
closed word, directed so that a dart leaves its crossing only where no component enters: they
have the same signs and the same arcs, and a slot of a crossing is the end of its piece that the
slot is in the slice of the piece. -/
theorem exists_linkDiagram_crossingEquiv (o : (toPD (Sliced.closure T m)).Orientation)
    (ho : ∀ d, o.out d = true → closureDartEnd T m d ∉ forwardEnds T m) :
    ∃ e : Fin (hT.toDiagram.framedClosure 0).linkDiagram.numCrossings ≃
        Fin (toPD (Sliced.closure T m)).numCrossings,
      (∀ c, ((toPD (Sliced.closure T m)).toLinkDiagram o).isPositive (e c) =
        (hT.toDiagram.framedClosure 0).linkDiagram.isPositive c) ∧
      (∀ x, Prod.map e id ((hT.toDiagram.framedClosure 0).linkDiagram.edge x) =
        ((toPD (Sliced.closure T m)).toLinkDiagram o).edge (Prod.map e id x)) ∧
      ∀ c k, (((wordPieces 0 T).filter fun P => P.kind.isCross).map
          fun P => P.slotEnd (pointDir T m) k)[c.1]? =
        some (closureDartEnd T m ((toPD (Sliced.closure T m)).slotDart o (e c, k))) := by
  have hW : IsSliced (Sliced.closure T m) 0 0 := isSliced_closure_of_isSliced hT.1
  have hedge := hT.edgeFun_closure
  obtain ⟨cs, hcs⟩ : ∃ cs, ((wordPieces 0 T).filter fun P => P.kind.isCross) = cs := ⟨_, rfl⟩
  obtain ⟨e, he⟩ := exists_crossingEquiv (m := m) hcs
  have hfol := hT.followed_framedClosure
  have hmem : ∀ P ∈ (wordPieces 0 T).filter fun P => P.kind.isCross,
      P.Mem T ∧ P.Mem (Sliced.closure T m) ∧ P.kind.isCross = true := fun P hP => by
    obtain ⟨h₁, h₂⟩ := List.mem_filter.1 hP
    have := mem_of_mem_wordPieces h₁
    exact ⟨this, by rwa [Piece.Mem, closure_getElem?_of_lt T m this.row_lt], h₂⟩
  rw [hcs] at hfol hmem ⊢
  -- the code of the closed word, with its darts at the ends of the crossings
  suffices key : ∀ (Q : PD) (o : Q.Orientation) (f : Q.Dart → ℕ × Bool × ℕ)
      (ec : Fin cs.length ≃ Q.Crossing), Function.Injective f →
      (∀ c : Fin cs.length, f (ec c, 0) = (cs[c.1]'c.2).endOf false 0 ∧
        f (ec c, 1) = (cs[c.1]'c.2).endOf false 1 ∧ f (ec c, 2) = (cs[c.1]'c.2).endOf true 1 ∧
        f (ec c, 3) = (cs[c.1]'c.2).endOf true 0) →
      (∀ d, o.out d = true → f d ∉ forwardEnds T m) →
      (∀ c, Q.oddOver c = isNegEnd (Sliced.closure T m) (f (c, 0))) →
      (∀ d, f (Q.edge d) = walk (Sliced.closure T m) (allEnds (Sliced.closure T m))
        (Sliced.cross (f d))) →
      ∃ e : Fin (hT.toDiagram.framedClosure 0).linkDiagram.numCrossings ≃ Fin Q.numCrossings,
        (∀ c, (Q.toLinkDiagram o).isPositive (e c) =
          (hT.toDiagram.framedClosure 0).linkDiagram.isPositive c) ∧
        (∀ x, Prod.map e id ((hT.toDiagram.framedClosure 0).linkDiagram.edge x) =
          (Q.toLinkDiagram o).edge (Prod.map e id x)) ∧
        ∀ c k, (cs.map fun P => P.slotEnd (pointDir T m) k)[c.1]? =
          some (f (Q.slotDart o (e c, k))) by
    obtain ⟨Q₀, hQ₀⟩ : ∃ Q₀, toPD (Sliced.closure T m) = Q₀ := ⟨_, rfl⟩
    have hval := hQ₀
    rw [toPD_eq] at hval
    dsimp only at hval
    rw [dif_pos ⟨hW, hedge⟩] at hval
    unfold closureDartEnd at ho ⊢
    revert o
    rw [hQ₀]
    subst hval
    intro o ho
    refine key _ o (dartEnd (Sliced.closure T m)) e dartEnd_injective he ho (fun c => ?_)
      (fun d => dartEnd_edgeFun hW d)
    simp [PD.oddOver, PD.overOfOdd, dartEnd]
  clear ho o
  intro Q o f ec hinj hec ho hodd hQedge
  have hpiece : ∀ c : Fin cs.length, Q.isPositiveAt o (ec c) = cs[c.1].isPositive (pointDir T m) ∧
      ∀ k, f (Q.slotDart o (ec c, k)) = cs[c.1].slotEnd (pointDir T m) k := fun c => by
    obtain ⟨h₁, -, h₂⟩ := hmem _ (List.getElem_mem c.2)
    obtain ⟨a, b, p, q⟩ := hec c
    exact hT.slotDart_piece o f (ec c) h₁ h₂ a b p q ho (by rw [hodd, a])
  let D := Q.toLinkDiagram o
  let σ : Fin cs.length × Fin 4 ≃ Fin D.numCrossings × Fin 4 := ec.prodCongr (Equiv.refl _)
  let D₁ : LinkDiagram :=
    { numCrossings := cs.length
      numFreeCircles :=
        ((PartialCode.initial []).addWord (hT.toDiagram.framedClosure 0).slices
          (hT.toDiagram.framedClosure 0).isPath).numFree
      edge := σ.trans (D.edge.trans σ.symm)
      edge_edge := fun x => by simp [D.edge_edge]
      edge_ne := fun x hx => D.edge_ne (σ x) ((Equiv.symm_apply_eq σ).1 hx)
      isPositive := fun c => D.isPositive (ec c)
      edge_outgoing := fun x => by
        have h := D.edge_outgoing (σ x)
        have h' : σ (σ.symm (D.edge (σ x))) = D.edge (σ x) := σ.apply_symm_apply _
        rw [← h'] at h
        exact h }
  have hD₁ : (hT.toDiagram.framedClosure 0).linkDiagram = D₁ := by
    refine linkDiagram_eq_of_joins _ D₁ ?_ rfl fun x => ?_
    · rw [hfol.signs]
      refine List.ext_getElem (by simp [D₁]) fun i h₁ h₂ => ?_
      simp only [List.getElem_map, List.getElem_ofFn]
      exact ((hpiece ⟨i, by simpa using h₁⟩).1).symm
    · obtain ⟨y, hy, hxy, hw⟩ := hfol.walk_eq hW (fun P hP => (hmem P hP).2) (x := (x.1.1, x.2))
        x.1.2
      have hx₁ : x.1.1 < cs.length := x.1.2
      suffices h : D₁.edge x = (⟨y.1, hy⟩, y.2) by rw [h]; exact hxy
      refine σ.injective ?_
      show σ (σ.symm (D.edge (σ x))) = _
      rw [Equiv.apply_symm_apply]
      refine (Q.slotDart o).injective (hinj ?_)
      refine (congrArg f (Q.slotDart_toLinkDiagram_edge o (σ x))).trans ((hQedge _).trans ?_)
      refine ((congrArg (fun z => walk (Sliced.closure T m) (allEnds (Sliced.closure T m))
        (Sliced.cross z)) ?_).trans hw).trans ?_
      · refine ((hpiece x.1).2 x.2).trans ?_
        simp [placeIn, List.getElem?_eq_getElem hx₁]
      · refine Eq.trans ?_ ((hpiece ⟨y.1, hy⟩).2 y.2).symm
        simp [placeIn, hy]
  rw [hD₁]
  refine ⟨ec, fun _ => rfl, fun x => σ.apply_symm_apply _, fun c k => ?_⟩
  have hc : c.1 < cs.length := c.2
  rw [(hpiece c).2 k, List.getElem?_map, List.getElem?_eq_getElem hc]
  rfl

end IsBottomTangle

end Sliced

end Diagram
