import Canon.Bridge.Proofs.Hopf.Ribbon
import Canon.Bridge.Proofs.Hopf.SlotProduct

/-!
# The universal invariants of bottom tangles of the two parts of the library

The universal invariant of a sliced word, the product of the beads read along the components, is
the universal invariant of its bottom tangle diagram.

## Main results

* `Diagram.Sliced.IsBottomTangle.hasLegs_tangleBeads`: every crossing has one leg of each kind.
* `Diagram.Sliced.IsBottomTangle.readFrom_decorate_eq_lift_beadMul`: in any algebra the value
  read from the decorated diagram of a word is the product of its beads.
* `Hopf.IsRibbonElement.universalInvariant_toDiagram`: the two universal invariants are equal.
-/

noncomputable section

open TensorProduct Diagram Diagram.Sliced

namespace Diagram

namespace Sliced

/-- Two pieces of a word at one place are one piece. -/
theorem Piece.Mem.eq_of_key_eq {T : List (List Elementary)} {P Q : Piece} (hP : P.Mem T)
    (hQ : Q.Mem T) (h : P.key = Q.key) : P = Q := by
  obtain ⟨j, s₁, e, s₂⟩ := P
  obtain ⟨j', s₁', e', s₂'⟩ := Q
  simp only [Piece.key, Prod.mk.injEq] at h
  obtain ⟨rfl, hlen⟩ := h
  obtain ⟨rfl, hcons⟩ := List.append_inj (Option.some.inj (hP.symm.trans hQ)) hlen
  obtain ⟨rfl, rfl⟩ := List.cons.inj hcons
  rfl

/-- An end of a piece of a word is an end of a piece with its neighbours in the row. -/
theorem IsEnd.exists_piece_endOf {T : List (List Elementary)} {z : ℕ × Bool × ℕ} (hz : IsEnd T z) :
    ∃ (P : Piece) (side : Bool) (loc : ℕ),
      P.Mem T ∧ loc < P.kind.ends side ∧ z = P.endOf side loc := by
  obtain ⟨s₁, s₂, e, loc, hrow, hzeq, hloc⟩ := hz.exists_row
  refine ⟨⟨z.1, s₁, e, s₂⟩, z.2.1, loc, hrow, hloc, ?_⟩
  exact Prod.ext rfl (Prod.ext rfl hzeq)

namespace IsBottomTangle

variable {T : List (List Elementary)} {n : ℕ}

/-- An entrance on a component is a forward end and an end of a piece of the word. -/
theorem isEnd_of_mem_orbit (hT : IsBottomTangle T n) {i : ℕ} (hi : i < n) {x : ℕ × Bool × ℕ}
    (hx : x ∈ orbit T (T.length - 1, false, 2 * i + 1)) : IsEnd T x := by
  have hlt := (hT.isSegment_orbit hi).lt_length hx
  have hE := hT.isEnd_of_mem_forwardEnds (z := x) (List.mem_flatMap.2
    ⟨_, List.mem_map_of_mem (List.mem_range.2 hi), by
      rw [hT.orbit_closure_eq_append hi]; exact List.mem_append_left _ hx⟩)
  rwa [IsEnd, layer_closure_of_lt T n hlt] at hE

/-- The beads of the components. -/
theorem tangleBeads_eq_ofFn (T : List (List Elementary)) (n : ℕ) :
    Hopf.tangleBeads T n = List.ofFn fun i : Fin n =>
      ((orbit T (T.length - 1, false, 2 * i.1 + 1)).flatMap (Hopf.tangleBeadAt T)).reverse :=
  List.ext_getElem (by simp [Hopf.tangleBeads]) fun j h₁ h₂ => by simp [Hopf.tangleBeads]

/-- A bead of a leg comes from a crossing of the word. -/
theorem exists_piece_of_mem_beadSlots (hT : IsBottomTangle T n) {i : ℕ} {c : ℕ × ℕ}
    {second inv anti : Bool}
    (h : (i, Sum.inl (c, second, inv, anti)) ∈ Hopf.beadSlots (Hopf.tangleBeads T n)) :
    ∃ P ∈ wordPieces 0 T, P.key = c ∧
      P.kind = if inv then Elementary.crossNeg else Elementary.crossPos := by
  obtain ⟨⟨l, j⟩, hlj, hb⟩ := List.mem_flatMap.1 h
  obtain ⟨b, hb, hbi⟩ := List.mem_map.1 hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbi
  have hl : l ∈ Hopf.tangleBeads T n := by
    rw [(List.mem_zipIdx hlj).2.2]
    exact List.getElem_mem _
  rw [tangleBeads_eq_ofFn, List.mem_ofFn] at hl
  obtain ⟨i, rfl⟩ := hl
  rw [List.mem_reverse, List.mem_flatMap] at hb
  obtain ⟨x, hx, hb⟩ := hb
  obtain ⟨P, side, loc, hP, hloc, rfl⟩ := (hT.isEnd_of_mem_orbit i.2 hx).exists_piece_endOf
  refine ⟨P, ?_, ?_⟩
  · simpa using mem_wordPieces_of_getElem? (j := 0) hP
  · simp only [Hopf.tangleBeadAt, hP.pieceAt_endOf hloc] at hb
    obtain ⟨row, s₁, e, s₂⟩ := P
    cases e <;> rcases loc with _ | loc <;> simp [Piece.endOf] at hb <;>
      obtain ⟨rfl, -, rfl, -⟩ := hb <;> exact ⟨rfl, rfl⟩

/-- The components pass each strand of each crossing once. -/
theorem hasLegs_tangleBeads (hT : IsBottomTangle T n) {P : Piece} (hP : P.Mem T)
    (hk : P.kind.isCross = true) :
    Hopf.HasLegs (Hopf.beadSlots (Hopf.tangleBeads T n)) P.key := by
  intro second
  -- the strand that gives the leg
  obtain ⟨loc, hloc, hsel⟩ : ∃ loc, loc < P.kind.ends false ∧
      ∀ side loc', loc' < P.kind.ends side →
        (P.kind.over (side, loc') = second ↔
          (side, loc') = (false, loc) ∨ (side, loc') = P.kind.through (false, loc)) := by
    obtain ⟨row, s₁, e, s₂⟩ := P
    refine ⟨if e.over (false, 0) = second then 0 else 1, ?_, fun side loc' hl => ?_⟩
    · cases e <;> simp [Elementary.isCross, Elementary.ends] at hk ⊢ <;> split_ifs <;> omega
    · cases e <;> simp [Elementary.isCross, Elementary.ends] at hk hl ⊢ <;>
        obtain rfl | rfl : loc' = 0 ∨ loc' = 1 := by omega
      all_goals cases second <;> cases side <;>
        simp [Elementary.over, Elementary.through]
  set y := P.endOf false loc with hy
  have hyE := hP.isEnd (side := false) hloc
  -- a leg of the crossing at an entrance
  let p : ℕ × Bool × ℕ → Bool := fun x =>
    (Hopf.tangleBeadAt T x).any fun b => Hopf.isLeg P.key second (0, b)
  have hp : ∀ x, IsEnd T x → (p x = true ↔ x = y ∨ x = Sliced.exit T y) := by
    intro x hx
    rw [hy, hP.exit_endOf hloc]
    obtain ⟨Q, side, loc', hQ, hl', rfl⟩ := hx.exists_piece_endOf
    simp only [p, Hopf.tangleBeadAt, hQ.pieceAt_endOf hl']
    by_cases hQP : Q = P
    · subst hQP
      have := hsel side loc' hl'
      obtain ⟨row, s₁, e, s₂⟩ := Q
      cases e <;> simp [Elementary.isCross] at hk <;>
        simp [Hopf.isLeg, Piece.endOf, Piece.key] at this ⊢ <;> rw [this] <;>
        constructor <;> intro h <;> rcases h with h | h
      all_goals first
        | (left; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩)
        | (right; obtain ⟨h₁, h₂⟩ := Prod.mk.inj h; rw [h₁, h₂]; exact ⟨rfl, rfl⟩)
        | (left; obtain ⟨rfl, h₂⟩ := h; exact ⟨rfl, by omega⟩)
        | (right; obtain ⟨h₁, h₂⟩ := h; subst h₁; exact Prod.ext rfl (by omega))
    · have hne : Q.key ≠ P.key := fun e => hQP (hQ.eq_of_key_eq hP e)
      have hend : ∀ s l, l < P.kind.ends s → Q.endOf side loc' ≠ P.endOf s l := by
        intro s l hl e
        obtain ⟨h₁, h₂⟩ : pieceAt T (P.endOf s l) = some (Q.left.length, Q.kind, loc') ∧
            Q.row = P.row := ⟨e ▸ hQ.pieceAt_endOf hl', congrArg (fun z => z.1) e⟩
        rw [hP.pieceAt_endOf hl] at h₁
        simp only [Option.some.injEq, Prod.mk.injEq] at h₁
        exact hne (Prod.ext h₂ h₁.1.symm)
      have hthrough : (P.kind.through (false, loc)).2 <
          P.kind.ends (P.kind.through (false, loc)).1 := by
        obtain ⟨row, s₁, e, s₂⟩ := P
        cases e <;> simp [Elementary.isCross] at hk <;>
          simp [Elementary.ends, Elementary.through] at hloc ⊢
      constructor
      · intro h
        obtain ⟨row, s₁, e, s₂⟩ := Q
        cases e <;> rcases loc' with _ | l <;>
          simp [Hopf.isLeg, Piece.endOf] at h <;> exact absurd h.1 (by simpa [Piece.key] using hne)
      · rintro (h | h)
        exacts [absurd h (hend _ _ hloc), absurd h (hend _ _ hthrough)]
  have hsub : ∀ i < n, ∀ x ∈ orbit T (T.length - 1, false, 2 * i + 1),
      (Hopf.tangleBeadAt T x).countP (fun b => Hopf.isLeg P.key second (0, b)) =
        if p x then 1 else 0 := by
    intro i hi x _
    show _ = if List.any (Hopf.tangleBeadAt T x) _ then 1 else 0
    have : (Hopf.tangleBeadAt T x).length ≤ 1 := by
      unfold Hopf.tangleBeadAt
      split <;> simp
    rcases hb : Hopf.tangleBeadAt T x with _ | ⟨b, _ | ⟨b', l⟩⟩
    · simp
    · by_cases hbl : Hopf.isLeg P.key second (0, b) <;> simp [hbl]
    · rw [hb] at this; simp at this
  -- count on the components and in the closure
  have hslots : (Hopf.beadSlots (Hopf.tangleBeads T n)).map Prod.snd =
      (Hopf.tangleBeads T n).flatten := by
    simp [Hopf.beadSlots, Function.comp_def, List.flatMap_def]
  have hbase := hT.forward_basePoints.countP_orbit (hyE.closure n)
  have hex : Sliced.exit (Sliced.closure T n) y = Sliced.exit T y := by
    unfold Sliced.exit
    rw [layer_closure_of_lt T n (show y.1 < T.length from hP.row_lt)]
  rw [hex] at hbase
  rw [← hbase, show Hopf.isLeg P.key second =
      (fun b => Hopf.isLeg P.key second (0, b)) ∘ Prod.snd from
    funext fun ⟨_, b⟩ => by rcases b with ⟨_, _, _, _⟩ | _ <;> rfl,
    ← List.countP_map, hslots, tangleBeads_eq_ofFn, List.countP_flatten, List.map_ofFn,
    List.flatMap_map, List.countP_flatMap, List.ofFn_eq_map,
    ← List.map_coe_finRange_eq_range, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp_apply, List.countP_reverse, List.countP_flatMap]
  rw [hT.orbit_closure_eq_append i.2, List.countP_append,
    (List.countP_eq_zero (l := [(T.length, true, 2 * i.1)])).2 (fun x hx => ?_), Nat.add_zero]
  · refine Eq.trans (congrArg List.sum
      (List.map_congr_left (g := fun x => if p x then 1 else 0) (hsub i i.2))) ?_
    have hcount : ∀ l : List (ℕ × Bool × ℕ),
        (l.map fun x => if p x then 1 else 0).sum = l.countP p := fun l => by
      induction l with
      | nil => rfl
      | cons a l ih => by_cases ha : p a <;> simp [ha, ih, Nat.add_comm]
    rw [hcount]
    exact List.countP_congr fun x hx => by
      simpa using hp x (hT.isEnd_of_mem_orbit i.2 hx)
  · obtain rfl := List.mem_singleton.1 hx
    have h₁ : y.1 = P.row := rfl
    have h₂ : (Sliced.exit T y).1 = P.row := rfl
    have hrow := hP.row_lt
    simp only [decide_eq_true_eq]
    rintro (e | e) <;> replace e := congrArg Prod.fst e
    · exact absurd (e.trans h₁ : T.length = P.row) (by omega)
    · exact absurd (e.trans h₂ : T.length = P.row) (by omega)

end IsBottomTangle

end Sliced

end Diagram

namespace Diagram.Sliced.IsBottomTangle

/-- In any algebra, with any map on the strands that point up, the value read from the decorated
diagram of a word is the product of its beads along the components. -/
theorem readFrom_decorate_eq_lift_beadMul {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {w : List (List Elementary)} {n : ℕ} (hT : IsBottomTangle w n) (D : BeadData k A)
    (R Rinv : A ⊗[k] A) :
    PiTensorProduct.reindex k (fun _ => A)
        (Equiv.ofBijective _ hT.toDiagram.bijective_component).symm
        (PiTensorProduct.map (fun _ => Canon.BeadCalculus.readFrom 0)
          (Canon.BeadCalculus.decorate D.leg (fun o => if o then R else Rinv) D.cup D.cap
            hT.toDiagram.diagram)) =
      PiTensorProduct.lift
        (Hopf.beadMul k D.twist n (Hopf.beadSlots (Hopf.tangleBeads w n)).length
          (Hopf.beadSlots (Hopf.tangleBeads w n)))
        (List.ofFn (Hopf.slotElement k R Rinv D.minBead D.maxBead
          (Hopf.beadSlots (Hopf.tangleBeads w n)).length
          (Hopf.beadSlots (Hopf.tangleBeads w n)))).prod := by
  classical
  obtain ⟨S₁, hS₁⟩ := TensorProduct.exists_finset R
  obtain ⟨S₂, hS₂⟩ := TensorProduct.exists_finset Rinv
  let S : Bool → Finset (A × A) := fun o => if o then S₁ else S₂
  have hxy : ∀ o, (if o then R else Rinv) = ∑ e ∈ S o, e.1 ⊗ₜ[k] e.2 := fun o => by
    cases o
    exacts [hS₂, hS₁]
  rw [hT.readFrom_decorate_toDiagram D _ S (fun _ e => e.1) (fun _ e => e.2) hxy (fun _ => (0, 0)),
    IsBottomTangle.tangleBeads_eq_ofFn,
    Hopf.lift_beadMul_eq_keySum R Rinv _ S (fun _ e => e.1) (fun _ e => e.2)
      hS₁ hS₂ (wordPieces 0 w) (nodup_key_wordPieces w 0) (fun P hP hk => by
        rw [← IsBottomTangle.tangleBeads_eq_ofFn]
        exact hT.hasLegs_tangleBeads (mem_of_mem_wordPieces hP) hk)
      (fun i c s inv a h => hT.exists_piece_of_mem_beadSlots
        (by rwa [IsBottomTangle.tangleBeads_eq_ofFn])) (fun _ => (0, 0))]
  refine congrArg (keySum S _ _ _ · _) (funext fun φ => congrArg _ (funext fun i => ?_))
  rw [Canon.BeadCalculus.readFrom_zero, BeadData.word, AlgHom.toLinearMap_apply, map_list_prod,
    List.map_map]
  generalize (orbit w (w.length - 1, false, 2 * i.1 + 1)) = l
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.reverse_cons, List.flatMap_cons, List.reverse_append, List.map_append,
      List.map_append, List.prod_append, List.prod_append, ih]
    congr 1
    simp only [BeadData.lit, Hopf.tangleBeadAt, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Function.comp_apply]
    rcases pieceAt w x with _ | ⟨p, e, loc⟩
    · simp
    · cases e <;> rcases loc with _ | loc <;>
        simp [BeadData.leg, Hopf.beadValue]

end Diagram.Sliced.IsBottomTangle

namespace Hopf

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- The universal invariant of the bottom tangle diagram of a word is the universal invariant of
the word. -/
theorem IsRibbonElement.universalInvariant_toDiagram (hv : IsRibbonElement k R v)
    {w : List (List Elementary)} {n : ℕ} (hT : IsBottomTangle w n) :
    Canon.universalInvariant hv.toOther hT.toDiagram = universalInvariant k R v w n := by
  have hinv : Ring.inverse R = ((hv.toOther.isUniversalRMatrix.isUnit.unit⁻¹ : (A ⊗[k] A)ˣ) :
      A ⊗[k] A) := Ring.inverse_of_isUnit _
  have hcr : Canon.BeadCalculus.crossingElement hv.toOther =
      fun o => if o then R else Ring.inverse R := funext fun o => by
    cases o
    · exact hinv.symm
    · rfl
  have hG := balancingElement_eq_balancedElement hv
  have hGinv : Ring.inverse (Canon.balancedElement hv.toOther) =
      HopfAlgebra.antipode k (Canon.balancedElement hv.toOther) := by
    have h := (Canon.isPivotalElement_balancedElement hv.toOther).isGroupLikeElem
    exact ringInverse_eq_of_mul_eq_one h.mul_antipode_cancel h.antipode_mul_cancel
  rw [universalInvariant_of_isBottomTangle R v hT]
  refine Eq.trans ?_ ((hT.readFrom_decorate_eq_lift_beadMul (BeadData.ofRibbon hv.toOther) R
    (Ring.inverse R)).trans ?_)
  · rw [← hcr]; rfl
  · simp only [beadProduct, BeadData.ofRibbon, hG, hGinv]

end Hopf

end
