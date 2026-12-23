import Canon.Bridge.Proofs.Diagram.CodeInvariants
import Canon.Bridge.Proofs.Diagram.SlotMatch
import Canon.Lemmas.LinkPoly.CableIso
import Canon.LinkPoly.MultiBracket
import Canon.Other.Proofs.Knot.Diagram.Cable
import Canon.Other.Proofs.Lemmas.Knot.Cable.Symmetry
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.ComponentVisits

/-!
# Cables of a diagram in the two kinds of code

`Canon.LinkDiagram.cable` builds the blackboard cable from the visits of the crossings in the order
of travel, `Diagram.PD.cable` from grids of crossings on the darts. If a matching of slots with
darts says that two codes draw one picture, then the same holds of their cables with equal numbers
of parallels, so the Kauffman brackets of the cables agree.

* `Diagram.PD.SlotMatch.cable`: the matching of the two cables.
* `Diagram.PD.SlotMatch.bracketAt_cable`: their brackets agree.
* `Diagram.PD.bracketAt_cable_of_componentEquiv`: the case of `Diagram.PD.toLinkDiagram`.
-/

noncomputable section

open Canon.LinkDiagram

namespace Diagram.PD.SlotMatch

/-- The edges of a code given by a successor of visits, read on relabelled visits. -/
theorem slotEquiv_prodCongr_edge {k : ℕ} (free : ℕ) (pos : Fin k → Bool) {W : Type*}
    (n : Fin k × Bool ≃ W) (σ : Equiv.Perm W) (y : Fin k × Fin 4) :
    (slotEquiv pos).trans (n.prodCongr (Equiv.refl Bool))
        ((ofSuccessor pos free (n.trans (σ.trans n.symm))).edge y) =
      if ((slotEquiv pos).trans (n.prodCongr (Equiv.refl Bool)) y).2 then
        (σ ((slotEquiv pos).trans (n.prodCongr (Equiv.refl Bool)) y).1, false)
      else (σ.symm ((slotEquiv pos).trans (n.prodCongr (Equiv.refl Bool)) y).1, true) := by
  obtain ⟨⟨v, o⟩, rfl⟩ := (slotEquiv pos).symm.surjective y
  show (slotEquiv pos).trans _ ((slotEquiv pos).symm
    (endSwap (n.trans (σ.trans n.symm)) (slotEquiv pos ((slotEquiv pos).symm (v, o))))) = _
  cases o <;> simp [endSwap]

variable {D : Canon.LinkDiagram} {P : PD} (M : SlotMatch D.toUnorientedDiagram P)

/-- The dart by which a visit enters its crossing. -/
def inDart (v : Fin D.numCrossings × Bool) : P.Dart := M.dart (v.1, D.inSlot v.1 v.2)

/-- The dart by which a visit leaves its crossing. -/
def outDart (v : Fin D.numCrossings × Bool) : P.Dart := M.dart (v.1, D.outSlot v.1 v.2)

/-- The dart opposite to the entering one leaves. -/
theorem opp_inDart (v : Fin D.numCrossings × Bool) : P.opp (M.inDart v) = M.outDart v := by
  rw [inDart, ← M.dart_opposite]
  refine congrArg M.dart (Prod.ext rfl ?_)
  obtain ⟨c, b⟩ := v
  cases b <;> cases h : D.isPositive c <;>
    simp [Canon.UnorientedDiagram.opposite, inSlot, outSlot, h]

/-- The dart opposite to the leaving one enters. -/
theorem opp_outDart (v : Fin D.numCrossings × Bool) : P.opp (M.outDart v) = M.inDart v := by
  rw [← M.opp_inDart, P.opp_opp]

/-- The arc that leaves a visit arrives at the next visit. -/
theorem edge_outDart (v : Fin D.numCrossings × Bool) :
    P.edge (M.outDart v) = M.inDart (D.nextVisit v) := by
  rw [outDart, ← M.dart_edge]
  exact congrArg M.dart (D.edge_outSlot v.1 v.2)

/-- The entering dart is over exactly on an upper visit. -/
theorem isOver_inDart (v : Fin D.numCrossings × Bool) : P.isOver (M.inDart v) = v.2 := by
  rw [inDart, M.isOver_dart]
  obtain ⟨c, b⟩ := v
  cases b <;> cases h : D.isPositive c <;> simp [inSlot, h]

/-- The leaving dart is over exactly on an upper visit. -/
theorem isOver_outDart (v : Fin D.numCrossings × Bool) : P.isOver (M.outDart v) = v.2 := by
  rw [outDart, M.isOver_dart]
  obtain ⟨c, b⟩ := v
  cases b <;> cases h : D.isPositive c <;> simp [outSlot, h]

variable (ι : D.Component ≃ P.Component)
  (hι : ∀ x, ι (D.componentOf x) = P.componentOf (M.dart x)) (m : P.Component → ℕ)

include hι in
/-- The number of parallels of the strand of a slot is that of its visit. -/
theorem strandMult_dart (x : Fin D.numCrossings × Fin 4) :
    P.strandMult m (M.dart x) = D.strandCopies (fun i => m (ι i)) (D.visitOfSlot x) := by
  show m _ = m (ι (D.componentAt _))
  rw [D.componentAt_visitOfSlot, hι]

include hι in
/-- The strand of an entering dart has the multiplicity of its component. -/
theorem strandMult_inDart (v : Fin D.numCrossings × Bool) :
    P.strandMult m (M.inDart v) = D.strandCopies (fun i => m (ι i)) v := by
  rw [inDart, M.strandMult_dart ι hι, D.visitOfSlot_inSlot]

include hι in
/-- The strand of a leaving dart has the multiplicity of its component. -/
theorem strandMult_outDart (v : Fin D.numCrossings × Bool) :
    P.strandMult m (M.outDart v) = D.strandCopies (fun i => m (ι i)) v := by
  rw [outDart, M.strandMult_dart ι hι, D.visitOfSlot_outSlot]

include hι in
/-- The strand crossed at a dart has as many parallels as the other visit of its crossing. -/
theorem strandMult_rot_dart (x : Fin D.numCrossings × Fin 4) :
    P.strandMult m (P.rot (M.dart x)) = D.crossedCopies (fun i => m (ι i)) (D.visitOfSlot x) := by
  rw [← M.dart_turn, M.strandMult_dart ι hι]
  show _ = D.strandCopies (fun i => m (ι i)) (x.1, !(D.visitOfSlot x).2)
  congr 1
  refine Prod.ext rfl ?_
  have h : ∀ s : Fin 4, (![false, true, false, true] : Fin 4 → Bool) (s + 1) =
      !((![false, true, false, true] : Fin 4 → Bool) s) := by decide
  exact h x.2

include hι in
/-- A crossing is kept in the cable when both its visits have a parallel. -/
theorem inCable_iff (v : Fin D.numCrossings × Bool) :
    P.InCable m (M.inDart v).1 ↔ 0 < D.strandCopies (fun i => m (ι i)) v ∧ 0 < D.crossedCopies
        (fun i => m (ι i)) v := by
  rw [← M.strandMult_inDart ι hι m v, show D.crossedCopies (fun i => m (ι i)) v =
    P.strandMult m (P.rot (M.inDart v)) by
      rw [inDart, M.strandMult_rot_dart ι hι, D.visitOfSlot_inSlot]]
  generalize M.inDart v = d
  obtain ⟨c, i⟩ := d
  have e2 := P.strandMult_two m c
  have e3 := P.strandMult_three m c
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have a12 : (1 : ZMod 4) + 1 = 2 := rfl
  have a23 : (2 : ZMod 4) + 1 = 3 := rfl
  have a30 : (3 : ZMod 4) + 1 = 0 := rfl
  rcases hi i with rfl | rfl | rfl | rfl <;>
    simp only [InCable, PD.rot, zero_add, a12, a23, a30, e2, e3] <;> omega

/-- Steps along the strands of the darts follow the visits. -/
theorem iterate_strandStep_outDart (v : Fin D.numCrossings × Bool) (k : ℕ) :
    P.strandStep^[k] (M.outDart v) = M.outDart (D.nextVisit^[k] v) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, strandStep, M.edge_outDart,
      M.opp_inDart]

include hι in
/-- The next crossing kept in the cable is the next crossing at which something is crossed. -/
theorem nextInCable_outDart (v : {v // 0 < D.crossedCopies (fun i => m (ι i)) v})
    (hv : 0 < D.strandCopies (fun i => m (ι i)) v.1) :
    P.nextInCable m (M.outDart v.1) = M.inDart (D.nextCrossed (fun i => m (ι i)) v).1 := by
  let p : Fin D.numCrossings × Bool → Prop := fun u => 0 < D.crossedCopies (fun i => m (ι i)) u
  let t := returnTime D.nextVisit p v.1
  have hcop : ∀ k, D.strandCopies (fun i => m (ι i)) (D.nextVisit^[k] v.1) = D.strandCopies
      (fun i => m (ι i)) v.1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (congrArg (fun i => m (ι i)) (D.componentAt_nextVisit _)).trans ih
  have hspec := returnTime_spec D.nextVisit p v.2
  have hedge : ∀ k, P.edge (P.strandStep^[k] (M.outDart v.1)) =
      M.inDart (D.nextVisit^[k + 1] v.1) := fun k => by
    rw [M.iterate_strandStep_outDart, M.edge_outDart, Function.iterate_succ_apply']
  have hle : t ≤ 4 * P.numCrossings := by
    have h : t ≤ (List.range (Fintype.card (Fin D.numCrossings × Bool))).length :=
      List.findIdx_le_length
    have e : P.numCrossings = D.numCrossings := by
      simpa using (Fintype.card_congr M.crossingEquiv).symm
    simp only [List.length_range, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
    omega
  rw [nextInCable, P.nextInCableAux_eq m t _ _ hle, hedge]
  · rfl
  · intro s hs h
    rw [hedge, M.inCable_iff ι hι] at h
    exact hspec.2 s hs h.2
  · rw [hedge, M.inCable_iff ι hι, hcop]
    exact ⟨hv, hspec.1⟩

/-- The coordinates along the sides of the grids of the end by which a visit of the cable leaves
(`true`) or enters (`false`) its crossing. -/
def endCoord : D.CableVisit (fun i => m (ι i)) × Bool → P.Dart × ℕ × ℕ
  | (w, true) => (M.outDart w.1, if w.1.2 then D.strandCopies (fun i => m (ι i)) w.1 - 1 - w.2.1
      else w.2.1,
      D.crossedCopies (fun i => m (ι i)) w.1 - 1 - w.2.2)
  | (w, false) => (M.inDart w.1, if w.1.2 then (w.2.1 : ℕ) else D.strandCopies (fun i => m (ι i))
      w.1 - 1 - w.2.1,
      w.2.2)

/-- The visit of the cable at a slot, and whether the slot is left. -/
def visitEnd : Fin (D.cable (fun i => m (ι i))).numCrossings × Fin 4 ≃ D.CableVisit
    (fun i => m (ι i)) × Bool :=
  (slotEquiv fun x => D.isPositive ((D.cableNumbering (fun i => m (ι i))).symm x).1).trans
    ((((D.cableNumbering (fun i => m (ι i))).symm.prodCongr (Equiv.refl Bool)).trans
      (D.cableVisitEquiv (fun i => m (ι i)))).prodCongr (Equiv.refl Bool))

/-- An edge of the cable leads from a visit to the following one. -/
theorem visitEnd_edge (y : Fin (D.cable (fun i => m (ι i))).numCrossings × Fin 4) :
    visitEnd ι m ((D.cable (fun i => m (ι i))).edge y) =
      if (visitEnd ι m y).2 then (D.cableSuccessor (fun i => m (ι i)) (visitEnd ι m y).1, false)
      else ((D.cableSuccessor (fun i => m (ι i))).symm (visitEnd ι m y).1, true) :=
  slotEquiv_prodCongr_edge _ _
    (((D.cableNumbering (fun i => m (ι i))).symm.prodCongr (Equiv.refl Bool)).trans
        (D.cableVisitEquiv (fun i => m (ι i))))
    (D.cableSuccessor (fun i => m (ι i))) y

include hι in
/-- The coordinates of the ends of the cable occur among those of the cable of darts. -/
theorem exists_cableCoord_eq (e : D.CableVisit (fun i => m (ι i)) × Bool) :
    ∃ x, P.cableCoord m x = M.endCoord ι m e := by
  refine (P.mem_range_cableCoord m _).2 ?_
  obtain ⟨⟨⟨c, b⟩, k, p⟩, o⟩ := e
  have hk := k.isLt
  have hp := p.isLt
  have hin := M.strandMult_rot_dart ι hι m (c, D.inSlot c b)
  have hout := M.strandMult_rot_dart ι hι m (c, D.outSlot c b)
  rw [D.visitOfSlot_inSlot] at hin
  rw [D.visitOfSlot_outSlot] at hout
  cases o <;> simp only [endCoord, strandMult_smooth, inDart, outDart] <;>
    simp only [hin, hout, M.strandMult_dart ι hι m, D.visitOfSlot_inSlot, D.visitOfSlot_outSlot,
      crossedCopies] at hk hp ⊢ <;>
    (split_ifs <;> omega)

/-- Different ends have different coordinates. -/
theorem endCoord_injective : Function.Injective (M.endCoord ι m) := by
  rintro ⟨⟨v, k, p⟩, o⟩ ⟨⟨v', k', p'⟩, o'⟩ h
  have hd := congrArg Prod.fst h
  have hr := congrArg (fun z => z.2.1) h
  have hs := congrArg (fun z => z.2.2) h
  obtain ⟨rfl, rfl⟩ : v = v' ∧ o = o' := by
    have hd' : M.dart (v.1, if o then D.outSlot v.1 v.2 else D.inSlot v.1 v.2) =
        M.dart (v'.1, if o' then D.outSlot v'.1 v'.2 else D.inSlot v'.1 v'.2) := by
      cases o <;> cases o' <;> exact hd
    have he := M.dart.injective hd'
    constructor
    · have := congrArg D.visitOfSlot he
      cases o <;> cases o' <;> simpa [visitOfSlot_inSlot, visitOfSlot_outSlot] using this
    · have := congrArg D.isOutgoing he
      cases o <;> cases o' <;> simp [isOutgoing_inSlot, isOutgoing_outSlot] at this ⊢
  have hk := k.isLt
  have hk' := k'.isLt
  have hp := p.isLt
  have hp' := p'.isLt
  refine Prod.ext (D.cableVisit_ext (fun i => m (ι i)) rfl ?_ ?_) rfl <;> dsimp only <;>
    (cases o <;> simp only [endCoord] at hr hs <;> first | omega | (split_ifs at hr <;> omega))

/-- The dart of the cable with the coordinates of a slot of the cable of the oriented code. -/
def cableDartFun (y : Fin (D.cable (fun i => m (ι i))).numCrossings × Fin 4) : (P.cable m).Dart :=
  (M.exists_cableCoord_eq ι hι m (visitEnd ι m y)).choose

/-- The matching dart has the coordinates of its end. -/
theorem cableCoord_cableDartFun (y : Fin (D.cable (fun i => m (ι i))).numCrossings × Fin 4) :
    P.cableCoord m (M.cableDartFun ι hι m y) = M.endCoord ι m (visitEnd ι m y) :=
  (M.exists_cableCoord_eq ι hι m _).choose_spec

/-- The darts of the two cables are matched bijectively. -/
theorem cableDartFun_bijective : Function.Bijective (M.cableDartFun ι hι m) := by
  refine ⟨fun y y' h => (visitEnd ι m).injective (M.endCoord_injective ι m ?_), fun x => ?_⟩
  · rw [← M.cableCoord_cableDartFun ι hι, ← M.cableCoord_cableDartFun ι hι, h]
  have hx := (P.mem_range_cableCoord m (P.cableCoord m x)).1 ⟨x, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, M.endCoord ι m z = P.cableCoord m x := by
    generalize P.cableCoord m x = q at hx ⊢
    obtain ⟨d, r, s⟩ := q
    obtain ⟨z, rfl⟩ := M.dart.surjective d
    rw [strandMult_smooth, M.strandMult_rot_dart ι hι, M.strandMult_dart ι hι] at hx
    dsimp only at hx
    have hout := D.eq_slot_of_isOutgoing z
    set v := D.visitOfSlot z with hv
    cases ho : D.isOutgoing z <;> rw [ho] at hout
    · refine ⟨(⟨v, ⟨if v.2 then r else D.strandCopies (fun i => m (ι i)) v - 1 - r, by split_ifs
          <;> omega⟩,
        ⟨s, hx.2⟩⟩, false), ?_⟩
      refine Prod.ext (congrArg M.dart hout.symm) (Prod.ext ?_ rfl)
      simp only [endCoord]
      split_ifs <;> omega
    · refine ⟨(⟨v, ⟨if v.2 then D.strandCopies (fun i => m (ι i)) v - 1 - r else r, by split_ifs
          <;> omega⟩,
        ⟨D.crossedCopies (fun i => m (ι i)) v - 1 - s, by omega⟩⟩, true), ?_⟩
      refine Prod.ext (congrArg M.dart hout.symm) (Prod.ext ?_ ?_)
      · simp only [endCoord]
        split_ifs <;> omega
      · simp only [endCoord]
        omega
  refine ⟨(visitEnd ι m).symm z, P.cableCoord_injective m ?_⟩
  rw [M.cableCoord_cableDartFun, Equiv.apply_symm_apply, hz]

include hι in
/-- The arc of the cable at the end by which a visit leaves arrives at the next visit. -/
theorem cableCoord_edge_out (x : (P.cable m).Dart) (w : D.CableVisit (fun i => m (ι i)))
    (hx : P.cableCoord m x = M.endCoord ι m (w, true)) :
    P.cableCoord m ((P.cable m).edge x) = M.endCoord ι m
        (D.cableSuccessor (fun i => m (ι i)) w, false) := by
  obtain ⟨v, k, p⟩ := w
  have hk := k.isLt
  have hp := p.isLt
  have hS := M.strandMult_outDart ι hι m v
  by_cases h : (p : ℕ) + 1 < D.crossedCopies (fun i => m (ι i)) v
  · have hs : (P.cableCoord m x).2.2 ≠ 0 := by rw [hx]; simp only [endCoord]; omega
    rw [P.cableCoord_edge_of_ne_zero m x hs, hx]
    obtain ⟨c, b⟩ := v
    have hσ : D.cableSuccessor (fun i => m (ι i)) ⟨(c, b), k, p⟩ = ⟨(c, b), k, ⟨p + 1, h⟩⟩ :=
        dif_pos h
    rw [hσ]
    have hrot := M.strandMult_rot_dart ι hι m (c, D.outSlot c b)
    rw [D.visitOfSlot_outSlot] at hrot
    simp only [endCoord, M.opp_outDart, strandMult_smooth, hS]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only
    · split_ifs <;> omega
    · rw [outDart, hrot]; omega
  · have hs : (P.cableCoord m x).2.2 = 0 := by rw [hx]; simp only [endCoord]; omega
    rw [P.cableCoord_edge_of_eq_zero m x hs, hx]
    have hσ : D.cableSuccessor (fun i => m (ι i)) ⟨v, k, p⟩ =
        ⟨(D.nextCrossed (fun i => m (ι i)) ⟨v, p.pos⟩).1,
        Fin.cast (D.strandCopies_nextCrossed (fun i => m (ι i)) _).symm k,
        ⟨0, (D.nextCrossed (fun i => m (ι i)) ⟨v, p.pos⟩).2⟩⟩ := dif_neg h
    rw [hσ]
    have hn := M.nextInCable_outDart ι hι m ⟨v, p.pos⟩ k.pos
    have hS' := D.strandCopies_nextCrossed (fun i => m (ι i)) ⟨v, p.pos⟩
    simp only [endCoord, Fin.val_cast, hn, hS, hS', M.isOver_inDart, M.isOver_outDart]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    dsimp only
    rcases v with ⟨c, _ | _⟩ <;> cases (D.nextCrossed (fun i => m (ι i)) _).1.2 <;>
      simp only [if_true, if_false, Bool.false_eq_true, Bool.true_eq_false] <;> omega

/-- The arcs of the two cables agree. -/
theorem cableDartFun_edge (y : Fin (D.cable (fun i => m (ι i))).numCrossings × Fin 4) :
    M.cableDartFun ι hι m ((D.cable (fun i => m (ι i))).edge y) = (P.cable m).edge
        (M.cableDartFun ι hι m y) := by
  have out : ∀ z, (visitEnd ι m z).2 = true →
      M.cableDartFun ι hι m ((D.cable (fun i => m (ι i))).edge z) = (P.cable m).edge
          (M.cableDartFun ι hι m z) := by
    intro z hz
    refine P.cableCoord_injective m ?_
    rw [M.cableCoord_cableDartFun, visitEnd_edge, if_pos hz]
    refine (M.cableCoord_edge_out ι hι m _ _ ?_).symm
    rw [M.cableCoord_cableDartFun, ← hz]
  cases hy : (visitEnd ι m y).2
  · have h := out ((D.cable (fun i => m (ι i))).edge y) (by rw [visitEnd_edge, hy]; rfl)
    rw [(D.cable (fun i => m (ι i))).edge_edge] at h
    rw [h, (P.cable m).edge_edge]
  · exact out y hy

/-- The visit of the cable at a slot of a given crossing of the grid. -/
theorem visitEnd_apply (x : D.CableCrossing (fun i => m (ι i))) (s : Fin 4) :
    visitEnd ι m (D.cableNumbering (fun i => m (ι i)) x, s) =
        (D.cableVisitEquiv (fun i => m (ι i)) (x, decide (s = 1 ∨ s = 3)),
      ![false, D.isPositive x.1, true, !D.isPositive x.1] s) := by
  show (D.cableVisitEquiv (fun i => m (ι i))
      ((D.cableNumbering (fun i => m (ι i))).symm (D.cableNumbering (fun i => m (ι i)) x), _),
    ![false, D.isPositive
        ((D.cableNumbering (fun i => m (ι i))).symm (D.cableNumbering (fun i => m (ι i)) x)).1,
        true,
      !D.isPositive ((D.cableNumbering (fun i => m (ι i))).symm
          (D.cableNumbering (fun i => m (ι i)) x)).1] s) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The coordinates of the four slots at a crossing of the cable of the oriented code. -/
theorem endCoord_visitEnd (x : D.CableCrossing (fun i => m (ι i))) (s : Fin 4) :
    let a : ℕ := x.2.1
    let S := D.strandCopies (fun i => m (ι i)) (x.1, false)
    let T := D.strandCopies (fun i => m (ι i)) (x.1, true)
    let β : ℕ := if D.isPositive x.1 then x.2.2 else T - 1 - x.2.2
    M.endCoord ι m (visitEnd ι m (D.cableNumbering (fun i => m (ι i)) x, s)) =
      (M.dart (x.1, s), ![(S - 1 - a, T - 1 - β), (T - 1 - β, S - 1 - a), (a, β), (β, a)] s) := by
  obtain ⟨c, a, b⟩ := x
  have ha := a.isLt
  have hb := b.isLt
  rw [visitEnd_apply]
  have h := cableVisitEquiv_val D (fun i => m (ι i)) c a b (decide (s = 1 ∨ s = 3))
  generalize D.cableVisitEquiv (fun i => m (ι i)) (⟨c, a, b⟩, decide (s = 1 ∨ s = 3)) = w at h ⊢
  obtain ⟨v, k, q⟩ := w
  obtain ⟨rfl, hk, hq⟩ := h
  fin_cases s <;> cases hpos : D.isPositive c <;>
    simp [hpos, Fin.val_rev] at hk hq <;>
    simp [endCoord, inDart, outDart, inSlot, outSlot, crossedCopies, hpos, hk, hq] <;>
    omega

/-- Turning round a crossing agrees in the two cables. -/
theorem cableDartFun_turn (y : Fin (D.cable (fun i => m (ι i))).numCrossings × Fin 4) :
    M.cableDartFun ι hι m ((D.cable (fun i => m (ι i))).turn y) = (P.cable m).rot
        (M.cableDartFun ι hι m y) := by
  obtain ⟨n, s⟩ := y
  obtain ⟨x, rfl⟩ := (D.cableNumbering (fun i => m (ι i))).surjective n
  refine P.cableCoord_injective m ?_
  set d := M.cableDartFun ι hι m (D.cableNumbering (fun i => m (ι i)) x, s) with hd
  have hco := M.cableCoord_cableDartFun ι hι m (D.cableNumbering (fun i => m (ι i)) x, s)
  rw [← hd, M.endCoord_visitEnd ι m x s] at hco
  refine ((M.cableCoord_cableDartFun ι hι m _).trans
    (M.endCoord_visitEnd ι m x (s + 1))).trans ?_
  rw [rot_eq_smooth, cable_isOver_eq, hco]
  have hrot := M.strandMult_rot_dart ι hι m (x.1, s)
  have hstr := M.strandMult_dart ι hι m (x.1, s)
  have hturn : M.dart (x.1, s + 1) = P.rot (M.dart (x.1, s)) := M.dart_turn (x.1, s)
  obtain ⟨c, a, b⟩ := x
  have ha := a.isLt
  have hb := b.isLt
  simp only [M.isOver_dart]
  have hs : ∀ s : Fin 4, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by decide
  have e1 : (0 : Fin 4) + 1 = 1 := rfl
  have e2 : (1 : Fin 4) + 1 = 2 := rfl
  have e3 : (2 : Fin 4) + 1 = 3 := rfl
  have e4 : (3 : Fin 4) + 1 = 0 := rfl
  rcases hs s with rfl | rfl | rfl | rfl <;>
    simp only [e1, e2, e3, e4] at hturn ⊢ <;>
    simp only [Fin.reduceEq, or_self, or_true, or_false, decide_true, decide_false] <;>
    (first
      | (rw [cableCoord_smooth_false, hco])
      | (rw [cableCoord_smooth_true, hco])) <;>
    simp [strandMult_smooth, hrot, hstr, visitOfSlot] <;>
    simp [hturn, smooth, M.isOver_dart, crossedCopies, PD.rot] <;>
    (split_ifs <;> omega)

include hι in
/-- The cables have as many components without crossings. -/
theorem cable_loops_eq : (D.cable (fun i => m (ι i))).numFreeCircles = (P.cable m).loops := by
  show ∑ i ∈ Finset.univ.filter
      (fun i => ∀ v, D.componentAt v = i → D.crossedCopies (fun i => m (ι i)) v = 0),
      (fun i => m (ι i)) i = ∑ i : P.Component, _
  rw [← ι.sum_comp, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Nat.eq_zero_or_pos (m (ι i)) with h0 | h0
  · simp [h0]
  refine if_congr ⟨fun h d hd hc => ?_, fun h v hv => ?_⟩ rfl rfl
  · obtain ⟨x, rfl⟩ := M.dart.surjective d
    have hi : D.componentAt (D.visitOfSlot x) = i := by
      rw [D.componentAt_visitOfSlot]
      exact ι.injective ((hι x).trans hd)
    have hv : (M.inDart (D.visitOfSlot x)).1 = (M.dart x).1 := by
      rw [inDart, M.dart_fst, M.dart_fst]; rfl
    rw [← hv, M.inCable_iff ι hι, h _ hi] at hc
    omega
  · have hd := h (M.inDart v) (by rw [inDart, ← hι]; exact congrArg ι hv)
    rw [M.inCable_iff ι hι, show D.strandCopies (fun i => m (ι i)) v = m (ι i) from congrArg
        (fun i => m (ι i)) hv] at hd
    omega

/-- **The cables of two codes of one picture draw one picture.** -/
def cable : SlotMatch (D.cable (fun i => m (ι i))).toUnorientedDiagram (P.cable m) where
  dart := Equiv.ofBijective _ (M.cableDartFun_bijective ι hι m)
  dart_edge := M.cableDartFun_edge ι hι m
  dart_turn := M.cableDartFun_turn ι hι m
  isOver_one n := by
    obtain ⟨x, rfl⟩ := (D.cableNumbering (fun i => m (ι i))).surjective n
    show (P.cable m).isOver (M.cableDartFun ι hι m _) = true
    rw [cable_isOver_eq, M.cableCoord_cableDartFun, M.endCoord_visitEnd ι m x 1]
    exact M.isOver_one x.1
  loops_eq := M.cable_loops_eq ι hι m

include M hι in
/-- **The Kauffman brackets of the two cables agree**: `m` gives the numbers of parallels on the
components of `P`, and `m ∘ ι` on those of `D`. -/
theorem bracketAt_cable {R : Type*} [CommRing R] (A : Rˣ) :
    LinkPoly.bracketAt A (P.cable m) =
      Canon.Skein.SpaceBracket.evalAt A (D.cable (fun i => m (ι i))).kauffmanBracket :=
  (M.cable ι hι m).bracketAt_eq A

end Diagram.PD.SlotMatch

namespace Diagram.PD

variable (P : PD) (o : P.Orientation)

/-- An oriented code and its translation draw one picture. -/
def slotMatch : SlotMatch (P.toLinkDiagram o).toUnorientedDiagram P where
  dart := P.slotDart o
  dart_edge := P.slotDart_toLinkDiagram_edge o
  dart_turn := P.slotDart_turn o
  isOver_one c := P.isOver_slotDart o (c, 1)
  loops_eq := rfl

variable {o}

/-- **The cables of an oriented code and of its translation have one bracket**, for every matching
of components that sends the component through a dart to the component through its slot. -/
theorem bracketAt_cable_of_componentEquiv {k : P.Component ≃ (P.toLinkDiagram o).Component}
    (hk : ∀ d, k (P.componentOf d) = (P.toLinkDiagram o).componentOf ((P.slotDart o).symm d))
    (m : P.Component → ℕ) {R : Type*} [CommRing R] (A : Rˣ) :
    LinkPoly.bracketAt A (P.cable m) = Canon.Skein.SpaceBracket.evalAt A
      ((P.toLinkDiagram o).cable fun i => m (k.symm i)).kauffmanBracket :=
  (P.slotMatch o).bracketAt_cable k.symm
    (fun x => k.symm_apply_eq.2 <| by
      refine Eq.trans ?_ (hk (P.slotDart o x)).symm
      exact (congrArg _ ((P.slotDart o).symm_apply_apply x)).symm) m A

end Diagram.PD
