/-
Colours of the sides and cuts of the bands when the reduced state graph is a tree.
-/
import Canon.Lemmas.SkeinStructure.StateSurface.CircleGraph
import Canon.Knot.StateSurface.Proofs.CodeBridge
import Canon.Lemmas.Diagram.SubgraphBoundary
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Flow
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Two colours of the sides and cuts at the bands

A planar code whose circles of the all-`A` state have two colours, different at the two ends of
every band, has sides of two colours that agree across the bands: the colour of a side is the
colour of its circle corrected by the parity of the region on its left. This says that the state
surface is two-sided. When the reduced state graph is a tree the circles have two such colours,
and every band cuts the circles in two parts joined only by the bands parallel to it.

## Main results

* `SkeinStructure.StateSurface.exists_slotColour_of_isTree`
* `SkeinStructure.StateSurface.exists_bandCut_of_isTree`
-/

noncomputable section

open Canon

namespace SkeinStructure.StateSurface

/-- Two colours of the circles that differ at the ends of every band give two colours of the
sides that agree across every band and differ at the two ends of every edge. -/
theorem exists_slotColour {E : UnorientedDiagram} (hE : E.IsPlanar)
    (col : Fin E.numCrossings × Fin 4 → Bool)
    (hcirc : ∀ x y, E.circleAt x = E.circleAt y → col x = col y)
    (hband : ∀ x, col (E.arcPartner true x) = !col x) :
    ∃ k : Fin E.numCrossings × Fin 4 → Bool,
      ∀ x, k (E.edge x) = !k x ∧ k (E.arcPartner true x) = k x ∧ k (E.nextSlot x) = k x := by
  classical
  have : Fintype E.Side := Fintype.ofFinite _
  choose ψ hψ using fun O => hE.exists_sidePotential O
  -- one chosen side of each circle
  let Rep : E.Side → Prop :=
    fun O => ∃ x, E.side x = O ∧ (Quot.out (E.circleAt x)).1 = O
  have hrep : ∀ x, Rep (E.side x) ↔ ¬ Rep (E.side (E.edge x)) := by
    intro x
    have hout : ∀ y, Rep (E.side y) ↔ (Quot.out (E.circleAt y)).1 = E.side y :=
      fun y => ⟨fun ⟨z, hz, h⟩ => by
        rwa [← UnorientedDiagram.circleAt_eq_of_side_eq hz],
        fun h => ⟨y, rfl, h⟩⟩
    rw [hout, hout, UnorientedDiagram.circleAt_edge]
    have hq : Quot.mk (Sym2.Rel E.Side) (Quot.out (E.circleAt x)) = E.circleAt x := Quot.out_eq _
    generalize hp : Quot.out (E.circleAt x) = p at hq ⊢
    have hne := UnorientedDiagram.side_edge_ne x
    rcases Sym2.eq_iff.1 (show s(p.1, p.2) = s(E.side x, E.side (E.edge x)) from hq) with
      ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> simp [hne, Ne.symm hne]
  let h : E.GluedFace ∅ → ℝ := fun f => ∑ O, if Rep O then ψ O f else 0
  have hjump : ∀ x, h (E.leftFace ∅ x) - h (E.leftFace ∅ (E.edge x)) =
      if Rep (E.side x) then 1 else -1 := by
    intro x
    have hmk : E.leftFace ∅ (E.edge x) = Quotient.mk _ x := by
      rw [UnorientedDiagram.leftFace_eq_edge, E.edge_edge]
    rw [hmk]
    simp only [h, ← Finset.sum_sub_distrib]
    have hO : ∀ O, ((if Rep O then ψ O (E.leftFace ∅ x) else 0) -
        if Rep O then ψ O (Quotient.mk _ x) else 0) =
        (if O = E.side x then (if Rep O then (1 : ℝ) else 0) else 0) -
          if O = E.side (E.edge x) then (if Rep O then (1 : ℝ) else 0) else 0 := by
      intro O
      by_cases hO : Rep O
      · simp only [hO, if_true, hψ O x, @eq_comm _ O]
      · simp [hO]
    rw [Finset.sum_congr rfl fun O _ => hO O, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    by_cases hx : Rep (E.side x)
    · simp [hx, (hrep x).1 hx]
    · simp [hx, not_not.1 fun hn => hx ((hrep x).2 hn)]
  let r : E.GluedFace ∅ → Bool := fun f => decide (Even ⌊h f⌋)
  have hr : ∀ x, r (E.leftFace ∅ (E.edge x)) = !r (E.leftFace ∅ x) := by
    intro x
    obtain ⟨m, hm, hfl⟩ : ∃ m : ℤ, (m = 1 ∨ m = -1) ∧
        ⌊h (E.leftFace ∅ x)⌋ = ⌊h (E.leftFace ∅ (E.edge x))⌋ + m := by
      have hj := hjump x
      split_ifs at hj with hx
      · refine ⟨1, .inl rfl, ?_⟩
        rw [show h (E.leftFace ∅ x) = h (E.leftFace ∅ (E.edge x)) + (1 : ℤ) by
            push_cast; linarith, Int.floor_add_intCast]
      · refine ⟨-1, .inr rfl, ?_⟩
        rw [show h (E.leftFace ∅ x) = h (E.leftFace ∅ (E.edge x)) + ((-1 : ℤ) : ℝ) by
            push_cast; linarith, Int.floor_add_intCast]
    simp only [r, hfl, Int.even_add]
    rcases hm with rfl | rfl <;> simp [-Int.not_even_iff_odd]
  refine ⟨fun x => xor (r (E.leftFace ∅ x)) (col x), fun x => ⟨?_, ?_, ?_⟩⟩
    <;> beta_reduce
  · rw [hr, hcirc _ _ (UnorientedDiagram.circleAt_edge x), Bool.not_xor]
  · have key : ∀ y, ¬ E.FacesBand y →
        r (E.leftFace ∅ (E.arcPartner true y)) = !r (E.leftFace ∅ y) := fun y hy => by
      rw [UnorientedDiagram.leftFace_bandPartner hy, ← hr, UnorientedDiagram.leftFace_eq_edge,
        E.edge_edge]
    rw [hband]
    have hflip : r (E.leftFace ∅ (E.arcPartner true x)) = !r (E.leftFace ∅ x) := by
      by_cases hx : E.FacesBand x
      · have h' := key (E.arcPartner true x) fun h' =>
          ((UnorientedDiagram.facesBand_bandPartner x).1 h') hx
        rw [E.arcPartner_arcPartner] at h'
        rw [h', Bool.not_not]
      · exact key x hx
    rw [hflip]
    cases r (E.leftFace ∅ x) <;> cases col x <;> rfl
  · rw [UnorientedDiagram.leftFace_nextSlot x (by simp),
      hcirc _ _ (UnorientedDiagram.circleAt_eq_of_side_eq (UnorientedDiagram.side_nextSlot x))]

variable {P : Diagram.PD} (o : P.Orientation)

/-- In an adequate code the circles at the two ends of a band are neighbours in the reduced state
graph. -/
theorem adj_dartCircle_bandPartner (hA : P.IsAAdequate) (x : Fin P.numCrossings × Fin 4) :
    (StateGraph.circleGraph P fun _ => false).Adj (P.dartCircle _ (P.slotDart o x))
      (P.dartCircle _ (P.slotDart o ((P.toLinkDiagram o).arcPartner true x))) := by
  set q := P.dartCircle fun _ : Fin P.numCrossings => false
  have hA' := (P.isAAdequate_toLinkDiagram_iff o).2 hA
  have hne : q (P.slotDart o x) ≠ q (P.slotDart o ((P.toLinkDiagram o).arcPartner true x)) :=
    fun h => hA'.circleAt_ne x ((circleAt_eq_iff_dartCircle x _).2 h).symm
  have hmem : ∀ d : P.Dart, q d = q (d.1, 0) ∨ q d = q (d.1, 2) := fun d => by
    rcases Sym2.eq_iff.1 (P.sym2_dartCircle_smooth_true d) with ⟨h, -⟩ | ⟨h, -⟩
    exacts [.inl h, .inr h]
  refine ⟨hne, x.1, ?_⟩
  have h1 := hmem (P.slotDart o x)
  have h2 := hmem (P.slotDart o ((P.toLinkDiagram o).arcPartner true x))
  have hfst : (P.slotDart o ((P.toLinkDiagram o).arcPartner true x)).1 = x.1 :=
    ((P.toLinkDiagram o).arcPartner_fst true x)
  rw [hfst] at h2
  rw [Diagram.PD.slotDart_fst] at h1
  show s(_, _) = s(_, _)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · exact Sym2.eq_iff.2 (.inl ⟨h1, h2⟩)
  · exact Sym2.eq_iff.2 (.inr ⟨h1, h2⟩)
  · exact absurd (h1.trans h2.symm) hne

/-- When the reduced state graph of an adequate code is a tree, the sides have two colours that
agree across every band and differ at the two ends of every edge. -/
theorem exists_slotColour_of_isTree (hA : P.IsAAdequate)
    (hT : (StateGraph.circleGraph P fun _ => false).IsTree) :
    ∃ k : Fin P.numCrossings × Fin 4 → Bool, ∀ x,
      k ((P.toLinkDiagram o).edge x) = !k x ∧ k ((P.toLinkDiagram o).arcPartner true x) = k x ∧
        k ((P.toLinkDiagram o).nextSlot x) = k x := by
  obtain ⟨c⟩ := hT.colorable_two
  refine exists_slotColour (P.toLinkDiagram_isPlanar o)
    (fun x => decide (c (P.dartCircle _ (P.slotDart o x)) = 0)) (fun x y h => ?_) fun x => ?_
  · simp only [(circleAt_eq_iff_dartCircle x y).1 h]
  · have h := c.valid (adj_dartCircle_bandPartner o hA x)
    revert h
    generalize c (P.dartCircle _ (P.slotDart o x)) = a
    generalize c (P.dartCircle _ (P.slotDart o ((P.toLinkDiagram o).arcPartner true x))) = b
    revert a b
    decide

/-- When the reduced state graph of an adequate code is a tree, each band cuts the circles in two
parts: some function of the circles differs at its two ends and changes only across the bands
between the same two circles. -/
theorem exists_bandCut_of_isTree (hA : P.IsAAdequate)
    (hT : (StateGraph.circleGraph P fun _ => false).IsTree) (z : Fin P.numCrossings × Fin 4) :
    ∃ φ : Fin P.numCrossings × Fin 4 → Bool,
      (∀ x y, (P.toLinkDiagram o).circleAt x = (P.toLinkDiagram o).circleAt y → φ x = φ y) ∧
        φ z ≠ φ ((P.toLinkDiagram o).arcPartner true z) ∧
        ∀ x, φ x ≠ φ ((P.toLinkDiagram o).arcPartner true x) →
          s((P.toLinkDiagram o).circleAt x,
              (P.toLinkDiagram o).circleAt ((P.toLinkDiagram o).arcPartner true x)) =
            s((P.toLinkDiagram o).circleAt z,
              (P.toLinkDiagram o).circleAt ((P.toLinkDiagram o).arcPartner true z)) := by
  classical
  let q : Fin P.numCrossings × Fin 4 → P.Circle (fun _ => false) :=
    fun x => P.dartCircle _ (P.slotDart o x)
  set G := StateGraph.circleGraph P fun _ : Fin P.numCrossings => false
  let e := s(q z, q ((P.toLinkDiagram o).arcPartner true z))
  refine ⟨fun x => decide ((G.deleteEdges {e}).Reachable (q z) (q x)),
    fun x y h => by simp only [q, (circleAt_eq_iff_dartCircle x y).1 h], ?_, fun x hx => ?_⟩
  · have hb := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hT.isAcyclic
      (adj_dartCircle_bandPartner o hA z)
    rw [SimpleGraph.isBridge_iff] at hb
    simp [e, q, hb]
  · have hadj := adj_dartCircle_bandPartner o hA x
    have he : s(q x, q ((P.toLinkDiagram o).arcPartner true x)) = e := by
      by_contra hne
      have h' : (G.deleteEdges {e}).Adj (q x) (q ((P.toLinkDiagram o).arcPartner true x)) := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hadj, hne⟩
      refine hx (decide_eq_decide.2 ⟨fun h => h.trans h'.reachable,
        fun h => h.trans h'.symm.reachable⟩)
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Sym2.eq_iff.2 (.inl ⟨(circleAt_eq_iff_dartCircle _ _).2 h1,
        (circleAt_eq_iff_dartCircle _ _).2 h2⟩)
    · exact Sym2.eq_iff.2 (.inr ⟨(circleAt_eq_iff_dartCircle _ _).2 h1,
        (circleAt_eq_iff_dartCircle _ _).2 h2⟩)

end SkeinStructure.StateSurface
