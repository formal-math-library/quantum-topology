import Canon.Lemmas.SkeinStructure.StateSurface.CircleGraph
import Canon.Knot.StateSurface.Proofs.CodeBridge
import Canon.Knot.StateSurface.Proofs.BandRuns
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Linked bands from a cycle of the reduced state graph

A cycle of the simple graph of the reduced all-`A` state graph passes through one of its circles
by two bands with different far circles, which the rest of the cycle joins avoiding that circle.
In a planar code both bands are on one side of the circle, as this circle separates what is inside
from what is outside.

## Main results

* `SkeinStructure.StateSurface.exists_linked_bands`
-/

noncomputable section

open Canon Canon.UnorientedDiagram

namespace SkeinStructure.StateSurface

section Code

variable {D : UnorientedDiagram}

/-- The two kinds of partners at a crossing commute. -/
theorem arcPartner_comm (x : Fin D.numCrossings × Fin 4) :
    D.arcPartner true (D.arcPartner false x) = D.arcPartner false (D.arcPartner true x) := by
  obtain ⟨c, s⟩ := x
  fin_cases s <;> simp [arcPartner_true_apply, arcPartner_false_apply]

/-- The far circle of a band is the same from both slots at one of its ends. -/
theorem exists_facesBand_far (x : Fin D.numCrossings × Fin 4) :
    ∃ z, D.FacesBand z ∧ D.circleAt z = D.circleAt x ∧
      D.circleAt (D.arcPartner true z) = D.circleAt (D.arcPartner true x) := by
  by_cases h : D.FacesBand x
  · exact ⟨x, h, rfl, rfl⟩
  · exact ⟨_, (facesBand_arcPartner x).2 h, circleAt_arcPartner x, by
      rw [arcPartner_comm, circleAt_arcPartner]⟩

/-- Two facing bands of one circle whose far ends are linked avoiding it are on one side of it. -/
theorem side_eq_of_linked (hD : D.IsPlanar) (hA : D.IsAAdequate)
    {S : Finset (Fin D.numCrossings)} {a b : Fin D.numCrossings × Fin 4}
    (ha : D.FacesBand a) (hb : D.FacesBand b) (hc : D.circleAt a = D.circleAt b)
    (hl : Linked S (D.circleAt a) (D.arcPartner true a) (D.arcPartner true b)) :
    D.side a = D.side b := by
  obtain ⟨ψ, hψ⟩ := hD.exists_sidePotential (D.side a)
  let lvl : Fin D.numCrossings × Fin 4 → ℝ := fun x => ψ (D.leftFace ∅ x)
  have hside : ∀ x y, D.side x = D.side y → lvl x = lvl y := fun x y h => by
    simp only [lvl, leftFace_eq_of_side_eq h fun z _ _ => Finset.notMem_empty _]
  have hedge : ∀ x, D.circleAt x ≠ D.circleAt a → lvl (D.edge x) = lvl x := by
    intro x hx
    have h := hψ x
    rw [if_neg fun e => hx (circleAt_eq_of_side_eq e),
      if_neg fun e => hx ((circleAt_edge x).symm.trans (circleAt_eq_of_side_eq e)), sub_self,
      sub_eq_zero] at h
    simp only [lvl]
    rw [leftFace_eq_edge ∅ (D.edge x), D.edge_edge, ← h]
  have hcirc : ∀ x y, D.circleAt x = D.circleAt y → D.circleAt x ≠ D.circleAt a →
      lvl x = lvl y := by
    intro x y h hx
    rcases circleAt_eq_iff.1 h with e | e
    · exact hside _ _ e.symm
    · rw [hside y _ e, hedge x hx]
  -- the two facing slots of a band see one region
  have hfacing : ∀ x, D.FacesBand x → D.circleAt (D.arcPartner true x) ≠ D.circleAt a →
      lvl (D.arcPartner true x) = lvl x := by
    intro x hx hne
    rw [hcirc _ _ (circleAt_arcPartner (D.arcPartner true x)).symm hne]
    obtain ⟨c, s⟩ := x
    rcases hx with rfl | rfl <;>
      simp [lvl, arcPartner_true_apply, arcPartner_false_apply,
        leftFace_eq_of_notMem (Finset.notMem_empty c)]
  have hlink : ∀ x y, Linked S (D.circleAt a) x y → D.circleAt x ≠ D.circleAt a →
      lvl x = lvl y := by
    intro x y h
    induction h with
    | rel x y hr =>
      intro hx
      rcases hr with hr | ⟨rfl, -, -, hy⟩
      · exact hcirc x y hr hx
      · by_cases hf : D.FacesBand x
        · exact (hfacing x hf hy).symm
        · have := hfacing (D.arcPartner true x) ((facesBand_bandPartner x).2 hf)
            (by rwa [arcPartner_arcPartner])
          rwa [arcPartner_arcPartner] at this
    | refl x => exact fun _ => rfl
    | symm x y h ih => exact fun hy => (ih fun e => hy ((linked_circleAt_iff h).1 e)).symm
    | trans x y z h _ i1 i2 =>
      exact fun hx => (i1 hx).trans (i2 fun e => hx ((linked_circleAt_iff h).2 e))
  have hab : lvl a = lvl b := by
    rw [← hfacing a ha (hA.circleAt_ne a), ← hfacing b hb (hc ▸ hA.circleAt_ne b)]
    exact hlink _ _ hl (hA.circleAt_ne a)
  rcases circleAt_eq_iff.1 hc with e | e
  · exact e.symm
  · exfalso
    have h := hψ a
    rw [if_pos rfl, if_neg (side_edge_ne a), sub_zero] at h
    rw [hside b _ e] at hab
    simp only [lvl] at hab
    rw [leftFace_eq_edge ∅ (D.edge a), D.edge_edge] at hab
    linarith

end Code

section Diagram

open Diagram

variable (P : Diagram.PD) (o : P.Orientation)

/-- An edge of the reduced all-`A` state graph is a band from a slot on one of its circles to the
other one. -/
theorem exists_slot_of_adj {u v : P.Circle fun _ => false}
    (h : (StateGraph.circleGraph P fun _ => false).Adj u v) :
    ∃ x, P.dartCircle (fun _ => false) (P.slotDart o x) = u ∧
      P.dartCircle (fun _ => false)
        (P.slotDart o ((P.toLinkDiagram o).toUnorientedDiagram.arcPartner true x)) = v := by
  obtain ⟨-, c, hc⟩ := h
  have hrest : ∀ x, P.dartCircle (fun _ => false)
      (P.slotDart o ((P.toLinkDiagram o).toUnorientedDiagram.arcPartner true x)) =
        P.dartCircle (fun _ => false) (P.opp (P.slotDart o x)) := fun x => by
    refine ((circleAt_eq_iff_dartCircle _ _).1 ?_).trans
      (congrArg _ (P.slotDart_opposite o x))
    refine Eq.trans ?_ (circleAt_arcPartner (D := (P.toLinkDiagram o).toUnorientedDiagram)
      ((P.toLinkDiagram o).opposite x))
    obtain ⟨c, s⟩ := x
    refine congrArg _ ((arcPartner_true_apply c s).trans (Eq.trans ?_
      (arcPartner_false_apply c (s + 2)).symm))
    fin_cases s <;> rfl
  rcases Sym2.eq_iff.1 hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨(P.slotDart o).symm (c, 0), by rw [Equiv.apply_symm_apply],
      (hrest _).trans (congrArg _ (congrArg P.opp (Equiv.apply_symm_apply _ _)))⟩
  · exact ⟨(P.slotDart o).symm (c, 2), by rw [Equiv.apply_symm_apply],
      (hrest _).trans (congrArg _ (congrArg P.opp (Equiv.apply_symm_apply _ _)))⟩

/-- A walk of the reduced state graph that avoids a circle links the slots at its ends avoiding
it. -/
theorem linked_of_walk {a : Fin P.numCrossings × Fin 4} {u v : P.Circle fun _ => false}
    (p : (StateGraph.circleGraph P fun _ => false).Walk u v)
    (hp : P.dartCircle (fun _ => false) (P.slotDart o a) ∉ p.support) :
    ∀ x y, P.dartCircle (fun _ => false) (P.slotDart o x) = u →
      P.dartCircle (fun _ => false) (P.slotDart o y) = v →
      Linked (D := (P.toLinkDiagram o).toUnorientedDiagram) Finset.univ
        ((P.toLinkDiagram o).circleAt a) x y := by
  induction p with
  | nil =>
    exact fun x y hx hy =>
      Relation.EqvGen.rel _ _ (Or.inl ((circleAt_eq_iff_dartCircle x y).2 (hx.trans hy.symm)))
  | cons h q ih =>
    intro x y hx hy
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hp
    obtain ⟨z, hz, hz'⟩ := exists_slot_of_adj P o h
    refine .trans _ z _ (.rel _ _ (.inl ((circleAt_eq_iff_dartCircle x z).2 (hx.trans hz.symm))))
      (.trans _ _ _ (.rel _ _ (.inr ⟨rfl, Finset.mem_univ _, ?_, ?_⟩)) (ih hp.2 _ _ hz' hy))
    · exact fun e => hp.1 (((circleAt_eq_iff_dartCircle z a).1 e).symm.trans hz)
    · exact fun e => hp.2 (((circleAt_eq_iff_dartCircle _ a).1 e).symm.trans hz' ▸
        q.start_mem_support)

/-- A cycle of the reduced all-`A` state graph gives two bands on one side of a circle with
different far circles that are linked avoiding it. -/
theorem exists_linked_bands (hA : P.IsAAdequate)
    (hG : ¬ (StateGraph.circleGraph P fun _ => false).IsAcyclic) :
    ∃ a b, (P.toLinkDiagram o).FacesBand a ∧ (P.toLinkDiagram o).FacesBand b ∧
      (P.toLinkDiagram o).side a = (P.toLinkDiagram o).side b ∧
      (P.toLinkDiagram o).circleAt ((P.toLinkDiagram o).arcPartner true a) ≠
        (P.toLinkDiagram o).circleAt ((P.toLinkDiagram o).arcPartner true b) ∧
      Linked (D := (P.toLinkDiagram o).toUnorientedDiagram) Finset.univ
        ((P.toLinkDiagram o).circleAt a) ((P.toLinkDiagram o).arcPartner true a)
        ((P.toLinkDiagram o).arcPartner true b) := by
  have hA' := (Diagram.PD.isAAdequate_toLinkDiagram_iff P o).2 hA
  simp only [SimpleGraph.IsAcyclic, not_forall, not_not] at hG
  obtain ⟨u, p, hp⟩ := hG
  cases p with
  | nil => exact absurd hp SimpleGraph.Walk.not_isCycle_nil
  | @cons _ w _ h q =>
    obtain ⟨hq, he⟩ := (SimpleGraph.Walk.cons_isCycle_iff q h).1 hp
    rw [← SimpleGraph.Walk.isPath_reverse_iff] at hq
    rw [← List.mem_reverse, ← SimpleGraph.Walk.edges_reverse] at he
    revert hq he
    generalize q.reverse = r
    cases r with
    | nil => exact absurd h (SimpleGraph.irrefl _)
    | @cons _ w' _ h' r =>
      intro hq he
      rw [SimpleGraph.Walk.cons_isPath_iff] at hq
      have hne : w ≠ w' := by
        rintro rfl
        exact he (by simp)
      obtain ⟨a₀, hau, haw⟩ := exists_slot_of_adj P o h
      obtain ⟨b₀, hbu, hbw⟩ := exists_slot_of_adj P o h'
      obtain ⟨a, ha, hac, haQ⟩ := exists_facesBand_far
        (D := (P.toLinkDiagram o).toUnorientedDiagram) a₀
      obtain ⟨b, hb, hbc, hbQ⟩ := exists_facesBand_far
        (D := (P.toLinkDiagram o).toUnorientedDiagram) b₀
      have hau' := ((circleAt_eq_iff_dartCircle a a₀).1 hac).trans hau
      have haw' := ((circleAt_eq_iff_dartCircle _ _).1 haQ).trans haw
      have hbw' := ((circleAt_eq_iff_dartCircle _ _).1 hbQ).trans hbw
      have hc := (circleAt_eq_iff_dartCircle a b).2
        (hau'.trans (((circleAt_eq_iff_dartCircle b b₀).1 hbc).trans hbu).symm)
      have hl : Linked (D := (P.toLinkDiagram o).toUnorientedDiagram) Finset.univ
          ((P.toLinkDiagram o).circleAt a) ((P.toLinkDiagram o).arcPartner true a)
          ((P.toLinkDiagram o).arcPartner true b) :=
        .symm _ _ (linked_of_walk P o r (hau'.symm ▸ hq.2) _ _ hbw' haw')
      exact ⟨a, b, ha, hb, side_eq_of_linked (Diagram.PD.toLinkDiagram_isPlanar (P := P) o)
        hA' ha hb hc hl,
        fun e => hne (haw'.symm.trans (((circleAt_eq_iff_dartCircle _ _).1 e).trans hbw')), hl⟩

end Diagram

end SkeinStructure.StateSurface

end
