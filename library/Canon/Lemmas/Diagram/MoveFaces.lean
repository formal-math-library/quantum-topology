/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.PresentsTriangle

/-!
# The faces made by Reidemeister moves

After a first or second Reidemeister move, and before and after a third one, the arcs between the
crossings in the disc of the move bound a face of the code of the diagram.

## Main definitions

* `Diagram.PD.IsSideDart`: a dart at one end of an arc between two crossings, along this arc.

## Main results

* `Diagram.PlaneDiagram.AddsKink.exists_face`, `Diagram.PlaneDiagram.AddsBigon.exists_face`,
  `Diagram.PlaneDiagram.SlidesTriangle.exists_face`
-/

open Set

namespace Diagram

variable {n : ℕ} {P : PD} {o : P.Orientation} {D D' : PlaneDiagram n} {comp : P.Dart → Fin n}
  {par : P.Dart → ℝ} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j k : Fin n}

/-- The dart `d` is placed at one of the parameters `s` and `t` of the curve `i` and points to the
other one. -/
def PD.IsSideDart (o : P.Orientation) (comp : P.Dart → Fin n) (par : P.Dart → ℝ) (i : Fin n)
    (s t : ℝ) (d : P.Dart) : Prop :=
  SameParam (comp d) i (par d) s ∧ o.out d = decide (s < t) ∨
    SameParam (comp d) i (par d) t ∧ o.out d = decide (t < s)

namespace PlaneDiagram

/-- On the arc of a first move the new diagram has no crossing but the new one. -/
theorem AddsKink.eq_or_eq_of_mem_crossings {a b s t : ℝ} (h : AddsKink D D' c r i a b s t) {u : ℝ}
    (hu : u ∈ Icc a b) (hc : D' i u ∈ D'.crossings) : u = s ∨ u = t := by
  have hst := h.mem_arcSelfMeet
  have hab := h.lt_add_two_pi
  rw [h.crossings_eq] at hc
  rcases hc with e | hc
  · exact (D'.sameParam_or_sameParam h.apply_eq e fun e => h.lt.ne
      (eq_of_sameParam_of_mem_Icc hab hst.1 hst.2.1 e)).imp
      (eq_of_sameParam_of_mem_Icc hab hu hst.1) (eq_of_sameParam_of_mem_Icc hab hu hst.2.1)
  · exact absurd hc (h.notMem_crossings_of_mem_closedBall ((h.1.2.2.1 i u).2 (onArc_of_mem hu)))

/-- The loop of a first move is a face with one side. -/
theorem AddsKink.exists_face {a b s t : ℝ} (h : AddsKink D D' c r i a b s t)
    (hm : P.IsMarking o D' comp par) :
    ∃ d, P.rot (P.edge d) = d ∧ PD.IsSideDart o comp par i s t d := by
  have hst := h.mem_arcSelfMeet
  have hlt := h.lt
  have hc := h.apply_mem_crossings
  obtain ⟨d, hd, hdo⟩ := hm.exists_dart hc true
  obtain ⟨e, he, heo⟩ := hm.exists_dart (h.apply_eq ▸ hc) false
  have hde : P.edge d = e := hm.edge_eq_of_forall_notMem hdo hd he heo hlt fun u hu hu' => by
    rcases h.eq_or_eq_of_mem_crossings ⟨hst.1.1.trans hu.1.le, hu.2.le.trans hst.2.1.2⟩ hu' with
      rfl | rfl
    · exact lt_irrefl _ hu.1
    · exact lt_irrefl _ hu.2
  rcases (hm.eq_rot_iff hd he h.apply_eq fun e => hlt.ne
    (eq_of_sameParam_of_mem_Icc h.lt_add_two_pi hst.1 hst.2.1 e)).1 with h1 | h1
  · exact ⟨e, by rw [← hde, P.edge_edge, hde, h1], Or.inr ⟨he, by simp [heo, hlt.le]⟩⟩
  · exact ⟨d, by rw [hde, h1], Or.inl ⟨hd, by simp [hdo, hlt]⟩⟩

/-- The two arcs between the new crossings of a second move are the sides of a face. -/
theorem AddsBigon.exists_face {a b a' b' : ℝ} {p q : ℝ × ℝ}
    (h : AddsBigon D D' c r i j a b a' b' p q) (hm : P.IsMarking o D' comp par) :
    ∃ d e, P.rot (P.edge d) = e ∧ P.rot (P.edge e) = d ∧ d.1 ≠ e.1 ∧
      PD.IsSideDart o comp par i p.1 q.1 d ∧ PD.IsSideDart o comp par j p.2 q.2 e := by
  have hp := h.fst_mem_arcMeet
  have hq := h.snd_mem_arcMeet
  have hcp := h.apply_mem_crossings hp
  have hcq := h.apply_mem_crossings hq
  have hlt := h.fst_lt
  have hne := h.snd_ne
  obtain ⟨d, hd, hdo⟩ := hm.exists_dart hcp (decide (p.1 < q.1))
  obtain ⟨d', hd', hdo'⟩ := hm.exists_dart hcq (decide (q.1 < p.1))
  obtain ⟨e, he, heo⟩ := hm.exists_dart (hp.2.2 ▸ hcp) (decide (p.2 < q.2))
  obtain ⟨e', he', heo'⟩ := hm.exists_dart (hq.2.2 ▸ hcq) (decide (q.2 < p.2))
  have h1 : P.edge d = d' := hm.edge_eq_of_between hd hd' hdo hdo' hlt.ne fun u hu =>
    h.notMem_crossings_fst (by
      rcases hu with hu | hu
      exacts [⟨hp.1.1.trans hu.1.le, hu.2.le.trans hq.1.2⟩,
        ⟨hq.1.1.trans hu.1.le, hu.2.le.trans hp.1.2⟩]) (by grind) (by grind)
  have h2 : P.edge e = e' := hm.edge_eq_of_between he he' heo heo' hne fun u hu =>
    h.notMem_crossings_snd (by
      rcases hu with hu | hu
      exacts [⟨hp.2.1.1.trans hu.1.le, hu.2.le.trans hq.2.1.2⟩,
        ⟨hq.2.1.1.trans hu.1.le, hu.2.le.trans hp.2.1.2⟩]) (by grind) (by grind)
  have hne' : ∀ {x y : P.Dart}, D' (comp x) (par x) = D' i p.1 → D' (comp y) (par y) = D' i q.1 →
      x.1 ≠ y.1 := fun hx hy hxy =>
    h.apply_ne (hx.symm.trans ((hm.apply_eq_of_fst_eq hxy).trans hy))
  have h3 := hm.eq_rot_iff hd he hp.2.2 (h.not_sameParam hp.1 hp.2.1)
  have h4 := hm.eq_rot_iff hd' he' hq.2.2 (h.not_sameParam hq.1 hq.2.1)
  have h5 : e = P.rot d ↔ ¬ e' = P.rot d' := by
    have hdq := D'.planeDet_deriv_ne_zero hq.2.2 (h.not_sameParam hq.1 hq.2.1)
    rw [h3.2, h4.2, h.planeDet_pos_iff_neg, ← h1, ← h2, o.out_edge, o.out_edge]
    rcases lt_or_gt_of_ne hdq with h5 | h5 <;> cases o.out d <;> cases o.out e <;>
      simp [h5, h5.not_gt]
  rcases h3.1 with h6 | h6
  · have h7 := h4.1.resolve_left (h5.1 h6)
    exact ⟨d', e, by rw [← h1, P.edge_edge, h6], by rw [h2, h7],
      (hne' ((D'.apply_eq_of_sameParam he).trans hp.2.2.symm) (D'.apply_eq_of_sameParam hd')).symm,
      Or.inr ⟨hd', hdo'⟩, Or.inl ⟨he, heo⟩⟩
  · have h7 : e' = P.rot d' := by
      by_contra h7
      have key : ∀ q : ZMod 4, q ≠ q + 1 + 1 := by decide
      exact key d.2 (congrArg Prod.snd (h6.trans (congrArg P.rot (h5.2 h7))))
    exact ⟨d, e', by rw [h1, h7], by rw [← h2, P.edge_edge, h6],
      hne' (D'.apply_eq_of_sameParam hd) ((D'.apply_eq_of_sameParam he').trans hq.2.2.symm),
      Or.inl ⟨hd, hdo⟩, Or.inr ⟨he', heo'⟩⟩

/-- The three arcs between the crossings of a third move are the sides of a face. -/
theorem SlidesTriangle.exists_face {a b a' b' a'' b'' : ℝ} {x y z x' y' z' : ℝ × ℝ}
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z')
    (hm : P.IsMarking o D comp par) :
    ∃ d e f, P.rot (P.edge d) = e ∧ P.rot (P.edge e) = f ∧ P.rot (P.edge f) = d ∧
      (d.1 ≠ e.1 ∧ e.1 ≠ f.1 ∧ f.1 ≠ d.1) ∧ ∀ g ∈ ({d, e, f} : Set P.Dart),
        PD.IsSideDart o comp par i x.1 y.1 g ∨ PD.IsSideDart o comp par j x.2 z.1 g ∨
          PD.IsSideDart o comp par k y.2 z.2 g := by
  have ht := h.2.1
  have hne : ∀ {g g' : P.Dart} {p p' : EuclideanSpace ℝ (Fin 2)}, D (comp g) (par g) = p →
      D (comp g') (par g') = p' → p ≠ p' → g.1 ≠ g'.1 := fun hg hg' hp hgg =>
    hp (hg.symm.trans ((hm.apply_eq_of_fst_eq hgg).trans hg'))
  have hedge : ∀ {g : P.Dart} {l : Fin n} {s t : ℝ}, s ≠ t →
      SameParam (comp (P.edge g)) l (par (P.edge g)) t → o.out g = decide (s < t) →
        PD.IsSideDart o comp par l s t (P.edge g) := fun hst hg hgo =>
    Or.inr ⟨hg, by
      rw [o.out_edge, hgo, ← decide_not, decide_eq_decide, not_lt]
      exact ⟨fun h => lt_of_le_of_ne h hst.symm, le_of_lt⟩⟩
  obtain ⟨U, U', W, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, ⟨h7, h8, h9⟩, hc⟩ := h.exists_corners hm
  have e1 := D.apply_eq_of_sameParam h1
  have e3 := D.apply_eq_of_sameParam h3
  have e4 := (D.apply_eq_of_sameParam h4).trans ht.mem_top_bottom.2.2.symm
  have e6 := (D.apply_eq_of_sameParam h6).trans ht.mem_middle_bottom.2.2.symm
  have e7 := (D.apply_eq_of_sameParam h7).trans ht.mem_top_middle.2.2.symm
  have e9 := D.apply_eq_of_sameParam h9
  rcases hc with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
  · refine ⟨W, P.edge U', P.edge U, c3.symm, by rw [P.edge_edge, c2], by rw [P.edge_edge, c1],
      ⟨hne e7 e6 h.apply_middle_ne, hne e6 e3 h.apply_bottom_ne.symm,
        hne e3 e7 h.apply_top_ne.symm⟩, ?_⟩
    rintro g (rfl | rfl | rfl)
    exacts [Or.inr (Or.inl (Or.inl ⟨h7, h8⟩)), Or.inr (Or.inr (hedge h.bottom_ne h6 h5)),
      Or.inl (hedge h.top_ne h3 h2)]
  · refine ⟨U, U', P.edge W, c2.symm, c3.symm, by rw [P.edge_edge, c1],
      ⟨hne e1 e4 h.apply_top_ne, hne e4 e9 h.apply_bottom_ne, hne e9 e1 h.apply_middle_ne.symm⟩, ?_⟩
    rintro g (rfl | rfl | rfl)
    exacts [Or.inl (Or.inl ⟨h1, h2⟩), Or.inr (Or.inr (Or.inl ⟨h4, h5⟩)),
      Or.inr (Or.inl (hedge h.middle_ne h9 h8))]

end PlaneDiagram

end Diagram
