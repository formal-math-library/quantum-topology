/-
Reidemeister moves on plane diagrams as Reidemeister moves on their codes.
-/
import Canon.Lemmas.Diagram.BigonSigns
import Canon.Lemmas.Diagram.MoveCrossings
import Canon.Lemmas.Diagram.MoveWrithe
import Canon.Lemmas.Diagram.PresentsErase
import Canon.Lemmas.Diagram.PresentsPlanar

/-!
# Moves on plane diagrams and moves on their codes

`Canon.Diagram.PlaneMoves` defines the Reidemeister moves as relations between plane diagrams,
and `Canon.Diagram.Reidemeister` defines moves of the same names between the codes `Diagram.PD`.
Let the oriented codes `(P, o)` and `(P', o')` be the codes of the plane diagrams `D` and `D'`, in
the sense of `Diagram.PD.Presents`.  This file shows that a move from `D` to `D'` is the move of
the same name, in the same oriented form, from `(P, o)` to `(P', o')`.

## Main results

* `Diagram.PlaneDiagram.AddsKink.addsOrientedCurl`,
  `Diagram.PlaneDiagram.IsForwardMove.isOrientedMove_inl`,
  `Diagram.PlaneDiagram.IsOmega1.isOmega1_of_presents`: the first move, form by form.
* `Diagram.PlaneDiagram.AddsTwoCurls.addsTwoCurls_of_presents`,
  `Diagram.PlaneDiagram.IsFOmega1.isFOmega1_of_presents`: the framed first move.
* `Diagram.PlaneDiagram.AddsBigon.addsOrientedBigon`,
  `Diagram.PlaneDiagram.IsForwardMove.isOrientedMove_inr_inl`,
  `Diagram.PlaneDiagram.IsOmega2.isOmega2_of_presents`: the second move, form by form.  That the
  two strands cross in opposite senses at the two new crossings is
  `Diagram.PlaneDiagram.AddsBigon.planeDet_pos_iff_neg`.
* `Diagram.PlaneDiagram.AddsKink.exists_curl_of_isMarking`,
  `Diagram.PlaneDiagram.AddsBigon.exists_bigon_of_isMarking`: the first and the second move
  between codes placed on the two plane diagrams, with the relabelling that erases the new
  crossings keeping the parameter point of every dart.
* `Diagram.PlaneDiagram.localWrithe_eq_ite`,
  `Diagram.PlaneDiagram.AddsTwoCurls.isOver_iff_not`: the sign of a crossing read from either
  branch; exactly one of the two curls of a framed first move is entered along the overcrossing.
-/

namespace Diagram

namespace PlaneDiagram

open Set

variable {n : ℕ} {D D' : PlaneDiagram n} {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}

/-- **A kink added to a plane diagram is a curl added to its code, dart by dart.**  Let the code
`P` be placed on the plane diagram `D` and the code `P'` on the plane diagram `D'`, which is `D`
with a kink added.  Then `P'` has a curl, of the oriented form read off the kink, and `P` is `P'`
with the crossing of the curl erased, by a relabelling which carries directions to directions and
every dart of `P` to a dart of `P'` at the same parameter point. -/
theorem AddsKink.exists_curl_of_isMarking {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i : Fin n}
    {a b s t : ℝ} (hk : AddsKink D D' c r i a b s t) {comp : P.Dart → Fin n} {par : P.Dart → ℝ}
    {comp' : P'.Dart → Fin n} {par' : P'.Dart → ℝ} (hm : P.IsMarking o D comp par)
    (hm' : P'.IsMarking o' D' comp' par') {ccw firstOver : Bool}
    (hccw : ccw = true ↔ planeDet (deriv (D' i) s) (deriv (D' i) t) < 0)
    (hfirst : firstOver = true ↔ D'.IsOver i s) :
    ∃ d : P'.Dart, P'.edge d = P'.rot d ∧ o'.out d = ccw ∧
      P'.isOver (if o'.out d then d else P'.rot d) = firstOver ∧
      ∃ (f : P.Crossing → P'.Crossing) (r : P.Crossing → ZMod 4), P'.ErasesVia [d.1] P f r ∧
        (∀ x i, o'.out (f x, i + r x) = o.out (x, i)) ∧
        ∀ x i, SameParam (comp (x, i)) (comp' (f x, i + r x)) (par (x, i))
          (par' (f x, i + r x)) := by
  have hab := hk.lt_add_two_pi
  have hst := hk.lt
  have hs := hk.mem_Ioo.1
  have ht := hk.mem_Ioo.2
  have heq := hk.apply_eq
  have hne : ¬ SameParam i i s t := fun hsame =>
    hst.ne (eq_of_sameParam_of_mem_Icc hab (Ioo_subset_Icc_self hs)
      (Ioo_subset_Icc_self ht) hsame)
  have hcr : D' i s ∈ D'.crossings := hk.apply_mem_crossings
  have hcrt : D' i t ∈ D'.crossings := heq ▸ hcr
  -- the old diagram is not changed near its crossings
  have hag : ∀ j u, D j u ∈ D.crossings → D' j u = D j u ∧ deriv (D' j) u = deriv (D j) u ∧
      (D'.IsOver j u ↔ D.IsOver j u) := by
    intro j u hu
    have hC : ¬ OnArc i a b j u := fun hC =>
      hk.notMem_crossings_of_mem_closedBall ((hk.1.2.1.1 j u).2 hC) hu
    have hO : ¬ InArc i a b j u := fun hO => hC hO.onArc
    exact ⟨(hk.1.1 j u hO).1, hk.1.deriv_eq hC, (hk.1.1 j u hO).2⟩
  -- the two darts of the kink
  obtain ⟨ds, hds, hdso⟩ := hm'.exists_dart hcr true
  obtain ⟨dt, hdt, hdto⟩ := hm'.exists_dart hcrt false
  have hfree : ∀ u ∈ Ioo s t, D' i u ∉ D'.crossings := by
    intro u hu hucr
    have hu' : u ∈ Ioo a b := ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
    have hball : D' i u ∈ Metric.ball c r := (hk.1.2.2.2 i u).2 (inArc_of_mem hu')
    rw [hk.crossings_eq] at hucr
    rcases hucr with hus | hucr
    · rcases D'.sameParam_or_sameParam heq hus hne with h1 | h1
      · exact hu.1.ne' (eq_of_sameParam_of_mem_Icc hab (Ioo_subset_Icc_self hu')
          (Ioo_subset_Icc_self hs) h1)
      · exact hu.2.ne (eq_of_sameParam_of_mem_Icc hab (Ioo_subset_Icc_self hu')
          (Ioo_subset_Icc_self ht) h1)
    · exact hk.notMem_crossings_of_mem_closedBall (Metric.ball_subset_closedBall hball) hucr
  have hedge : P'.edge ds = dt := hm'.edge_eq_of_forall_notMem hdso hds hdt hdto hst hfree
  have hpt : D' (comp' ds) (par' ds) = D' (comp' dt) (par' dt) := by
    rw [D'.apply_eq_of_sameParam hds, D'.apply_eq_of_sameParam hdt]
    exact heq
  have hnst : ¬ SameParam (comp' ds) (comp' dt) (par' ds) (par' dt) := fun hsame =>
    hne ((hds.symm.trans hsame).trans hdt)
  -- the crossing of the kink is the only crossing to be erased
  have hmem : ∀ d : P'.Dart, D' (comp' d) (par' d) = D' i s →
      ∀ x, x ∈ [d.1] ↔ D' (comp' (x, 0)) (par' (x, 0)) ∉ D.crossings := by
    intro d hd x
    rw [List.mem_singleton]
    constructor
    · rintro rfl
      rw [← hm'.apply_dart_eq d, hd]
      exact hk.apply_notMem_crossings
    · intro hx
      have hx' : D' (comp' (x, 0)) (par' (x, 0)) ∈ D'.crossings := hm'.mem_crossings (x, 0)
      rw [hk.crossings_eq] at hx'
      rcases hx' with hx' | hx'
      · refine hm'.bijOn.injOn (mem_univ _) (mem_univ _) ?_
        show D' (comp' (x, 0)) (par' (x, 0)) = D' (comp' (d.1, 0)) (par' (d.1, 0))
        rw [hx', ← hm'.apply_dart_eq d, hd]
      · exact absurd hx' hx
  have hdet := D'.planeDet_deriv_ne_zero heq hne
  rcases hm'.eq_rot_or_eq_rot hpt hnst with hrot | hrot
  · -- the loop is passed counterclockwise
    have hout := hm'.out_eq_rot_iff ds
    rw [← hrot, hdso, hdto, D'.deriv_eq_of_sameParam hds, D'.deriv_eq_of_sameParam hdt] at hout
    have hneg : planeDet (deriv (D' i) s) (deriv (D' i) t) < 0 :=
      lt_of_le_of_ne (not_lt.1 fun hp => Bool.noConfusion (hout.2 hp)) hdet
    obtain ⟨f, r, hE, hdir, hsame⟩ := hm.exists_erasesVia hm' hag (List.nodup_singleton ds.1)
      (hmem ds (D'.apply_eq_of_sameParam hds))
    refine ⟨ds, by rw [hedge, hrot], ?_, ?_, f, r, hE, hdir, hsame⟩
    · show o'.out ds = ccw
      rw [hdso]
      exact (hccw.2 hneg).symm
    · show P'.isOver (if o'.out ds then ds else P'.rot ds) = firstOver
      rw [hdso, if_pos rfl, Bool.eq_iff_iff, hm'.isOver_iff, D'.over_iff_of_sameParam hds]
      exact hfirst.symm
  · -- the loop is passed clockwise
    have hout := hm'.out_eq_rot_iff dt
    rw [← hrot, hdso, hdto, D'.deriv_eq_of_sameParam hds, D'.deriv_eq_of_sameParam hdt,
      planeDet_swap] at hout
    have hpos : ¬ planeDet (deriv (D' i) s) (deriv (D' i) t) < 0 := fun hn =>
      Bool.noConfusion (hout.2 (by linarith))
    have hedge' : P'.edge dt = ds := by rw [← hedge, P'.edge_edge]
    obtain ⟨f, r, hE, hdir, hsame⟩ := hm.exists_erasesVia hm' hag (List.nodup_singleton dt.1)
      (hmem dt ((D'.apply_eq_of_sameParam hdt).trans heq.symm))
    refine ⟨dt, by rw [hedge', hrot], ?_, ?_, f, r, hE, hdir, hsame⟩
    · show o'.out dt = ccw
      rw [hdto]
      cases ccw
      · rfl
      · exact absurd (hccw.1 rfl) hpos
    · show P'.isOver (if o'.out dt then dt else P'.rot dt) = firstOver
      rw [hdto, if_neg (by simp), ← hrot, Bool.eq_iff_iff, hm'.isOver_iff,
        D'.over_iff_of_sameParam hds]
      exact hfirst.symm

/-- **A kink added to a plane diagram is a curl added to its code.**  If the plane diagram `D'` is
the plane diagram `D` with a kink added, then the oriented code of `D'` is the oriented code of
`D` with a curl added, in the oriented form read off the kink: the loop is passed
counterclockwise exactly if the tangent at the second parameter of the new crossing points to the
right of the tangent at the first, and the strand passes over at first exactly if the branch at
the first parameter is the overcrossing. -/
theorem AddsKink.addsOrientedCurl {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i : Fin n}
    {a b s t : ℝ} (hk : AddsKink D D' c r i a b s t) (h : P.Presents o D)
    (h' : P'.Presents o' D') {ccw firstOver : Bool}
    (hccw : ccw = true ↔ planeDet (deriv (D' i) s) (deriv (D' i) t) < 0)
    (hfirst : firstOver = true ↔ D'.IsOver i s) :
    PD.AddsOrientedCurl ccw firstOver ⟨P, o⟩ ⟨P', o'⟩ := by
  obtain ⟨comp, par, hm⟩ := h
  obtain ⟨comp', par', hm'⟩ := h'
  obtain ⟨d, h1, h2, h3, f, r, hE, hdir, -⟩ := hk.exists_curl_of_isMarking hm hm' hccw hfirst
  exact ⟨d, h1, h2, h3, f, r, hE, hdir⟩

/-- **The first move on plane diagrams is the first move on codes, form by form**: if `D'` is
obtained from `D` by a first move of an oriented form, then the oriented code of `D'` is obtained
from the oriented code of `D` by a first move of the same form. -/
theorem IsForwardMove.isOrientedMove_inl {f : Bool × Bool}
    (hm : D.IsForwardMove (.inl f) D') (h : P.Presents o D) (h' : P'.Presents o' D') :
    PD.IsOrientedMove (.inl f) ⟨P, o⟩ ⟨P', o'⟩ := by
  obtain ⟨ccw, firstOver⟩ := f
  obtain ⟨c, r, i, a, b, s, t, hk, hccw, hfirst⟩ := hm
  exact hk.addsOrientedCurl h h' hccw hfirst

/-- **The first move on plane diagrams is the first move on codes**: the codes of two plane
diagrams that differ by a first Reidemeister move differ by a first Reidemeister move. -/
theorem IsOmega1.isOmega1_of_presents (hm : D.IsOmega1 D') (h : P.Presents o D)
    (h' : P'.Presents o' D') : P.IsOmega1 P' := by
  classical
  rcases hm with ⟨c, r, i, a, b, s, t, hk⟩ | ⟨c, r, i, a, b, s, t, hk⟩
  · have hc := hk.addsOrientedCurl h h'
      (ccw := decide (planeDet (deriv (D' i) s) (deriv (D' i) t) < 0))
      (firstOver := decide (D'.IsOver i s)) (by simp) (by simp)
    exact Or.inl ⟨_, PD.IsOrientedMove.addsCurl (X := ⟨P, o⟩) (Y := ⟨P', o'⟩) hc⟩
  · have hc := hk.addsOrientedCurl h' h
      (ccw := decide (planeDet (deriv (D i) s) (deriv (D i) t) < 0))
      (firstOver := decide (D.IsOver i s)) (by simp) (by simp)
    exact Or.inr ⟨_, PD.IsOrientedMove.addsCurl (X := ⟨P', o'⟩) (Y := ⟨P, o⟩) hc⟩

/-- The sign of a crossing, read from either of its two branches: the crossing through the
parameter points `(i, s)` and `(j, t)` is positive exactly if the branch through `(i, s)` is the
overcrossing and the tangent at `(j, t)` points to the left of the tangent at `(i, s)`, or the
branch through `(j, t)` is the overcrossing and its tangent points to the right. -/
theorem localWrithe_eq_ite (E : PlaneDiagram n) {i j : Fin n} {s t : ℝ} (h : E i s = E j t)
    (hne : ¬ SameParam i j s t) : open Classical in
    E.localWrithe (E i s) =
      if (E.IsOver i s ↔ 0 < planeDet (deriv (E i) s) (deriv (E j) t)) then 1 else -1 := by
  have hd := E.planeDet_deriv_ne_zero h hne
  by_cases ho : E.IsOver i s
  · rw [E.localWrithe_of_over h hne ho]
    simp only [ho, true_iff]
  · have ho' : E.IsOver j t := not_not.1 fun hu => ho ((E.isOver_xor h hne).2 hu)
    have hne' : ¬ SameParam j i t s := fun hsame => hne hsame.symm
    rw [h, E.localWrithe_of_over h.symm hne' ho', planeDet_swap]
    simp only [ho, false_iff, not_lt, Left.neg_pos_iff]
    by_cases hpos : 0 < planeDet (deriv (E i) s) (deriv (E j) t)
    · rw [if_neg (not_lt.2 hpos.le), if_neg (not_le.2 hpos)]
    · have hneg : planeDet (deriv (E i) s) (deriv (E j) t) < 0 :=
        lt_of_le_of_ne (not_lt.1 hpos) hd
      rw [if_pos hneg, if_pos hneg.le]

/-- **In a framed first move exactly one of the two curls is entered along the overcrossing**:
the two loops turn the same way and the two crossings have opposite signs, so the strand passes
over when it enters one of the loops and under when it enters the other. -/
theorem AddsTwoCurls.isOver_iff_not {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i : Fin n}
    {a b : ℝ} {p q : ℝ × ℝ} (hk : AddsTwoCurls D D' c r i a b p q) :
    D'.IsOver i p.1 ↔ ¬ D'.IsOver i q.1 := by
  classical
  have hab := hk.lt_add_two_pi
  have hp := hk.fst_mem_arcSelfMeet
  have hq := hk.snd_mem_arcSelfMeet
  have hnep : ¬ SameParam i i p.1 p.2 := fun hs =>
    hp.2.2.1.ne (eq_of_sameParam_of_mem_Icc hab hp.1 hp.2.1 hs)
  have hneq : ¬ SameParam i i q.1 q.2 := fun hs =>
    hq.2.2.1.ne (eq_of_sameParam_of_mem_Icc hab hq.1 hq.2.1 hs)
  have hdp := D'.planeDet_deriv_ne_zero hp.2.2.2 hnep
  have hdq := D'.planeDet_deriv_ne_zero hq.2.2.2 hneq
  have hside := hk.2.2.2.2.1
  have hw := hk.2.2.2.2.2
  rw [D'.localWrithe_eq_ite hp.2.2.2 hnep, D'.localWrithe_eq_ite hq.2.2.2 hneq] at hw
  have hpos : 0 < planeDet (deriv (D' i) p.1) (deriv (D' i) p.2) ↔
      0 < planeDet (deriv (D' i) q.1) (deriv (D' i) q.2) := by
    constructor
    · intro h1
      by_contra h2
      have h3 := hside.2 (lt_of_le_of_ne (not_lt.1 h2) hdq)
      linarith
    · intro h1
      by_contra h2
      have h3 := hside.1 (lt_of_le_of_ne (not_lt.1 h2) hdp)
      linarith
  have key : ∀ (A B : Prop) [Decidable A] [Decidable B],
      (if A then (1 : ℤ) else -1) + (if B then 1 else -1) = 0 → (A ↔ ¬ B) := by
    intro A B _ _ h
    by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB] at h ⊢
  have hx := key _ _ hw
  tauto

/-- **Two curls added to a plane diagram are two curls added to its code.**  If the plane diagram
`D'` is the plane diagram `D` with two curls added, on the same side of the strand and with
crossings of opposite signs, then every code of `D'` is a code of `D` with two curls added in
the sense of the codes: two faces with one side on one arc, passed the same way, with exactly one
of their two darts on an overcrossing strand. -/
theorem AddsTwoCurls.addsTwoCurls_of_presents {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i : Fin n}
    {a b : ℝ} {p q : ℝ × ℝ} (hk : AddsTwoCurls D D' c r i a b p q) (h : P.Presents o D)
    (h' : P'.Presents o' D') : PD.AddsTwoCurls P P' := by
  obtain ⟨comp, par, hm⟩ := h
  obtain ⟨comp', par', hm'⟩ := h'
  have hab := hk.lt_add_two_pi
  obtain ⟨hap, hp12, hpq, hq12, hqb⟩ := hk.parameters
  have hpe : D' i p.1 = D' i p.2 := hk.fst_mem_arcSelfMeet.2.2.2
  have hqe : D' i q.1 = D' i q.2 := hk.snd_mem_arcSelfMeet.2.2.2
  have m1 : p.1 ∈ Icc a b := ⟨hap.le, by linarith⟩
  have m2 : p.2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have m3 : q.1 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have m4 : q.2 ∈ Icc a b := ⟨by linarith, hqb.le⟩
  have hnep : ¬ SameParam i i p.1 p.2 := fun hs =>
    hp12.ne (eq_of_sameParam_of_mem_Icc hab m1 m2 hs)
  have hneq : ¬ SameParam i i q.1 q.2 := fun hs =>
    hq12.ne (eq_of_sameParam_of_mem_Icc hab m3 m4 hs)
  have hcrp : D' i p.1 ∈ D'.crossings := hk.apply_mem_crossings.1
  have hcrq : D' i q.1 ∈ D'.crossings := hk.apply_mem_crossings.2
  have hcrp2 : D' i p.2 ∈ D'.crossings := hpe ▸ hcrp
  have hcrq2 : D' i q.2 ∈ D'.crossings := hqe ▸ hcrq
  -- the old diagram is not changed near its crossings
  have hag : ∀ j u, D j u ∈ D.crossings → D' j u = D j u ∧ deriv (D' j) u = deriv (D j) u ∧
      (D'.IsOver j u ↔ D.IsOver j u) := by
    intro j u hu
    have hC : ¬ OnArc i a b j u := fun hC =>
      hk.1.2.1.notMem_crossings hk.2.1 ((hk.1.2.1.1 j u).2 hC) hu
    have hO : ¬ InArc i a b j u := fun hO => hC hO.onArc
    exact ⟨(hk.1.1 j u hO).1, hk.1.deriv_eq hC, (hk.1.1 j u hO).2⟩
  -- a parameter of the open arc at a crossing is one of the four parameters of the curls
  have hfour : ∀ u ∈ Ioo a b, D' i u ∈ D'.crossings →
      u = p.1 ∨ u = p.2 ∨ u = q.1 ∨ u = q.2 := by
    intro u hu hucr
    have hball : D' i u ∈ Metric.ball c r := (hk.1.2.2.2 i u).2 (inArc_of_mem hu)
    have hu' := Ioo_subset_Icc_self hu
    rw [hk.crossings_eq] at hucr
    rcases hucr with hus | hus | hucr
    · rcases D'.sameParam_or_sameParam hpe hus hnep with h1 | h1
      · exact Or.inl (eq_of_sameParam_of_mem_Icc hab hu' m1 h1)
      · exact Or.inr (Or.inl (eq_of_sameParam_of_mem_Icc hab hu' m2 h1))
    · rcases D'.sameParam_or_sameParam hqe hus hneq with h1 | h1
      · exact Or.inr (Or.inr (Or.inl (eq_of_sameParam_of_mem_Icc hab hu' m3 h1)))
      · exact Or.inr (Or.inr (Or.inr (eq_of_sameParam_of_mem_Icc hab hu' m4 h1)))
    · exact absurd hucr
        (hk.1.2.1.notMem_crossings hk.2.1 (Metric.ball_subset_closedBall hball))
  -- the darts of the two curls: out of the first crossing, into it, into the second, into it
  obtain ⟨d1, hd1, hd1o⟩ := hm'.exists_dart hcrp true
  obtain ⟨d2, hd2, hd2o⟩ := hm'.exists_dart hcrp2 false
  obtain ⟨d3, hd3, hd3o⟩ := hm'.exists_dart hcrq false
  obtain ⟨d4, hd4, hd4o⟩ := hm'.exists_dart hcrq2 false
  have hd2' : SameParam (comp' (P'.opp d2)) i (par' (P'.opp d2)) p.2 := by
    rw [hm'.comp_opp, hm'.par_opp]
    exact hd2
  have hd2o' : o'.out (P'.opp d2) = true := by
    rw [o'.out_opp, hd2o]
    rfl
  have hd3' : SameParam (comp' (P'.opp d3)) i (par' (P'.opp d3)) q.1 := by
    rw [hm'.comp_opp, hm'.par_opp]
    exact hd3
  have hd3o' : o'.out (P'.opp d3) = true := by
    rw [o'.out_opp, hd3o]
    rfl
  -- the three arcs of the code between the four passages
  have e12 : P'.edge d1 = d2 := by
    refine hm'.edge_eq_of_forall_notMem hd1o hd1 hd2 hd2o hp12 fun u hu hcr => ?_
    rcases hfour u ⟨by linarith [hu.1], by linarith [hu.2]⟩ hcr with h | h | h | h <;>
      linarith [hu.1, hu.2]
  have e23 : P'.edge (P'.opp d2) = d3 := by
    refine hm'.edge_eq_of_forall_notMem hd2o' hd2' hd3 hd3o hpq fun u hu hcr => ?_
    rcases hfour u ⟨by linarith [hu.1], by linarith [hu.2]⟩ hcr with h | h | h | h <;>
      linarith [hu.1, hu.2]
  have e34 : P'.edge (P'.opp d3) = d4 := by
    refine hm'.edge_eq_of_forall_notMem hd3o' hd3' hd4 hd4o hq12 fun u hu hcr => ?_
    rcases hfour u ⟨by linarith [hu.1], by linarith [hu.2]⟩ hcr with h | h | h | h <;>
      linarith [hu.1, hu.2]
  -- the points of the darts
  have x1 : D' (comp' d1) (par' d1) = D' i p.1 := D'.apply_eq_of_sameParam hd1
  have x2 : D' (comp' d2) (par' d2) = D' i p.2 := D'.apply_eq_of_sameParam hd2
  have x3 : D' (comp' (P'.opp d3)) (par' (P'.opp d3)) = D' i q.1 :=
    D'.apply_eq_of_sameParam hd3'
  have x4 : D' (comp' d4) (par' d4) = D' i q.2 := D'.apply_eq_of_sameParam hd4
  have hn12 : ¬ SameParam (comp' d1) (comp' d2) (par' d1) (par' d2) := fun hs =>
    hnep ((hd1.symm.trans hs).trans hd2)
  have hn34 : ¬ SameParam (comp' (P'.opp d3)) (comp' d4) (par' (P'.opp d3)) (par' d4) :=
    fun hs => hneq ((hd3'.symm.trans hs).trans hd4)
  have hdetp := D'.planeDet_deriv_ne_zero hpe hnep
  have hdetq := D'.planeDet_deriv_ne_zero hqe hneq
  -- the cyclic order of the darts at the first crossing follows the turning sense of its loop
  have hrotp : (d2 = P'.rot d1 ∧ planeDet (deriv (D' i) p.1) (deriv (D' i) p.2) < 0) ∨
      (d1 = P'.rot d2 ∧ 0 < planeDet (deriv (D' i) p.1) (deriv (D' i) p.2)) := by
    rcases hm'.eq_rot_or_eq_rot (x1.trans (hpe.trans x2.symm)) hn12 with hrot | hrot
    · have hout := hm'.out_eq_rot_iff d1
      rw [← hrot, hd1o, hd2o, D'.deriv_eq_of_sameParam hd1, D'.deriv_eq_of_sameParam hd2] at hout
      exact Or.inl ⟨hrot, lt_of_le_of_ne (not_lt.1 fun hp => Bool.noConfusion (hout.2 hp)) hdetp⟩
    · have hout := hm'.out_eq_rot_iff d2
      rw [← hrot, hd1o, hd2o, D'.deriv_eq_of_sameParam hd1, D'.deriv_eq_of_sameParam hd2,
        planeDet_swap] at hout
      refine Or.inr ⟨hrot, ?_⟩
      by_contra hcon
      have hneg := lt_of_le_of_ne (not_lt.1 hcon) hdetp
      exact Bool.noConfusion (hout.2 (by linarith))
  -- and likewise at the second crossing
  have hrotq : (d4 = P'.rot (P'.opp d3) ∧ planeDet (deriv (D' i) q.1) (deriv (D' i) q.2) < 0) ∨
      (P'.opp d3 = P'.rot d4 ∧ 0 < planeDet (deriv (D' i) q.1) (deriv (D' i) q.2)) := by
    rcases hm'.eq_rot_or_eq_rot (x3.trans (hqe.trans x4.symm)) hn34 with hrot | hrot
    · have hout := hm'.out_eq_rot_iff (P'.opp d3)
      rw [← hrot, hd3o', hd4o, D'.deriv_eq_of_sameParam hd3', D'.deriv_eq_of_sameParam hd4]
        at hout
      exact Or.inl ⟨hrot, lt_of_le_of_ne (not_lt.1 fun hp => Bool.noConfusion (hout.2 hp)) hdetq⟩
    · have hout := hm'.out_eq_rot_iff d4
      rw [← hrot, hd3o', hd4o, D'.deriv_eq_of_sameParam hd3', D'.deriv_eq_of_sameParam hd4,
        planeDet_swap] at hout
      refine Or.inr ⟨hrot, ?_⟩
      by_contra hcon
      have hneg := lt_of_le_of_ne (not_lt.1 hcon) hdetq
      exact Bool.noConfusion (hout.2 (by linarith))
  -- the two crossings of the curls are different, and they are the crossings to be erased
  have y1 : D' (comp' (d1.1, 0)) (par' (d1.1, 0)) = D' i p.1 := by
    rw [← hm'.apply_dart_eq d1]
    exact x1
  have y3 : D' (comp' (d3.1, 0)) (par' (d3.1, 0)) = D' i q.1 :=
    (hm'.apply_dart_eq (P'.opp d3)).symm.trans x3
  have hc13 : d1.1 ≠ d3.1 := fun hc => hk.apply_ne (by rw [← y1, ← y3, hc])
  have hmem : ∀ x y : P'.Crossing,
      (D' (comp' (x, 0)) (par' (x, 0)) = D' i p.1 ∧ D' (comp' (y, 0)) (par' (y, 0)) = D' i q.1) ∨
        (D' (comp' (x, 0)) (par' (x, 0)) = D' i q.1 ∧
          D' (comp' (y, 0)) (par' (y, 0)) = D' i p.1) →
      ∀ z, z ∈ [x, y] ↔ D' (comp' (z, 0)) (par' (z, 0)) ∉ D.crossings := by
    intro x y hxy z
    have hinj : ∀ w : P'.Crossing, D' (comp' (z, 0)) (par' (z, 0)) =
        D' (comp' (w, 0)) (par' (w, 0)) → z = w := fun w hw =>
      hm'.bijOn.injOn (mem_univ _) (mem_univ _) hw
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · rcases hxy with ⟨hx, -⟩ | ⟨hx, -⟩
        · rw [hx]
          exact hk.apply_notMem_crossings.1
        · rw [hx]
          exact hk.apply_notMem_crossings.2
      · rcases hxy with ⟨-, hy⟩ | ⟨-, hy⟩
        · rw [hy]
          exact hk.apply_notMem_crossings.2
        · rw [hy]
          exact hk.apply_notMem_crossings.1
    · intro hz
      have hz' : D' (comp' (z, 0)) (par' (z, 0)) ∈ D'.crossings := hm'.mem_crossings (z, 0)
      rw [hk.crossings_eq] at hz'
      rcases hz' with hz' | hz' | hz'
      · rcases hxy with ⟨hx, -⟩ | ⟨-, hy⟩
        · exact Or.inl (hinj x (hz'.trans hx.symm))
        · exact Or.inr (hinj y (hz'.trans hy.symm))
      · rcases hxy with ⟨-, hy⟩ | ⟨hx, -⟩
        · exact Or.inr (hinj y (hz'.trans hy.symm))
        · exact Or.inl (hinj x (hz'.trans hx.symm))
      · exact absurd hz' hz
  have hnodup : ∀ {x y : P'.Crossing}, x ≠ y → [x, y].Nodup := fun {x y} hxy =>
    List.nodup_cons.2 ⟨by rw [List.mem_singleton]; exact hxy, List.nodup_singleton y⟩
  -- exactly one of the two curls is entered along an overcrossing strand
  have hov : P'.isOver d1 ≠ P'.isOver (P'.opp d3) := by
    intro heq
    have h1 : P'.isOver d1 = true ↔ D'.IsOver i p.1 := by
      rw [hm'.isOver_iff, D'.over_iff_of_sameParam hd1]
    have h3 : P'.isOver (P'.opp d3) = true ↔ D'.IsOver i q.1 := by
      rw [hm'.isOver_iff, D'.over_iff_of_sameParam hd3']
    have h13 := hk.isOver_iff_not
    rw [← h1, ← h3, heq] at h13
    exact (iff_not_self h13)
  have hside := hk.2.2.2.2.1
  rcases hrotp with ⟨hrp, hnp⟩ | ⟨hrp, hpp⟩
  · -- both loops are passed counterclockwise
    rcases hrotq with ⟨hrq, -⟩ | ⟨-, hpq'⟩
    · obtain ⟨f, r', hE, -, -⟩ := hm.exists_erasesVia hm' hag (hnodup hc13)
        (hmem d1.1 d3.1 (Or.inl ⟨y1, y3⟩))
      refine ⟨d1, P'.opp d3, hc13, by rw [e12, hrp], by rw [e34, hrq], ?_, hov, f, r', hE⟩
      rw [← hrp, e23, PD.opp_opp]
    · exact absurd (hside.1 hnp) (not_lt.2 hpq'.le)
  · -- both loops are passed clockwise
    rcases hrotq with ⟨-, hnq⟩ | ⟨hrq, -⟩
    · exact absurd (hside.2 hnq) (not_lt.2 hpp.le)
    · have hc4 : d4.1 = d3.1 := (congrArg Prod.fst hrq).symm
      have hc2 : d2.1 = d1.1 := (congrArg Prod.fst hrp).symm
      have hc42 : d4.1 ≠ d2.1 := by
        rw [hc4, hc2]
        exact fun hc => hc13 hc.symm
      obtain ⟨f, r', hE, -, -⟩ := hm.exists_erasesVia hm' hag (hnodup hc42)
        (hmem d4.1 d2.1 (Or.inr ⟨by rw [hc4]; exact y3, by rw [hc2]; exact y1⟩))
      have e43 : P'.edge d4 = P'.opp d3 := by rw [← e34, P'.edge_edge]
      have e21 : P'.edge d2 = d1 := by rw [← e12, P'.edge_edge]
      have e32 : P'.edge d3 = P'.opp d2 := by rw [← e23, P'.edge_edge]
      refine ⟨d4, d2, hc42, by rw [e43, hrq], by rw [e21, hrp], ?_, ?_, f, r', hE⟩
      · rw [← hrq, PD.opp_opp, e32]
      · intro heq
        apply hov
        rw [hrp, hrq]
        show P'.isOver (d2.1, d2.2 + 1) = P'.isOver (d4.1, d4.2 + 1)
        rw [P'.isOver_rot, P'.isOver_rot]
        show (!P'.isOver d2) = !P'.isOver d4
        rw [heq]

/-- **The framed first move on plane diagrams is the framed first move on codes**: the codes of
two plane diagrams that differ by a framed first Reidemeister move differ by a framed first
Reidemeister move. -/
theorem IsFOmega1.isFOmega1_of_presents (hm : D.IsFOmega1 D') (h : P.Presents o D)
    (h' : P'.Presents o' D') : P.IsFOmega1 P' := by
  rcases hm with ⟨c, r, i, a, b, p, q, hk⟩ | ⟨c, r, i, a, b, p, q, hk⟩
  · exact Or.inl (hk.addsTwoCurls_of_presents h h')
  · exact Or.inr (hk.addsTwoCurls_of_presents h' h)

/-- **A strand pushed over another in a plane diagram is a bigon added to its code, dart by
dart.**  Let the code `P` be placed on the plane diagram `D` and the code `P'` on the plane
diagram `D'`, which is `D` with one strand pushed over another.  Then `P'` has a face with two
sides, of the oriented form read off the plane diagram, and `P` is `P'` with the two crossings of
this face erased, by a relabelling which carries directions to directions and every dart of `P`
to a dart of `P'` at the same parameter point. -/
theorem AddsBigon.exists_bigon_of_isMarking {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j : Fin n}
    {a b a' b' : ℝ} {p q : ℝ × ℝ} (hk : AddsBigon D D' c r i j a b a' b' p q)
    {comp : P.Dart → Fin n} {par : P.Dart → ℝ} {comp' : P'.Dart → Fin n} {par' : P'.Dart → ℝ}
    (hm : P.IsMarking o D comp par) (hm' : P'.IsMarking o' D' comp' par')
    {parallel firstPositive : Bool} (hpar : parallel = true ↔ p.2 < q.2)
    (hfirst : firstPositive = true ↔ 0 < planeDet (deriv (D' i) p.1) (deriv (D' j) p.2)) :
    ∃ A B : P'.Dart, A.1 ≠ B.1 ∧ P'.edge (P'.rot A) = B ∧ P'.edge (P'.rot B) = A ∧
      P'.isOver A = true ∧ P'.isOver B = false ∧ (parallel = true ↔ o'.out A ≠ o'.out B) ∧
      (firstPositive = true ↔ P'.sign o' (if o'.out A then A.1 else B.1) = 1) ∧
      ∃ (f : P.Crossing → P'.Crossing) (r : P.Crossing → ZMod 4),
        P'.ErasesVia [A.1, B.1] P f r ∧ (∀ x i, o'.out (f x, i + r x) = o.out (x, i)) ∧
        ∀ x i, SameParam (comp (x, i)) (comp' (f x, i + r x)) (par (x, i))
          (par' (f x, i + r x)) := by
  have hsign := hk.planeDet_pos_iff_neg
  have hp := hk.fst_mem_arcMeet
  have hq := hk.snd_mem_arcMeet
  have hpq := hk.fst_lt
  have hnp : ¬ SameParam i j p.1 p.2 := hk.not_sameParam hp.1 hp.2.1
  have hnq : ¬ SameParam i j q.1 q.2 := hk.not_sameParam hq.1 hq.2.1
  have hcrp : D' i p.1 ∈ D'.crossings := hk.apply_mem_crossings hp
  have hcrq : D' i q.1 ∈ D'.crossings := hk.apply_mem_crossings hq
  have hcrp2 : D' j p.2 ∈ D'.crossings := hp.2.2 ▸ hcrp
  have hcrq2 : D' j q.2 ∈ D'.crossings := hq.2.2 ▸ hcrq
  have hdp := D'.planeDet_deriv_ne_zero hp.2.2 hnp
  have hdq := D'.planeDet_deriv_ne_zero hq.2.2 hnq
  -- the old diagram is not changed near its crossings
  have hag : ∀ l u, D l u ∈ D.crossings → D' l u = D l u ∧ deriv (D' l) u = deriv (D l) u ∧
      (D'.IsOver l u ↔ D.IsOver l u) := by
    intro l u hu
    have hC : ¬ (OnArc i a b l u ∨ OnArc j a' b' l u) := fun hC =>
      hk.notMem_crossings_of_mem_closedBall ((hk.1.2.1.1 l u).2 hC) hu
    have hO : ¬ (InArc i a b l u ∨ InArc j a' b' l u) := fun hO =>
      hC (hO.imp InArc.onArc InArc.onArc)
    exact ⟨(hk.1.1 l u hO).1, hk.1.deriv_eq hC, (hk.1.1 l u hO).2⟩
  -- a parameter of the upper arc at a crossing is one of the two upper parameters
  have hupper : ∀ u ∈ Icc a b, D' i u ∈ D'.crossings → u = p.1 ∨ u = q.1 := by
    intro u hu hucr
    have hself : ∀ v ∈ Icc a b, D' i u = D' i v → u = v := by
      intro v hv huv
      by_contra hne
      have hmem : (min u v, max u v) ∈ D'.arcSelfMeet i a b := by
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
          exact ⟨hu, hv, hlt, huv⟩
        · rw [min_eq_right hlt.le, max_eq_left hlt.le]
          exact ⟨hv, hu, hlt, huv.symm⟩
      rw [hk.2.2.2.2.1] at hmem
      exact hmem
    rw [hk.crossings_eq] at hucr
    rcases hucr with hus | hus | hucr
    · exact Or.inl (hself p.1 hp.1 hus)
    · exact Or.inr (hself q.1 hq.1 hus)
    · exact absurd hucr (hk.notMem_crossings_of_mem_closedBall
        ((hk.1.2.2.1 i u).2 (Or.inl (onArc_of_mem hu))))
  -- a parameter of the lower arc at a crossing is one of the two lower parameters
  have hlower : ∀ u ∈ Icc a' b', D' j u ∈ D'.crossings → u = p.2 ∨ u = q.2 := by
    intro u hu hucr
    have hself : ∀ v ∈ Icc a' b', D' j u = D' j v → u = v := by
      intro v hv huv
      by_contra hne
      have hmem : (min u v, max u v) ∈ D'.arcSelfMeet j a' b' := by
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · rw [min_eq_left hlt.le, max_eq_right hlt.le]
          exact ⟨hu, hv, hlt, huv⟩
        · rw [min_eq_right hlt.le, max_eq_left hlt.le]
          exact ⟨hv, hu, hlt, huv.symm⟩
      rw [hk.2.2.2.2.2.1] at hmem
      exact hmem
    rw [hk.crossings_eq] at hucr
    rcases hucr with hus | hus | hucr
    · exact Or.inl (hself p.2 hp.2.1 (hus.trans hp.2.2))
    · exact Or.inr (hself q.2 hq.2.1 (hus.trans hq.2.2))
    · exact absurd hucr (hk.notMem_crossings_of_mem_closedBall
        ((hk.1.2.2.1 j u).2 (Or.inr (onArc_of_mem hu))))
  -- the darts of the upper arc: out of the first crossing, into the second
  obtain ⟨dA, hA, hAo⟩ := hm'.exists_dart hcrp true
  obtain ⟨dC, hC, hCo⟩ := hm'.exists_dart hcrq false
  have eAC : P'.edge dA = dC := by
    refine hm'.edge_eq_of_forall_notMem hAo hA hC hCo hpq fun u hu hcr => ?_
    rcases hupper u ⟨hp.1.1.trans hu.1.le, hu.2.le.trans hq.1.2⟩ hcr with h | h <;>
      linarith [hu.1, hu.2]
  -- the darts of the lower arc, at the first crossing and at the second
  obtain ⟨dB, dE, hB, hE, eBE, hBq⟩ : ∃ dB dE : P'.Dart, SameParam (comp' dB) j (par' dB) p.2 ∧
      SameParam (comp' dE) j (par' dE) q.2 ∧ P'.edge dB = dE ∧
      (o'.out dB = true ↔ p.2 < q.2) := by
    rcases lt_or_gt_of_ne hk.snd_ne with hlt | hlt
    · obtain ⟨dB, hB, hBo⟩ := hm'.exists_dart hcrp2 true
      obtain ⟨dE, hE, hEo⟩ := hm'.exists_dart hcrq2 false
      refine ⟨dB, dE, hB, hE, hm'.edge_eq_of_forall_notMem hBo hB hE hEo hlt fun u hu hcr => ?_,
        fun _ => hlt, fun _ => hBo⟩
      rcases hlower u ⟨hp.2.1.1.trans hu.1.le, hu.2.le.trans hq.2.1.2⟩ hcr with h | h <;>
        linarith [hu.1, hu.2]
    · obtain ⟨dB, hB, hBo⟩ := hm'.exists_dart hcrp2 false
      obtain ⟨dE, hE, hEo⟩ := hm'.exists_dart hcrq2 true
      have hEB : P'.edge dE = dB := by
        refine hm'.edge_eq_of_forall_notMem hEo hE hB hBo hlt fun u hu hcr => ?_
        rcases hlower u ⟨hq.2.1.1.trans hu.1.le, hu.2.le.trans hp.2.1.2⟩ hcr with h | h <;>
          linarith [hu.1, hu.2]
      refine ⟨dB, dE, hB, hE, by rw [← hEB, P'.edge_edge], fun hBt => ?_, fun hlt' => ?_⟩
      · rw [hBo] at hBt
        exact Bool.noConfusion hBt
      · exact absurd hlt' (not_lt.2 hlt.le)
  have hEo : o'.out dE = !o'.out dB := by rw [← eBE, o'.out_edge]
  -- the points of the darts
  have xA : D' (comp' dA) (par' dA) = D' i p.1 := D'.apply_eq_of_sameParam hA
  have xB : D' (comp' dB) (par' dB) = D' j p.2 := D'.apply_eq_of_sameParam hB
  have xC : D' (comp' dC) (par' dC) = D' i q.1 := D'.apply_eq_of_sameParam hC
  have xE : D' (comp' dE) (par' dE) = D' j q.2 := D'.apply_eq_of_sameParam hE
  have hnAB : ¬ SameParam (comp' dA) (comp' dB) (par' dA) (par' dB) := fun hs =>
    hnp ((hA.symm.trans hs).trans hB)
  have hnCE : ¬ SameParam (comp' dC) (comp' dE) (par' dC) (par' dE) := fun hs =>
    hnq ((hC.symm.trans hs).trans hE)
  -- the cyclic order of the darts at the first crossing, and the sense of the crossing
  have hrotp : (dB = P'.rot dA ∧ (o'.out dB = true ↔
        0 < planeDet (deriv (D' i) p.1) (deriv (D' j) p.2))) ∨
      (dA = P'.rot dB ∧ (o'.out dB = true ↔
        planeDet (deriv (D' i) p.1) (deriv (D' j) p.2) < 0)) := by
    rcases hm'.eq_rot_or_eq_rot (xA.trans (hp.2.2.trans xB.symm)) hnAB with hrot | hrot
    · have hout := hm'.out_eq_rot_iff dA
      rw [← hrot, hAo, D'.deriv_eq_of_sameParam hA, D'.deriv_eq_of_sameParam hB] at hout
      exact Or.inl ⟨hrot, ⟨fun h => hout.1 h.symm, fun h => (hout.2 h).symm⟩⟩
    · have hout := hm'.out_eq_rot_iff dB
      rw [← hrot, hAo, D'.deriv_eq_of_sameParam hA, D'.deriv_eq_of_sameParam hB,
        planeDet_swap] at hout
      exact Or.inr ⟨hrot, ⟨fun h => by linarith [hout.1 h], fun h => hout.2 (by linarith)⟩⟩
  -- and at the second crossing
  have hrotq : (dE = P'.rot dC ∧ (o'.out dE = false ↔
        0 < planeDet (deriv (D' i) q.1) (deriv (D' j) q.2))) ∨
      (dC = P'.rot dE ∧ (o'.out dE = false ↔
        planeDet (deriv (D' i) q.1) (deriv (D' j) q.2) < 0)) := by
    rcases hm'.eq_rot_or_eq_rot (xC.trans (hq.2.2.trans xE.symm)) hnCE with hrot | hrot
    · have hout := hm'.out_eq_rot_iff dC
      rw [← hrot, hCo, D'.deriv_eq_of_sameParam hC, D'.deriv_eq_of_sameParam hE] at hout
      exact Or.inl ⟨hrot, ⟨fun h => hout.1 h.symm, fun h => (hout.2 h).symm⟩⟩
    · have hout := hm'.out_eq_rot_iff dE
      rw [← hrot, hCo, D'.deriv_eq_of_sameParam hC, D'.deriv_eq_of_sameParam hE,
        planeDet_swap] at hout
      exact Or.inr ⟨hrot, ⟨fun h => by linarith [hout.1 h], fun h => hout.2 (by linarith)⟩⟩
  have hEB : o'.out dE = false ↔ o'.out dB = true := by
    rw [hEo]
    cases o'.out dB <;> simp
  -- the two crossings are different, and they are the crossings to be erased
  have yA : D' (comp' (dA.1, 0)) (par' (dA.1, 0)) = D' i p.1 :=
    (hm'.apply_dart_eq dA).symm.trans xA
  have yC : D' (comp' (dC.1, 0)) (par' (dC.1, 0)) = D' i q.1 :=
    (hm'.apply_dart_eq dC).symm.trans xC
  have hcAC : dA.1 ≠ dC.1 := fun hc => hk.apply_ne (by rw [← yA, ← yC, hc])
  have hmem : ∀ x y : P'.Crossing,
      (D' (comp' (x, 0)) (par' (x, 0)) = D' i p.1 ∧ D' (comp' (y, 0)) (par' (y, 0)) = D' i q.1) ∨
        (D' (comp' (x, 0)) (par' (x, 0)) = D' i q.1 ∧
          D' (comp' (y, 0)) (par' (y, 0)) = D' i p.1) →
      ∀ z, z ∈ [x, y] ↔ D' (comp' (z, 0)) (par' (z, 0)) ∉ D.crossings := by
    intro x y hxy z
    have hinj : ∀ w : P'.Crossing, D' (comp' (z, 0)) (par' (z, 0)) =
        D' (comp' (w, 0)) (par' (w, 0)) → z = w := fun w hw =>
      hm'.bijOn.injOn (mem_univ _) (mem_univ _) hw
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl)
      · rcases hxy with ⟨hx, -⟩ | ⟨hx, -⟩
        · rw [hx]
          exact hk.apply_notMem_crossings hp
        · rw [hx]
          exact hk.apply_notMem_crossings hq
      · rcases hxy with ⟨-, hy⟩ | ⟨-, hy⟩
        · rw [hy]
          exact hk.apply_notMem_crossings hq
        · rw [hy]
          exact hk.apply_notMem_crossings hp
    · intro hz
      have hz' : D' (comp' (z, 0)) (par' (z, 0)) ∈ D'.crossings := hm'.mem_crossings (z, 0)
      rw [hk.crossings_eq] at hz'
      rcases hz' with hz' | hz' | hz'
      · rcases hxy with ⟨hx, -⟩ | ⟨-, hy⟩
        · exact Or.inl (hinj x (hz'.trans hx.symm))
        · exact Or.inr (hinj y (hz'.trans hy.symm))
      · rcases hxy with ⟨-, hy⟩ | ⟨hx, -⟩
        · exact Or.inr (hinj y (hz'.trans hy.symm))
        · exact Or.inl (hinj x (hz'.trans hx.symm))
      · exact absurd hz' hz
  have hnodup : ∀ {x y : P'.Crossing}, x ≠ y → [x, y].Nodup := fun {x y} hxy =>
    List.nodup_cons.2 ⟨by rw [List.mem_singleton]; exact hxy, List.nodup_singleton y⟩
  -- the upper strand passes over at both crossings
  have oA : P'.isOver dA = true := by
    rw [hm'.isOver_iff, D'.over_iff_of_sameParam hA]
    exact hk.2.2.2.2.2.2.2.2.1
  have oC : P'.isOver dC = true := by
    rw [hm'.isOver_iff, D'.over_iff_of_sameParam hC]
    exact hk.2.2.2.2.2.2.2.2.2
  have oB : P'.isOver dB = false := by
    rw [← Bool.not_eq_true, hm'.isOver_iff, D'.over_iff_of_sameParam hB]
    exact hk.not_isOver_snd.1
  have oE : P'.isOver dE = false := by
    rw [← Bool.not_eq_true, hm'.isOver_iff, D'.over_iff_of_sameParam hE]
    exact hk.not_isOver_snd.2
  -- the sign of the first crossing of the code
  have hsgn : firstPositive = true ↔ P'.sign o' dA.1 = 1 := by
    rw [hfirst, ← hm'.localWrithe_eq dA.1, yA,
      D'.localWrithe_of_over hp.2.2 hnp hk.2.2.2.2.2.2.2.2.1]
    constructor
    · intro hpos
      rw [if_pos hpos]
    · intro hone
      by_contra hpos
      rw [if_neg hpos] at hone
      exact absurd hone (by decide)
  rcases hrotp with ⟨hrp, hsp⟩ | ⟨hrp, hsp⟩
  · rcases hrotq with ⟨hrq, hsq⟩ | ⟨hrq, hsq⟩
    · -- excluded: the two crossings would have the same sense
      exfalso
      have h1 : 0 < planeDet (deriv (D' i) p.1) (deriv (D' j) p.2) ↔
          0 < planeDet (deriv (D' i) q.1) (deriv (D' j) q.2) := hsp.symm.trans (hEB.symm.trans hsq)
      by_cases h2 : 0 < planeDet (deriv (D' i) q.1) (deriv (D' j) q.2)
      · linarith [hsign.1 (h1.2 h2)]
      · exact h2 (h1.1 (hsign.2 (lt_of_le_of_ne (not_lt.1 h2) hdq)))
    · -- the face with two sides lies to the left of the upper strand
      have hcE : dE.1 = dC.1 := (congrArg Prod.fst hrq).symm
      have hcAE : dA.1 ≠ dE.1 := by
        rw [hcE]
        exact hcAC
      obtain ⟨f, r', hEr, hdir, hsame⟩ := hm.exists_erasesVia hm' hag (hnodup hcAE)
        (hmem dA.1 dE.1 (Or.inl ⟨yA, by rw [hcE]; exact yC⟩))
      refine ⟨dA, dE, hcAE, by rw [← hrp, eBE], by rw [← hrq, ← eAC, P'.edge_edge], oA, oE, ?_,
        ?_, f, r', hEr, hdir, hsame⟩
      · show parallel = true ↔ o'.out dA ≠ o'.out dE
        rw [hpar, ← hBq, hAo, hEo]
        cases o'.out dB <;> simp
      · show firstPositive = true ↔ P'.sign o' (if o'.out dA then dA.1 else dE.1) = 1
        rw [hAo, if_pos rfl]
        exact hsgn
  · rcases hrotq with ⟨hrq, hsq⟩ | ⟨hrq, hsq⟩
    · -- the face with two sides lies to the right of the upper strand
      have hcB : dB.1 = dA.1 := (congrArg Prod.fst hrp).symm
      have hcCB : dC.1 ≠ dB.1 := by
        rw [hcB]
        exact fun hc => hcAC hc.symm
      obtain ⟨f, r', hEr, hdir, hsame⟩ := hm.exists_erasesVia hm' hag (hnodup hcCB)
        (hmem dC.1 dB.1 (Or.inr ⟨yC, by rw [hcB]; exact yA⟩))
      refine ⟨dC, dB, hcCB, by rw [← hrq, ← eBE, P'.edge_edge], by rw [← hrp, eAC], oC, oB, ?_,
        ?_, f, r', hEr, hdir, hsame⟩
      · show parallel = true ↔ o'.out dC ≠ o'.out dB
        rw [hpar, ← hBq, hCo]
        cases o'.out dB <;> simp
      · show firstPositive = true ↔ P'.sign o' (if o'.out dC then dC.1 else dB.1) = 1
        rw [hCo, if_neg Bool.false_ne_true, hcB]
        exact hsgn
    · -- excluded: the two crossings would have the same sense
      exfalso
      have h1 : planeDet (deriv (D' i) p.1) (deriv (D' j) p.2) < 0 ↔
          planeDet (deriv (D' i) q.1) (deriv (D' j) q.2) < 0 := hsp.symm.trans (hEB.symm.trans hsq)
      by_cases h2 : planeDet (deriv (D' i) q.1) (deriv (D' j) q.2) < 0
      · linarith [hsign.2 h2, h1.2 h2]
      · have h3 : ¬ 0 < planeDet (deriv (D' i) p.1) (deriv (D' j) p.2) := fun h => h2 (hsign.1 h)
        exact h2 (h1.1 (lt_of_le_of_ne (not_lt.1 h3) hdp))

/-- **A strand pushed over another in a plane diagram is a bigon added to its code**, form by
form.  If the plane diagram `D'` is the plane diagram `D` with one strand pushed over another,
then the oriented code of `D'` is the oriented code of `D` with a bigon added in the sense of the
codes, in the oriented form read off the plane diagram: the two arcs between the new crossings
bound a face with two sides, the two strands run along it in the same direction exactly if the
lower arc meets the two crossings in the same order as the upper arc, and the crossing met first
along the upper strand is positive exactly if the tangent of the lower arc points to the left of
the tangent of the upper arc there. -/
theorem AddsBigon.addsOrientedBigon {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j : Fin n}
    {a b a' b' : ℝ} {p q : ℝ × ℝ} (hk : AddsBigon D D' c r i j a b a' b' p q)
    (h : P.Presents o D) (h' : P'.Presents o' D') {parallel firstPositive : Bool}
    (hpar : parallel = true ↔ p.2 < q.2)
    (hfirst : firstPositive = true ↔ 0 < planeDet (deriv (D' i) p.1) (deriv (D' j) p.2)) :
    PD.AddsOrientedBigon parallel firstPositive ⟨P, o⟩ ⟨P', o'⟩ := by
  obtain ⟨comp, par, hm⟩ := h
  obtain ⟨comp', par', hm'⟩ := h'
  obtain ⟨A, B, h1, h2, h3, h4, h5, h6, h7, f, r, hE, hdir, -⟩ :=
    hk.exists_bigon_of_isMarking hm hm' hpar hfirst
  exact ⟨A, B, h1, h2, h3, h4, h5, h6, h7, f, r, hE, hdir⟩

/-- **The second move on plane diagrams is the second move on codes, form by form**: if `D'` is
obtained from `D` by a second move of an oriented form, then the oriented code of `D'` is obtained
from the oriented code of `D` by a second move of the same form. -/
theorem IsForwardMove.isOrientedMove_inr_inl {f : Bool × Bool}
    (hm : D.IsForwardMove (.inr (.inl f)) D') (h : P.Presents o D) (h' : P'.Presents o' D') :
    PD.IsOrientedMove (.inr (.inl f)) ⟨P, o⟩ ⟨P', o'⟩ := by
  obtain ⟨parallel, firstPositive⟩ := f
  obtain ⟨c, r, i, j, a, b, a', b', p, q, hk, hpar, hfirst⟩ := hm
  exact ⟨hk.addsOrientedBigon h h' hpar hfirst, PD.sameGenus _ _⟩

/-- A strand pushed over another in a plane diagram is a second move, in the adding direction,
between its codes. -/
theorem AddsBigon.isOmega2_of_presents {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j : Fin n}
    {a b a' b' : ℝ} {p q : ℝ × ℝ} (hk : AddsBigon D D' c r i j a b a' b' p q)
    (h : P.Presents o D) (h' : P'.Presents o' D') : P.IsOmega2 P' := by
  classical
  have hm : PD.IsOrientedMove (.inr (.inl (decide (p.2 < q.2),
      decide (0 < planeDet (deriv (D' i) p.1) (deriv (D' j) p.2))))) ⟨P, o⟩ ⟨P', o'⟩ :=
    IsForwardMove.isOrientedMove_inr_inl
      ⟨c, r, i, j, a, b, a', b', p, q, hk, by simp, by simp⟩ h h'
  exact ⟨Or.inl (PD.IsOrientedMove.addsBigon hm), hm.2⟩

/-- **The second move on plane diagrams is the second move on codes**: the codes of two plane
diagrams that differ by a second Reidemeister move differ by a second Reidemeister move. -/
theorem IsOmega2.isOmega2_of_presents (hm : D.IsOmega2 D') (h : P.Presents o D)
    (h' : P'.Presents o' D') : P.IsOmega2 P' := by
  rcases hm with ⟨c, r, i, j, a, b, a', b', p, q, hk⟩ | ⟨c, r, i, j, a, b, a', b', p, q, hk⟩
  · exact hk.isOmega2_of_presents h h'
  · exact (hk.isOmega2_of_presents h' h).symm

end PlaneDiagram

end Diagram
