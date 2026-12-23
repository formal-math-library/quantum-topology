/-
Tests for single Reidemeister moves and the framed first move of diagrams on a surface.
-/
import Canon.Diagram.SurfaceMoves
import Canon.Diagram.MarkedMoves.Sanity
import Canon.Lemmas.ComplementaryLemmas.Diagram.FlippedClasp
import Canon.Lemmas.ComplementaryLemmas.Diagram.LinkIsotopy
import Canon.Lemmas.Diagram.ClaspKink
import Canon.Lemmas.Diagram.MarkedMoveVertices
import Canon.Lemmas.Diagram.PlaneMoveWrithe

/-!
# Tests: one Reidemeister move on a surface, plain or framed

## The framed first move

* The two kinks are two vertices at different points of the disc, on an arc which had none
  (`AddsTwoKinks.vertices`), a proper arc of the circle on which the four parameters follow
  each other (`AddsTwoKinks.arc_lt`).
* The signs of all other points stay (`AddsTwoKinks.selfSign_eq`), so the move keeps the Tait
  number of every component, which is the blackboard framing (`IsFramedMove1.tait_eq`).  Hence
  it is never a first move (`IsFramedMove1.not_isMove1`).
* It is symmetric and changes the diagram (`IsFramedMove1.symm`, `not_isFramedMove1_self`).
* In the plane it is the framed first move of plane diagrams (`isFramedMove1_ofPlane`), and the
  signs of the two kinks are the writhes of the two crossings
  (`AddsTwoKinks.localWrithe_ofPlane`).
* Non-examples: two kinks of the same sign, and one kink (`not_isFramedMove1_kinks_of_ne`,
  `not_isFramedMove1_circle_kink`).

## One move

* Each move of the list gives the relation, with every component in its place
  (`IsReidemeisterRelatedVia.of_isMove1`, `of_isFramedMove1`, `of_isMove2`, `of_isMove3`).
* `FΩ₁` keeps the Tait numbers and `Ω₁` changes one of them
  (`IsReidemeisterRelatedVia.tait_of_first_move`).
* In the plane the relation contains the moves of plane diagrams, for both lists
  (`isReidemeisterRelatedVia_ofPlane`), and one framed move of plane knot diagrams keeps the
  writhe, which is the Tait number (`isReidemeisterRelatedVia_ofPlane_knot`).
* The relation is symmetric, with the inverse correspondence (`IsReidemeisterRelatedVia.symm`),
  and it does not see isotopies of the surface before or after
  (`IsReidemeisterRelatedVia.of_linkIsotopicVia_left`, `of_linkIsotopicVia_right`); renumbering the
  components of a diagram is recorded by the correspondence
  (`IsReidemeisterRelatedVia.reindex_left`).
* The relation is one between link diagrams: it does not see which of two opposite corners is
  marked at a vertex, since both make the same branch the upper one
  (`isReidemeisterRelatedVia_congr`).  For example, a kink is added to a circle beside a clasp by
  one move, whichever of two opposite corners is marked at a vertex of the clasp afterwards
  (`isReidemeisterRelatedVia_flippedClasp`).
* One plain move is a sequence of isotopies and moves
  (`IsReidemeisterRelatedVia.moveEquivalentVia`).
* The correspondence keeps every component in its connected component of the surface
  (`IsReidemeisterRelatedVia.connectedComponent_apply_eq`).
* One move is not no move: one of the two diagrams has a vertex
  (`IsReidemeisterRelatedVia.exists_vertex`); a framed move from a diagram without vertices
  leads to a diagram with two vertices (`IsReidemeisterRelatedVia.exists_vertices_of_framed`).
* Examples and non-examples: the round circle and the circle with a kink are one move apart
  but not one framed move apart (`exists_isReidemeisterRelatedVia_kink`); the round circle and
  the circle with two kinks of opposite signs, whose Tait number is `0`, are one framed move
  apart (`exists_isReidemeisterRelatedVia_two_kinks`); a finger pushed over a circle and a strand
  moved across a crossing are one move apart in both senses
  (`exists_isReidemeisterRelatedVia_finger`, `exists_isReidemeisterRelatedVia_strand`); the
  round circle is not one move apart from itself (`exists_not_isReidemeisterRelatedVia_circle`).
* The correspondence is part of the relation: a kink added to a circle beside a clasp gives
  the relation only for correspondences which keep the circle in its place
  (`exists_isReidemeisterRelatedVia_clasp`).
-/

namespace Diagram

namespace MarkedDiagram

open scoped Manifold ContDiff

open ComplementaryLemmas (LinkIsotopicVia)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {n n' n'' : ℕ}

/-! ### The framed first move -/

/-- The framed first move creates two vertices of one component inside the disc: the
parameters `s`, `t` and the parameters `s'`, `t'` are pairs of different points of the `i`-th
circle with the same image; the two images are different points of the surface and lie in the
disc; and the arc had no double point before. -/
theorem AddsTwoKinks.vertices {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i : Fin n} {a b s t s' t' : ℝ}
    (h : D.AddsTwoKinks D' e i a b s t s' t') :
    D' i s = D' i t ∧ D' i s' = D' i t' ∧ ¬ SameParam i i s t ∧ ¬ SameParam i i s' t' ∧
      D' i s ≠ D' i s' ∧ D' i s ∈ disc e ∧ D' i s' ∈ disc e ∧
      ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, u ≠ v → D i u ≠ D i v := by
  obtain ⟨-, -, -, hdisc, h0, h1, hst, hts', hs't', -⟩ := h
  have hmem : (s, t) ∈ D'.arcSelfMeet i a b := by
    rw [h1]
    exact Set.mem_insert _ _
  have hmem' : (s', t') ∈ D'.arcSelfMeet i a b := by
    rw [h1]
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  obtain ⟨hs, ht, -, heq⟩ := hmem
  obtain ⟨hs', ht', -, heq'⟩ := hmem'
  have hnone : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, u ≠ v → D i u ≠ D i v := by
    intro u hu v hv huv huv'
    have : (u, v) ∈ D.arcSelfMeet i a b := ⟨hu, hv, huv, huv'⟩
    rw [h0] at this
    exact this
  have hpi := Real.pi_pos
  have hab : b < a + 2 * Real.pi := by
    by_contra hcon
    push Not at hcon
    exact hnone a ⟨le_refl a, by linarith⟩ (a + 2 * Real.pi) ⟨by linarith, hcon⟩ (by linarith)
      (D.periodic i a).symm
  have hns : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, u ≠ v → ¬ SameParam i i u v := by
    rintro u hu v hv huv ⟨-, k, hk⟩
    have h1 : (-1 : ℝ) * (2 * Real.pi) < k * (2 * Real.pi) := by
      rw [← hk]
      linarith [hu.1, hu.2, hv.1, hv.2]
    have h2 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by
      rw [← hk]
      linarith [hu.1, hu.2, hv.1, hv.2]
    have h3 : (-1 : ℝ) < k := lt_of_mul_lt_mul_right h1 (by positivity)
    have h4 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right h2 (by positivity)
    have h5 : -1 < k := by exact_mod_cast h3
    have h6 : k < 1 := by exact_mod_cast h4
    have h7 : k = 0 := by omega
    rw [h7] at hk
    exact huv (by simpa [sub_eq_zero] using hk)
  refine ⟨heq, heq', hns s hs t ht hst.ne, hns s' hs' t' ht' hs't'.ne, fun hcon => ?_,
    (hdisc i s).2 ⟨rfl, 0, by simpa using hs⟩, (hdisc i s').2 ⟨rfl, 0, by simpa using hs'⟩,
    hnone⟩
  have h2 : (s, s') ∈ D'.arcSelfMeet i a b := ⟨hs, hs', (hst.trans hts').ne, hcon⟩
  rw [h1] at h2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h2
  rcases h2 with ⟨-, h3⟩ | ⟨h3, -⟩ | ⟨h3, -⟩ | ⟨h3, -⟩ <;> linarith

/-- The arc of the framed first move is a proper arc of the circle, shorter than a full turn,
and the four parameters of the two kinks lie on it in their order:
`a ≤ s < t < s' < t' ≤ b < a + 2π`. -/
theorem AddsTwoKinks.arc_lt {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i : Fin n} {a b s t s' t' : ℝ}
    (h : D.AddsTwoKinks D' e i a b s t s' t') :
    a ≤ s ∧ s < t ∧ t < s' ∧ s' < t' ∧ t' ≤ b ∧ b < a + 2 * Real.pi := by
  obtain ⟨-, -, -, -, h0, h1, hst, hts', hs't', -⟩ := h
  have hmem : (s, t) ∈ D'.arcSelfMeet i a b := by
    rw [h1]
    exact Set.mem_insert _ _
  have hmem' : (s', t') ∈ D'.arcSelfMeet i a b := by
    rw [h1]
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  refine ⟨hmem.1.1, hst, hts', hs't', hmem'.2.1.2, ?_⟩
  by_contra hcon
  push Not at hcon
  have hpi := Real.pi_pos
  have h2 : (a, a + 2 * Real.pi) ∈ D.arcSelfMeet i a b :=
    ⟨⟨le_refl a, by linarith⟩, ⟨by linarith, hcon⟩, by simp [hpi.ne'], (D.periodic i a).symm⟩
  rw [h0] at h2
  exact h2

open Classical in
/-- The framed first move does not change the signs of the points on the components other than
that of the two kinks. -/
theorem AddsTwoKinks.selfSign_eq_of_ne {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i : Fin n} {a b s t s' t' : ℝ}
    (h : D.AddsTwoKinks D' e i a b s t s' t') {j : Fin n} (hj : j ≠ i) (x : F) :
    D'.selfSign j x = D.selfSign j x := by
  have hc : ∀ u, D' j u = D j u := fun u => (h.2.1 j u fun hin => hj hin.1).1
  have hm : ∀ u, D'.IsAhead j u ↔ D.IsAhead j u := fun u => (h.2.1 j u fun hin => hj hin.1).2
  unfold selfSign
  refine if_congr ?_ rfl (if_congr ?_ rfl rfl)
  · simp only [hc, hm]
  · simp only [hc]

open Classical in
/-- On the component of the two kinks, the framed first move changes the signs of two points
only, the two new vertices, which had the sign `0` before. -/
theorem AddsTwoKinks.selfSign_eq {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i : Fin n} {a b s t s' t' : ℝ}
    (h : D.AddsTwoKinks D' e i a b s t s' t') :
    D.selfSign i (D' i s) = 0 ∧ D.selfSign i (D' i s') = 0 ∧
      ∀ x, x ≠ D' i s → x ≠ D' i s' → D'.selfSign i x = D.selfSign i x := by
  obtain ⟨hst, hst', -, -, -, hmem, hmem', hnone⟩ := h.vertices
  obtain ⟨-, hout, hdisc, hdisc', h0, h1, -⟩ := h
  have houtD : ∀ u, D i u ∉ disc e → D' i u = D i u ∧ (D'.IsAhead i u ↔ D.IsAhead i u) :=
    fun u hu => hout i u fun hin =>
      hu ((hdisc i u).2 ⟨rfl, hin.2.imp fun m hm => Set.Ioo_subset_Icc_self hm⟩)
  have houtD' : ∀ u, D' i u ∉ disc e → D' i u = D i u ∧ (D'.IsAhead i u ↔ D.IsAhead i u) :=
    fun u hu => hout i u fun hin =>
      hu ((hdisc' i u).2 ⟨rfl, hin.2.imp fun m hm => Set.Ioo_subset_Icc_self hm⟩)
  have hD0 : ∀ x ∈ disc e, D.selfSign i x = 0 := by
    intro x hx
    refine selfSign_eq_zero D i x fun u v hu hv => ?_
    by_contra hcon
    obtain ⟨-, m, hm⟩ := (hdisc i u).1 (by rw [hu]; exact hx)
    obtain ⟨-, m', hm'⟩ := (hdisc i v).1 (by rw [hv]; exact hx)
    refine hnone _ hm _ hm' (ne_of_not_sameParam hcon rfl m m') ?_
    rw [(D.periodic i).int_mul m u, (D.periodic i).int_mul m' v, hu, hv]
  have hD'0 : ∀ x ∈ disc e, x ≠ D' i s → x ≠ D' i s' → D'.selfSign i x = 0 := by
    intro x hx hxs hxs'
    refine selfSign_eq_zero D' i x fun u v hu hv => ?_
    by_contra hcon
    obtain ⟨-, m, hm⟩ := (hdisc' i u).1 (by rw [hu]; exact hx)
    obtain ⟨-, m', hm'⟩ := (hdisc' i v).1 (by rw [hv]; exact hx)
    have hu' : D' i (u + m * (2 * Real.pi)) = x := by rw [(D'.periodic i).int_mul m u, hu]
    have hmem'' : (u + m * (2 * Real.pi), v + m' * (2 * Real.pi)) ∈ D'.arcSelfMeet i a b :=
      ⟨hm, hm', ne_of_not_sameParam hcon rfl m m', by
        rw [(D'.periodic i).int_mul m u, (D'.periodic i).int_mul m' v, hu, hv]⟩
    rw [h1] at hmem''
    rcases hmem'' with h2 | h2 | h2 | h2
    · have h3 : u + m * (2 * Real.pi) = s := congrArg Prod.fst h2
      exact hxs (by rw [← hu', h3])
    · have h3 : u + m * (2 * Real.pi) = t := congrArg Prod.fst h2
      exact hxs (by rw [← hu', h3, hst])
    · have h3 : u + m * (2 * Real.pi) = s' := congrArg Prod.fst h2
      exact hxs' (by rw [← hu', h3])
    · have h3 : u + m * (2 * Real.pi) = t' := congrArg Prod.fst h2
      exact hxs' (by rw [← hu', h3, hst'])
  have hfar : ∀ x, x ∉ disc e → D'.selfSign i x = D.selfSign i x := by
    intro x hx
    unfold selfSign
    refine if_congr ⟨?_, ?_⟩ rfl (if_congr ⟨?_, ?_⟩ rfl rfl)
    · rintro ⟨u, v, hu, hv, huv, hiff⟩
      have eu := houtD' u (by rw [hu]; exact hx)
      have ev := houtD' v (by rw [hv]; exact hx)
      exact ⟨u, v, eu.1.symm.trans hu, ev.1.symm.trans hv, huv, by
        rw [← eu.2, ← ev.2]
        exact hiff⟩
    · rintro ⟨u, v, hu, hv, huv, hiff⟩
      have eu := houtD u (by rw [hu]; exact hx)
      have ev := houtD v (by rw [hv]; exact hx)
      exact ⟨u, v, eu.1.trans hu, ev.1.trans hv, huv, by
        rw [eu.2, ev.2]
        exact hiff⟩
    · rintro ⟨u, v, hu, hv, huv⟩
      have eu := houtD' u (by rw [hu]; exact hx)
      have ev := houtD' v (by rw [hv]; exact hx)
      exact ⟨u, v, eu.1.symm.trans hu, ev.1.symm.trans hv, huv⟩
    · rintro ⟨u, v, hu, hv, huv⟩
      have eu := houtD u (by rw [hu]; exact hx)
      have ev := houtD v (by rw [hv]; exact hx)
      exact ⟨u, v, eu.1.trans hu, ev.1.trans hv, huv⟩
  refine ⟨hD0 _ hmem, hD0 _ hmem', fun x hxs hxs' => ?_⟩
  by_cases hx : x ∈ disc e
  · rw [hD'0 x hx hxs hxs', hD0 x hx]
  · exact hfar x hx

/-- On a Hausdorff surface the framed first move keeps the Tait number of every component: the
signs of the two new vertices cancel.  The Tait numbers record the blackboard framing. -/
theorem AddsTwoKinks.tait_eq [T2Space F] {D D' : MarkedDiagram J F n}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {i : Fin n} {a b s t s' t' : ℝ}
    (h : D.AddsTwoKinks D' e i a b s t s' t') (j : Fin n) : D'.tait j = D.tait j := by
  classical
  by_cases hj : j = i
  · subst hj
    obtain ⟨-, -, -, -, hPQ, -, -, -⟩ := h.vertices
    obtain ⟨hP, hQ, hx⟩ := h.selfSign_eq
    have hsum : ∀ x, D'.selfSign j x = D.selfSign j x +
        ((if x = D' j s then D'.selfSign j (D' j s) else 0) +
          if x = D' j s' then D'.selfSign j (D' j s') else 0) := by
      intro x
      by_cases h1 : x = D' j s
      · rw [if_pos h1, if_neg (h1 ▸ hPQ), h1, hP]
        ring
      · by_cases h2 : x = D' j s'
        · rw [if_neg h1, if_pos h2, h2, hQ]
          ring
        · rw [if_neg h1, if_neg h2, hx x h1 h2]
          ring
    have hfin : ∀ (P : F) (c : ℤ), (Function.support fun x => if x = P then c else 0).Finite := by
      intro P c
      refine (Set.finite_singleton P).subset fun x hx => ?_
      by_contra hne
      exact hx (if_neg hne)
    have hval : ∀ (P : F) (c : ℤ), ∑ᶠ x, (if x = P then c else 0) = c := by
      intro P c
      rw [finsum_eq_single (fun x => if x = P then c else 0) P fun x hx => if_neg hx, if_pos rfl]
    have hzero : D'.selfSign j (D' j s) + D'.selfSign j (D' j s') = 0 := by
      rcases h.2.2.2.2.2.2.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> norm_num
    unfold MarkedDiagram.tait
    rw [finsum_congr hsum, finsum_add_distrib (finite_support_selfSign D j)
      (((hfin _ _).union (hfin _ _)).subset (Function.support_add _ _)),
      finsum_add_distrib (hfin _ _) (hfin _ _), hval, hval, hzero, add_zero]
  · unfold MarkedDiagram.tait
    exact finsum_congr fun x => h.selfSign_eq_of_ne hj x

/-- **The framed first move leaves the blackboard framing unchanged**: on a Hausdorff surface
two diagrams which differ by the framed first move have the same Tait numbers. -/
theorem IsFramedMove1.tait_eq [T2Space F] {D D' : MarkedDiagram J F n} (h : D.IsFramedMove1 D')
    (j : Fin n) : D'.tait j = D.tait j := by
  rcases h with ⟨e, i, a, b, s, t, s', t', h⟩ | ⟨e, i, a, b, s, t, s', t', h⟩
  · exact h.tait_eq j
  · exact (h.tait_eq j).symm

/-- The framed first move is a symmetric relation: the two kinks may be added or removed. -/
theorem IsFramedMove1.symm {D D' : MarkedDiagram J F n} (h : D.IsFramedMove1 D') :
    D'.IsFramedMove1 D := Or.symm h

/-- No marked diagram is related to itself by the framed first move: the move creates double
points. -/
theorem not_isFramedMove1_self (D : MarkedDiagram J F n) : ¬ D.IsFramedMove1 D := by
  have key : ∀ e i a b s t s' t', ¬ D.AddsTwoKinks D e i a b s t s' t' := by
    rintro e i a b s t s' t' ⟨-, -, -, -, h0, h1, -⟩
    rw [h0] at h1
    exact ((Set.insert_nonempty _ _).ne_empty h1.symm).elim
  rintro (⟨e, i, a, b, s, t, s', t', h⟩ | ⟨e, i, a, b, s, t, s', t', h⟩) <;>
    exact key _ _ _ _ _ _ _ _ h

/-- On a Hausdorff surface the framed first move is never a first move: a first move changes a
Tait number, and the framed first move keeps them all. -/
theorem IsFramedMove1.not_isMove1 [T2Space F] {D D' : MarkedDiagram J F n}
    (h : D.IsFramedMove1 D') : ¬ D.IsMove1 D' := by
  intro h1
  obtain ⟨i, -, hi⟩ := h1.tait
  rw [h.tait_eq i] at hi
  omega

/-- The framed first move keeps every point of the diagram in its connected component of the
surface. -/
theorem IsFramedMove1.connectedComponent_apply_eq {D D' : MarkedDiagram J F n}
    (h : D.IsFramedMove1 D') (j : Fin n) (u : ℝ) :
    connectedComponent (D' j u) = connectedComponent (D j u) := by
  have key : ∀ {X Y : MarkedDiagram J F n} {e i a b s t s' t'},
      X.AddsTwoKinks Y e i a b s t s' t' →
        connectedComponent (Y j u) = connectedComponent (X j u) := by
    rintro X Y e i a b s t s' t' ⟨he, hoff, hX, hY, -⟩
    by_cases hin : PlaneDiagram.InArc i a b j u
    · exact he.connectedComponent_eq ((hY j u).2 hin.onArc) ((hX j u).2 hin.onArc)
    · rw [(hoff j u hin).1]
  rcases h with ⟨e, i, a, b, s, t, s', t', h⟩ | ⟨e, i, a, b, s, t, s', t', h⟩
  · exact key h
  · exact (key h).symm

/-! ### The framed first move in the plane -/

/-- Two curls added to a plane diagram inside a round disc, the framed first move of plane
diagrams, are two kinks of opposite signs added to its marked diagram inside the disc of the
chart of the round disc, at the same parameters. -/
theorem addsTwoKinks_ofPlane {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {i : Fin n} {a b : ℝ} {p q : ℝ × ℝ} (h : PlaneDiagram.AddsTwoCurls D D' c r i a b p q)
    (hr : 0 < r) :
    AddsTwoKinks (ofPlane D) (ofPlane D') (discChart c r hr.ne') i a b p.1 p.2 q.1 q.2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := twoCurls_ofPlane h.1 hr h.2.1 h.2.2.1
  obtain ⟨-, hp, hpq, hq, -⟩ := h.parameters
  have hnp : ¬ SameParam i i p.1 p.2 := fun hs =>
    hp.ne (PlaneDiagram.eq_of_sameParam_of_mem_Icc h.lt_add_two_pi h.fst_mem_arcSelfMeet.1
      h.fst_mem_arcSelfMeet.2.1 hs)
  have hnq : ¬ SameParam i i q.1 q.2 := fun hs =>
    hq.ne (PlaneDiagram.eq_of_sameParam_of_mem_Icc h.lt_add_two_pi h.snd_mem_arcSelfMeet.1
      h.snd_mem_arcSelfMeet.2.1 hs)
  have sp : (ofPlane D').selfSign i (ofPlane D' i p.1) = D'.localWrithe (D' i p.1) :=
    selfSign_ofPlane h.fst_mem_arcSelfMeet.2.2.2 hnp
  have sq : (ofPlane D').selfSign i (ofPlane D' i q.1) = D'.localWrithe (D' i q.1) :=
    selfSign_ofPlane h.snd_mem_arcSelfMeet.2.2.2 hnq
  have hsum := h.2.2.2.2.2
  refine ⟨h1, h2, h3, h4, h5, h6, hp, hpq, hq, ?_⟩
  rw [sp, sq]
  rcases D'.localWrithe_eq_one_or_neg_one h.apply_mem_crossings.1 with e1 | e1 <;>
    rcases D'.localWrithe_eq_one_or_neg_one h.apply_mem_crossings.2 with e2 | e2 <;>
    rw [e1, e2] at hsum ⊢ <;> simp at hsum ⊢

/-- Plane diagrams which differ by the framed first move `FΩ₁` of plane diagrams give marked
diagrams which differ by the framed first move. -/
theorem isFramedMove1_ofPlane {D D' : PlaneDiagram n} (h : D.IsFOmega1 D') :
    (ofPlane D).IsFramedMove1 (ofPlane D') := by
  rcases h with ⟨c, r, i, a, b, p, q, h⟩ | ⟨c, r, i, a, b, p, q, h⟩
  · exact Or.inl ⟨_, i, a, b, _, _, _, _,
      addsTwoKinks_ofPlane h (Metric.pos_of_mem_ball h.apply_mem_ball.1)⟩
  · exact Or.inr ⟨_, i, a, b, _, _, _, _,
      addsTwoKinks_ofPlane h (Metric.pos_of_mem_ball h.apply_mem_ball.1)⟩

/-- For the marked diagrams of plane diagrams the signs of the two kinks are the writhes of the
two new crossings, measured with the orientation of the plane: one is `1` and the other
`-1`. -/
theorem AddsTwoKinks.localWrithe_ofPlane {P P' : PlaneDiagram n}
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))}
    {i : Fin n} {a b s t s' t' : ℝ} (h : (ofPlane P).AddsTwoKinks (ofPlane P') e i a b s t s' t') :
    P'.localWrithe (P' i s) = 1 ∧ P'.localWrithe (P' i s') = -1 ∨
      P'.localWrithe (P' i s) = -1 ∧ P'.localWrithe (P' i s') = 1 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := h.vertices
  have e1 : (ofPlane P').selfSign i (ofPlane P' i s) = P'.localWrithe (P' i s) :=
    selfSign_ofPlane h1 h3
  have e2 : (ofPlane P').selfSign i (ofPlane P' i s') = P'.localWrithe (P' i s') :=
    selfSign_ofPlane h2 h4
  rw [← e1, ← e2]
  exact h.2.2.2.2.2.2.2.2.2

/-- Non-example of the framed first move: two kinks of the same sign.  Let `P` be the round
circle and `P'` the circle with two kinks, at the points `(0, 1 / 2)` and `(0, -1 / 2)`, whose
crossings have the writhes `1` and `1`, or `-1` and `-1` (`r₁ ≠ r₂`).  Their marked diagrams
do not differ by the framed first move: the Tait numbers are `0` and `2` or `-2`. -/
theorem not_isFramedMove1_kinks_of_ne {r₁ r₂ : Bool} (h : r₁ ≠ r₂) :
    (Witness.kinkDiagram true true r₁ r₂).localWrithe !₂[0, 1 / 2] =
        (Witness.kinkDiagram true true r₁ r₂).localWrithe !₂[0, -1 / 2] ∧
      ¬ (ofPlane (Witness.kinkDiagram false false r₁ r₂)).IsFramedMove1
        (ofPlane (Witness.kinkDiagram true true r₁ r₂)) := by
  refine ⟨?_, fun hf => ?_⟩
  · rw [Witness.localWrithe_kinkDiagram_top, Witness.localWrithe_kinkDiagram_bottom]
    cases r₁ <;> cases r₂ <;> simp at h ⊢
  · have e := hf.tait_eq 0
    rw [tait_ofPlane_knot, tait_ofPlane_knot, Witness.writhe_kinkDiagram_true_true,
      Witness.writhe_kinkDiagram_false_false] at e
    cases r₁ <;> cases r₂ <;> simp at h e

/-- Non-example of the framed first move: one kink.  The round circle and the round circle
with a kink at the top, with any corner of its vertex marked, differ by a first move and not by
the framed first move. -/
theorem not_isFramedMove1_circle_kink (m₁ m₂ : Bool) :
    markedRound.IsMove1 (markedKink m₁ m₂) ∧ ¬ markedRound.IsFramedMove1 (markedKink m₁ m₂) :=
  ⟨Or.inl ⟨_, _, _, _, _, _, addsKink_markedRound_markedKink m₁ m₂⟩, fun h =>
    h.not_isMove1 (Or.inl ⟨_, _, _, _, _, _, addsKink_markedRound_markedKink m₁ m₂⟩)⟩

/-! ### One move: the moves of the two lists -/

/-- On a Hausdorff smooth surface, a first move gives the plain relation, every component staying
in its place. -/
theorem IsReidemeisterRelatedVia.of_isMove1 [IsManifold J ∞ F] [T2Space F]
    {D D' : MarkedDiagram J F n} (h : D.IsMove1 D') :
    D.IsReidemeisterRelatedVia false (Equiv.refl (Fin n)) D' :=
  ⟨D, D', Equiv.refl _, Equiv.refl _, LinkIsotopicVia.refl D, LinkIsotopicVia.refl D', rfl,
    Or.inl h⟩

/-- On a Hausdorff smooth surface, the framed first move gives the framed relation, every
component staying in its place. -/
theorem IsReidemeisterRelatedVia.of_isFramedMove1 [IsManifold J ∞ F] [T2Space F]
    {D D' : MarkedDiagram J F n}
    (h : D.IsFramedMove1 D') : D.IsReidemeisterRelatedVia true (Equiv.refl (Fin n)) D' :=
  ⟨D, D', Equiv.refl _, Equiv.refl _, LinkIsotopicVia.refl D, LinkIsotopicVia.refl D', rfl,
    Or.inl h⟩

/-- On a Hausdorff smooth surface, a second move gives the plain and the framed relation, every
component staying in its place. -/
theorem IsReidemeisterRelatedVia.of_isMove2 [IsManifold J ∞ F] [T2Space F] (framed : Bool)
    {D D' : MarkedDiagram J F n}
    (h : D.IsMove2 D') : D.IsReidemeisterRelatedVia framed (Equiv.refl (Fin n)) D' :=
  ⟨D, D', Equiv.refl _, Equiv.refl _, LinkIsotopicVia.refl D, LinkIsotopicVia.refl D', rfl,
    Or.inr (Or.inl h)⟩

/-- On a Hausdorff smooth surface, a third move gives the plain and the framed relation, every
component staying in its place. -/
theorem IsReidemeisterRelatedVia.of_isMove3 [IsManifold J ∞ F] [T2Space F] (framed : Bool)
    {D D' : MarkedDiagram J F n}
    (h : D.IsMove3 D') : D.IsReidemeisterRelatedVia framed (Equiv.refl (Fin n)) D' :=
  ⟨D, D', Equiv.refl _, Equiv.refl _, LinkIsotopicVia.refl D, LinkIsotopicVia.refl D', rfl,
    Or.inr (Or.inr h)⟩

/-! ### One move: symmetry, isotopies, components -/

/-- **`FΩ₁` keeps the blackboard framing and `Ω₁` changes it.**  On a Hausdorff smooth surface,
diagrams which differ by the framed first move are one framed Reidemeister move apart and have
the same Tait numbers; diagrams which differ by a first move are one Reidemeister move apart,
and the Tait number of exactly one component changes, by one. -/
theorem IsReidemeisterRelatedVia.tait_of_first_move [IsManifold J ∞ F] [T2Space F]
    {D D' : MarkedDiagram J F n} :
    (D.IsFramedMove1 D' →
      D.IsReidemeisterRelatedVia true (Equiv.refl (Fin n)) D' ∧ ∀ j, D'.tait j = D.tait j) ∧
    (D.IsMove1 D' →
      D.IsReidemeisterRelatedVia false (Equiv.refl (Fin n)) D' ∧
        ∃ i, (∀ j, j ≠ i → D'.tait j = D.tait j) ∧
          (D'.tait i = D.tait i + 1 ∨ D'.tait i = D.tait i - 1)) :=
  ⟨fun h => ⟨of_isFramedMove1 h, h.tait_eq⟩, fun h => ⟨of_isMove1 h, h.tait⟩⟩

/-- In the plane the relation contains the moves of plane diagrams.  Plane diagrams which
differ by one of the Reidemeister moves `Ω₁`, `Ω₂`, `Ω₃` of plane diagrams give marked diagrams
which are one Reidemeister move apart, and plane diagrams which differ by one of `FΩ₁`, `Ω₂`,
`Ω₃` give marked diagrams which are one framed Reidemeister move apart, every component staying
in its place. -/
theorem isReidemeisterRelatedVia_ofPlane {P P' : PlaneDiagram n} :
    (P.IsOmega1 P' ∨ P.IsOmega2 P' ∨ P.IsOmega3 P' →
      (ofPlane P).IsReidemeisterRelatedVia false (Equiv.refl (Fin n)) (ofPlane P')) ∧
    (P.IsFOmega1 P' ∨ P.IsOmega2 P' ∨ P.IsOmega3 P' →
      (ofPlane P).IsReidemeisterRelatedVia true (Equiv.refl (Fin n)) (ofPlane P')) := by
  constructor
  · rintro (h | h | h)
    · exact IsReidemeisterRelatedVia.of_isMove1 (isMove1_of_isOmega1 h)
    · exact IsReidemeisterRelatedVia.of_isMove2 false (isMove2_of_isOmega2 h)
    · exact IsReidemeisterRelatedVia.of_isMove3 false (isMove3_of_isOmega3 h)
  · rintro (h | h | h)
    · exact IsReidemeisterRelatedVia.of_isFramedMove1 (isFramedMove1_ofPlane h)
    · exact IsReidemeisterRelatedVia.of_isMove2 true (isMove2_of_isOmega2 h)
    · exact IsReidemeisterRelatedVia.of_isMove3 true (isMove3_of_isOmega3 h)

/-- In the plane one framed move of knot diagrams keeps the blackboard framing: if the plane
knot diagrams `P` and `P'` differ by `FΩ₁`, `Ω₂` or `Ω₃`, then their marked diagrams are one
framed Reidemeister move apart and have the same Tait number, and the Tait number of the marked
diagram of a plane knot diagram is its writhe. -/
theorem isReidemeisterRelatedVia_ofPlane_knot {P P' : PlaneDiagram 1}
    (h : P.IsFOmega1 P' ∨ P.IsOmega2 P' ∨ P.IsOmega3 P') :
    (ofPlane P).IsReidemeisterRelatedVia true (Equiv.refl (Fin 1)) (ofPlane P') ∧
      (ofPlane P').tait 0 = (ofPlane P).tait 0 ∧ (ofPlane P).tait 0 = P.writhe := by
  refine ⟨isReidemeisterRelatedVia_ofPlane.2 h, ?_, tait_ofPlane_knot P⟩
  rw [tait_ofPlane_knot, tait_ofPlane_knot]
  rcases h with (⟨c, r, i, a, b, p, q, h⟩ | ⟨c, r, i, a, b, p, q, h⟩) | h | h
  · exact h.writhe_eq
  · exact h.writhe_eq.symm
  · exact h.writhe_eq
  · exact h.writhe_eq

/-- The relation is symmetric, with the inverse correspondence of components: each move of
the two lists may be made in either direction. -/
theorem IsReidemeisterRelatedVia.symm {framed : Bool} {D : MarkedDiagram J F n}
    {e : Fin n ≃ Fin n'} {D' : MarkedDiagram J F n'}
    (h : D.IsReidemeisterRelatedVia framed e D') :
    D'.IsReidemeisterRelatedVia framed e.symm D := by
  obtain rfl : n = n' := Fin.equiv_iff_eq.1 ⟨e⟩
  obtain ⟨X, Y, e₁, e₂, h₁, h₂, rfl, hm⟩ := h
  refine ⟨Y, X, e₂.symm, e₁.symm, h₂.symm, h₁.symm, rfl, ?_⟩
  rcases hm with hm | hm | hm
  · cases framed
    · exact Or.inl (IsMove1.symm hm)
    · exact Or.inl (IsFramedMove1.symm hm)
  · exact Or.inr (Or.inl hm.symm)
  · exact Or.inr (Or.inr hm.symm)

/-- Diagrams count up to isotopy: an isotopy of link diagrams before the move does not affect the
relation, and the correspondences of components are composed. -/
theorem IsReidemeisterRelatedVia.of_linkIsotopicVia_left {framed : Bool}
    {D₀ : MarkedDiagram J F n''} {e₀ : Fin n'' ≃ Fin n} {D : MarkedDiagram J F n}
    {e : Fin n ≃ Fin n'} {D' : MarkedDiagram J F n'} (h₀ : LinkIsotopicVia D₀ e₀ D)
    (h : D.IsReidemeisterRelatedVia framed e D') :
    D₀.IsReidemeisterRelatedVia framed (e₀.trans e) D' := by
  obtain rfl : n'' = n := Fin.equiv_iff_eq.1 ⟨e₀⟩
  obtain ⟨X, Y, e₁, e₂, h₁, h₂, rfl, hm⟩ := h
  exact ⟨X, Y, e₀.trans e₁, e₂, h₀.trans h₁, h₂, Equiv.trans_assoc _ _ _, hm⟩

/-- Diagrams count up to isotopy: an isotopy of link diagrams after the move does not affect the
relation, and the correspondences of components are composed. -/
theorem IsReidemeisterRelatedVia.of_linkIsotopicVia_right {framed : Bool} {D : MarkedDiagram J F n}
    {e : Fin n ≃ Fin n'} {D' : MarkedDiagram J F n'} {e' : Fin n' ≃ Fin n''}
    {D'' : MarkedDiagram J F n''} (h : D.IsReidemeisterRelatedVia framed e D')
    (h' : LinkIsotopicVia D' e' D'') : D.IsReidemeisterRelatedVia framed (e.trans e') D'' := by
  obtain ⟨X, Y, e₁, e₂, h₁, h₂, rfl, hm⟩ := h
  exact ⟨X, Y, e₁, e₂.trans e', h₁, h₂.trans h', (Equiv.trans_assoc _ _ _).symm, hm⟩

/-- The relation is one between link diagrams.  If `X` and `X'` have the same curves and at every
vertex the same marked corner or opposite marked corners, so that the same branch is the upper one,
and likewise `Y` and `Y'`, then `X` and `Y` are one move apart exactly if `X'` and `Y'` are. -/
theorem isReidemeisterRelatedVia_congr {framed : Bool} {X X' : MarkedDiagram J F n}
    {e : Fin n ≃ Fin n'} {Y Y' : MarkedDiagram J F n'} (hX : X.FlipEquivalent X')
    (hY : Y.FlipEquivalent Y') :
    X.IsReidemeisterRelatedVia framed e Y ↔ X'.IsReidemeisterRelatedVia framed e Y' := by
  have hX' := LinkIsotopicVia.of_flipEquivalent hX
  have hY' := LinkIsotopicVia.of_flipEquivalent hY
  exact ⟨fun h => (h.of_linkIsotopicVia_left hX'.symm).of_linkIsotopicVia_right hY', fun h =>
    (h.of_linkIsotopicVia_left hX').of_linkIsotopicVia_right hY'.symm⟩

/-- The correspondence records a renumbering of the components: if `D` is one move apart from
`D'` with the correspondence `e`, then `D` with its components renumbered along `σ` is one move
apart from `D'` with the correspondence `σ` followed by `e`. -/
theorem IsReidemeisterRelatedVia.reindex_left {framed : Bool} {D : MarkedDiagram J F n}
    {e : Fin n ≃ Fin n'} {D' : MarkedDiagram J F n'}
    (h : D.IsReidemeisterRelatedVia framed e D') (σ : Fin n ≃ Fin n) :
    (D.reindex σ).IsReidemeisterRelatedVia framed (σ.trans e) D' := by
  have := D.isManifold
  have := D.t2Space
  exact .of_linkIsotopicVia_left (.of_isotopicVia (isotopicVia_reindex D σ)) h

/-- Diagrams which are one Reidemeister move apart are related by a sequence of isotopies and
moves `R̄₁`, `R̄₂`, `R̄₃`, with the same correspondence of components. -/
theorem IsReidemeisterRelatedVia.moveEquivalentVia {D : MarkedDiagram J F n}
    {e : Fin n ≃ Fin n'} {D' : MarkedDiagram J F n'}
    (h : D.IsReidemeisterRelatedVia false e D') : D.MoveEquivalentVia e D' := by
  obtain ⟨X, Y, e₁, e₂, h₁, h₂, rfl, hm⟩ := h
  have hX := h₁.moveEquivalentVia
  rcases hm with hm | hm | hm
  · exact (MoveEquivalentVia.move1 hX hm).trans h₂.moveEquivalentVia
  · exact (MoveEquivalentVia.move2 hX hm).trans h₂.moveEquivalentVia
  · exact (MoveEquivalentVia.move3 hX hm).trans h₂.moveEquivalentVia

/-- The correspondence of components keeps every component in its connected component of the
surface: if `D` and `D'` are one move apart, plain or framed, with the correspondence `e`, then
the points of the `e i`-th component of `D'` lie in the connected component of the surface
which contains the `i`-th component of `D`.  So `e` cannot be any bijection. -/
theorem IsReidemeisterRelatedVia.connectedComponent_apply_eq {framed : Bool}
    {D : MarkedDiagram J F n} {e : Fin n ≃ Fin n'} {D' : MarkedDiagram J F n'}
    (h : D.IsReidemeisterRelatedVia framed e D') (i : Fin n) (s t : ℝ) :
    connectedComponent (D' (e i) t) = connectedComponent (D i s) := by
  obtain ⟨X, Y, e₁, e₂, h₁, h₂, rfl, hm⟩ := h
  have hXY : connectedComponent (Y (e₁ i) t) = connectedComponent (X (e₁ i) t) := by
    rcases hm with hm | hm | hm
    · cases framed
      · exact IsMove1.connectedComponent_apply_eq hm _ _
      · exact IsFramedMove1.connectedComponent_apply_eq hm _ _
    · exact hm.connectedComponent_apply_eq _ _
    · exact hm.connectedComponent_apply_eq _ _
  calc connectedComponent (D' ((e₁.trans e₂) i) t)
      = connectedComponent (Y (e₁ i) t) := h₂.connectedComponent_apply_eq (e₁ i) t t
    _ = connectedComponent (X (e₁ i) t) := hXY
    _ = connectedComponent (D i s) := h₁.connectedComponent_apply_eq i s t

/-! ### One move: vertices -/

/-- What the moves of the framed list do to vertices: if `X` and `Y` differ by `FΩ₁`, `Ω₂` or
`Ω₃`, then `X` has a vertex, or `Y` has two vertices at different points of the surface.  A
single kink does neither. -/
theorem exists_vertices_of_framed_move {X Y : MarkedDiagram J F n}
    (h : X.IsFramedMove1 Y ∨ X.IsMove2 Y ∨ X.IsMove3 Y) :
    (∃ i j s t, X i s = X j t ∧ ¬ SameParam i j s t) ∨
      ∃ i j s t k l u v, Y i s = Y j t ∧ ¬ SameParam i j s t ∧ Y k u = Y l v ∧
        ¬ SameParam k l u v ∧ Y i s ≠ Y k u := by
  rcases h with (⟨e, i, a, b, s, t, s', t', h⟩ | ⟨e, i, a, b, s, t, s', t', h⟩) |
    (⟨e, i, j, a, b, a', b', p, q, h⟩ | ⟨e, i, j, a, b, a', b', p, q, h⟩) | h
  · obtain ⟨h1, h2, h3, h4, h5, -⟩ := h.vertices
    exact Or.inr ⟨i, i, s, t, i, i, s', t', h1, h3, h2, h4, h5⟩
  · obtain ⟨h1, -, h3, -⟩ := h.vertices
    exact Or.inl ⟨i, i, s, t, h1, h3⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h.vertices
    exact Or.inr ⟨i, j, p.1, p.2, i, j, q.1, q.2, h1, h3, h2, h4, h5⟩
  · obtain ⟨h1, -, h3, -⟩ := h.vertices
    exact Or.inl ⟨i, j, p.1, p.2, h1, h3⟩
  · obtain ⟨e, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', -, -, hT, -⟩ := h
    exact Or.inl ⟨i, j, x.1, x.2, hT.vertex⟩

/-- **A framed move does not create a single vertex.**  If `D` and `D'` are one framed
Reidemeister move apart, then `D` has a vertex, or `D'` has two vertices at different points of
the surface.  The plain relation does not have this property: a kink added to the round circle
gives a diagram with one vertex (`exists_isReidemeisterRelatedVia_kink`). -/
theorem IsReidemeisterRelatedVia.exists_vertices_of_framed {D : MarkedDiagram J F n}
    {e : Fin n ≃ Fin n'} {D' : MarkedDiagram J F n'}
    (h : D.IsReidemeisterRelatedVia true e D') :
    (∃ i j s t, D i s = D j t ∧ ¬ SameParam i j s t) ∨
      ∃ i j s t k l u v, D' i s = D' j t ∧ ¬ SameParam i j s t ∧ D' k u = D' l v ∧
        ¬ SameParam k l u v ∧ D' i s ≠ D' k u := by
  obtain ⟨X, Y, e₁, e₂, h₁, h₂, -, hm⟩ := h
  rcases exists_vertices_of_framed_move hm with hX |
    ⟨i, j, s, t, k, l, u, v, h1, n1, h2, n2, hne⟩
  · exact Or.inl (h₁.vertex_iff.2 hX)
  · obtain ⟨θ, -, hθ, -⟩ := h₂.exists_param
    exact Or.inr ⟨e₂ i, e₂ j, θ i s, θ j t, e₂ k, e₂ l, θ k u, θ l v, (hθ i j s t).1.2 h1,
      fun hs => n1 ((hθ i j s t).2.1 hs), (hθ k l u v).1.2 h2,
      fun hs => n2 ((hθ k l u v).2.1 hs), fun hs => hne ((hθ i k s u).1.1 hs)⟩

/-- **One move is not no move.**  If two diagrams are one move apart, plain or framed, then
one of them has a vertex: a first, a second and the framed first move create vertices, and a
third move slides a strand across one.  In particular a diagram without vertices is not one
move apart from itself, although it is isotopic to itself. -/
theorem IsReidemeisterRelatedVia.exists_vertex {framed : Bool} {D : MarkedDiagram J F n}
    {e : Fin n ≃ Fin n'} {D' : MarkedDiagram J F n'}
    (h : D.IsReidemeisterRelatedVia framed e D') :
    (∃ i j s t, D i s = D j t ∧ ¬ SameParam i j s t) ∨
      ∃ i j s t, D' i s = D' j t ∧ ¬ SameParam i j s t := by
  obtain ⟨X, Y, e₁, e₂, h₁, h₂, -, hm⟩ := h
  have hXY : (∃ i j s t, X i s = X j t ∧ ¬ SameParam i j s t) ∨
      ∃ i j s t, Y i s = Y j t ∧ ¬ SameParam i j s t := by
    have key : X.IsFramedMove1 Y ∨ X.IsMove2 Y ∨ X.IsMove3 Y →
        (∃ i j s t, X i s = X j t ∧ ¬ SameParam i j s t) ∨
          ∃ i j s t, Y i s = Y j t ∧ ¬ SameParam i j s t := fun h' =>
      (exists_vertices_of_framed_move h').imp id
        fun ⟨i, j, s, t, _, _, _, _, h1, n1, _⟩ => ⟨i, j, s, t, h1, n1⟩
    rcases hm with hm | hm | hm
    · cases framed
      · rcases (hm : X.IsMove1 Y) with ⟨e, i, a, b, s, t, hk⟩ | ⟨e, i, a, b, s, t, hk⟩
        · exact Or.inr ⟨i, i, s, t, hk.vertex.1, hk.vertex.2.1⟩
        · exact Or.inl ⟨i, i, s, t, hk.vertex.1, hk.vertex.2.1⟩
      · exact key (Or.inl hm)
    · exact key (Or.inr (Or.inl hm))
    · exact key (Or.inr (Or.inr hm))
  rcases hXY with hX | hY
  · exact Or.inl (h₁.vertex_iff.2 hX)
  · exact Or.inr (h₂.vertex_iff.1 hY)

/-! ### One move: examples -/

/-- Example for `Ω₁`, which is a Reidemeister move and not a framed Reidemeister move.  There
are marked diagrams `D` and `D'` of knots in the plane such that: `D` is the round circle
`t ↦ (cos t, sin t)`; the curve of `D'` passes through the point `(0, 1 / 2)` at the parameters
`π / 6` and `5π / 6`, the marked corner there being bounded by the half-branch ahead of `π / 6`
exactly if `m₁` is true and by the half-branch ahead of `5π / 6` exactly if `m₂` is true, so
that kinks of both signs occur; `D` and `D'` are one Reidemeister move apart, in both
directions, every component staying in its place; and they are not one framed Reidemeister
move apart, in either direction, whatever the correspondence of components. -/
theorem exists_isReidemeisterRelatedVia_kink (m₁ m₂ : Bool) :
    ∃ D D' : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1,
      (∀ t, D 0 t = !₂[Real.cos t, Real.sin t]) ∧
      D' 0 (Real.pi / 6) = !₂[0, 1 / 2] ∧ D' 0 (5 * Real.pi / 6) = !₂[0, 1 / 2] ∧
      (D'.IsAhead 0 (Real.pi / 6) ↔ m₁ = true) ∧
      (D'.IsAhead 0 (5 * Real.pi / 6) ↔ m₂ = true) ∧
      D.IsReidemeisterRelatedVia false (Equiv.refl (Fin 1)) D' ∧
      D'.IsReidemeisterRelatedVia false (Equiv.refl (Fin 1)) D ∧
      ∀ e : Fin 1 ≃ Fin 1, ¬ D.IsReidemeisterRelatedVia true e D' ∧
        ¬ D'.IsReidemeisterRelatedVia true e D := by
  have hk : markedRound.IsMove1 (markedKink m₁ m₂) :=
    Or.inl ⟨_, _, _, _, _, _, addsKink_markedRound_markedKink m₁ m₂⟩
  have key : ∀ e : Fin 1 ≃ Fin 1,
      ¬ markedRound.IsReidemeisterRelatedVia true e (markedKink m₁ m₂) := by
    intro e h
    rcases h.exists_vertices_of_framed with ⟨i, j, s, t, hv, hne⟩ |
      ⟨i, j, s, t, k, l, u, v, h1, n1, h2, n2, hne⟩
    · exact hne (markedRound_sameParam hv)
    · exact hne ((markedKink_vertex m₁ m₂ h1 n1).trans (markedKink_vertex m₁ m₂ h2 n2).symm)
  exact ⟨markedRound, markedKink m₁ m₂, markedRound_apply,
    Witness.kinkDiagram_pi_div_six false false false 0,
    Witness.kinkDiagram_five_pi_div_six false false false 0, (markedKink_isAhead m₁ m₂).1,
    (markedKink_isAhead m₁ m₂).2, IsReidemeisterRelatedVia.of_isMove1 hk,
    IsReidemeisterRelatedVia.of_isMove1 hk.symm, fun e => ⟨key e, fun h => key _ h.symm⟩⟩

/-- Example for `FΩ₁`.  There are marked diagrams `D` and `D'` of knots in the plane and a chart
`e` such that: `D` and `D'` are one framed Reidemeister move apart, in both directions, every
component staying in its place; `D` is the round circle `t ↦ (cos t, sin t)`; `D'` is `D` with
two kinks added inside the disc of `e`, on the arc of the parameters between
`-arccos (-24 / 25)` and `arccos (-24 / 25)`, the first passed at `-5π / 6 < -π / 6` and the
second at `π / 6 < 5π / 6`; the signs of the two new vertices are `-1` and `1` if `r` is true
and `1` and `-1` otherwise; and the Tait number of `D'` is `0`, that of the round circle. -/
theorem exists_isReidemeisterRelatedVia_two_kinks (r : Bool) :
    ∃ (D D' : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1)
      (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))),
      D.IsReidemeisterRelatedVia true (Equiv.refl (Fin 1)) D' ∧
      D'.IsReidemeisterRelatedVia true (Equiv.refl (Fin 1)) D ∧
      (∀ t, D 0 t = !₂[Real.cos t, Real.sin t]) ∧
      D.AddsTwoKinks D' e 0 (-Real.arccos (-24 / 25)) (Real.arccos (-24 / 25))
        (-(5 * Real.pi / 6)) (-(Real.pi / 6)) (Real.pi / 6) (5 * Real.pi / 6) ∧
      D'.selfSign 0 (D' 0 (-(5 * Real.pi / 6))) = (if r = true then -1 else 1) ∧
      D'.selfSign 0 (D' 0 (Real.pi / 6)) = (if r = true then 1 else -1) ∧ D'.tait 0 = 0 := by
  have hk := addsTwoKinks_ofPlane (PlaneDiagram.addsTwoCurls_kinkDiagram r) (by norm_num)
  have hm : (ofPlane (Witness.kinkDiagram false false r r)).IsFramedMove1
      (ofPlane (Witness.kinkDiagram true true r r)) := Or.inl ⟨_, _, _, _, _, _, _, _, hk⟩
  have s1 := selfSign_ofPlane (P := Witness.kinkDiagram true true r r) hk.vertices.1
    hk.vertices.2.2.1
  have s2 := selfSign_ofPlane (P := Witness.kinkDiagram true true r r) hk.vertices.2.1
    hk.vertices.2.2.2.1
  have b1 := Witness.kinkDiagram_neg_five_pi_div_six true r r 0
  have t1 := Witness.kinkDiagram_pi_div_six true r r 0
  rw [b1, Witness.localWrithe_kinkDiagram_bottom, ← b1] at s1
  rw [t1, Witness.localWrithe_kinkDiagram_top, ← t1] at s2
  refine ⟨ofPlane (Witness.kinkDiagram false false r r),
    ofPlane (Witness.kinkDiagram true true r r), _,
    IsReidemeisterRelatedVia.of_isFramedMove1 hm,
    IsReidemeisterRelatedVia.of_isFramedMove1 hm.symm,
    Witness.kinkDiagram_false_false_apply r r 0, hk, s1.trans ?_, s2.trans ?_, ?_⟩
  · cases r <;> rfl
  · cases r <;> rfl
  · rw [tait_ofPlane_knot, Witness.writhe_kinkDiagram_true_true]
    cases r <;> rfl

/-- Example for `Ω₂`, which is in both lists.  There are marked diagrams `D` and `D'` with two
components in the plane such that: the components of `D` are the round circles
`t ↦ (cos t, sin t)` and `t ↦ (8 / 3 + cos t, sin t)`; the first component of `D'` is the same
round circle, and its second component passes through the points `(1 / 2, √3 / 2)` and
`(1 / 2, -√3 / 2)` of the first at the parameters `2π / 3` and `4π / 3`; and `D` and `D'` are
one Reidemeister move apart and one framed Reidemeister move apart, in both directions, every
component staying in its place. -/
theorem exists_isReidemeisterRelatedVia_finger (framed : Bool) :
    ∃ D D' : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 2,
      (∀ t, D 0 t = !₂[Real.cos t, Real.sin t]) ∧
      (∀ t, D 1 t = !₂[8 / 3 + Real.cos t, Real.sin t]) ∧
      (∀ t, D' 0 t = !₂[Real.cos t, Real.sin t]) ∧
      D' 1 (2 * Real.pi / 3) = !₂[1 / 2, Real.sqrt 3 / 2] ∧
      D' 1 (4 * Real.pi / 3) = !₂[1 / 2, -(Real.sqrt 3 / 2)] ∧
      D.IsReidemeisterRelatedVia framed (Equiv.refl (Fin 2)) D' ∧
      D'.IsReidemeisterRelatedVia framed (Equiv.refl (Fin 2)) D := by
  obtain ⟨D, D', -, h0, h1, h0', hm, hm', p1, p2, -⟩ := exists_isMove2_finger_over
  exact ⟨D, D', h0, h1, h0', p1, p2, IsReidemeisterRelatedVia.of_isMove2 framed hm,
    IsReidemeisterRelatedVia.of_isMove2 framed hm'⟩

/-- Example for `Ω₃`, which is in both lists.  There are marked diagrams `D` and `D'` with
three components in the plane such that: `D` and `D'` are one Reidemeister move apart and one
framed Reidemeister move apart, in both directions, every component staying in its place; the
first two components are the same in both and cross at the point `(3 / 5, 4 / 5)`, which both
pass at the parameter `0`; and the third component passes at the parameter `0` through the
point `(3 / 5, 3 / 5)` below this crossing in `D`, and through the point `(3 / 5, 24 / 25)`
above it in `D'`. -/
theorem exists_isReidemeisterRelatedVia_strand (framed : Bool) :
    ∃ D D' : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 3,
      D.IsReidemeisterRelatedVia framed (Equiv.refl (Fin 3)) D' ∧
      D'.IsReidemeisterRelatedVia framed (Equiv.refl (Fin 3)) D ∧
      (∀ t, D' 0 t = D 0 t ∧ D' 1 t = D 1 t) ∧
      D 0 0 = !₂[3 / 5, 4 / 5] ∧ D 1 0 = !₂[3 / 5, 4 / 5] ∧
      D 2 0 = !₂[3 / 5, 3 / 5] ∧ D' 2 0 = !₂[3 / 5, 24 / 25] := by
  obtain ⟨D, D', h0, h1, h0', h1', c, c', hm, hm'⟩ := exists_isMove3_strand
  refine ⟨D, D', IsReidemeisterRelatedVia.of_isMove3 framed hm,
    IsReidemeisterRelatedVia.of_isMove3 framed hm', fun t => ⟨h0' t, h1' t⟩, ?_, ?_, c, c'⟩
  · rw [h0, Real.cos_zero, Real.sin_zero]
    norm_num
  · rw [h1, Real.cos_zero, Real.sin_zero]
    norm_num

/-- Non-example: no move.  The round circle `t ↦ (cos t, sin t)` is isotopic to itself, and it
is not one move apart from itself, plain or framed, whatever the correspondence of components:
it has no vertex. -/
theorem exists_not_isReidemeisterRelatedVia_circle :
    ∃ D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1,
      (∀ t, D 0 t = !₂[Real.cos t, Real.sin t]) ∧ D.IsotopicVia (Equiv.refl (Fin 1)) D ∧
      ∀ (framed : Bool) (e : Fin 1 ≃ Fin 1), ¬ D.IsReidemeisterRelatedVia framed e D := by
  refine ⟨markedRound, markedRound_apply, IsotopicVia.refl _, fun framed e h => ?_⟩
  rcases h.exists_vertex with ⟨i, j, s, t, hv, hne⟩ | ⟨i, j, s, t, hv, hne⟩ <;>
    exact hne (markedRound_sameParam hv)

/-- The correspondence of components is part of the relation.  There are marked diagrams `D`
and `D'` with three components in the plane such that: `D'` arises from `D` by a first move,
so that they are one Reidemeister move apart, every component staying in its place; every
correspondence with which `D` and `D'` are one Reidemeister move apart keeps the third
component in its place; the first two components are the same in both; the third component of
`D` is the round circle `t ↦ (cos t, 10 + sin t)`, and that of `D'` has a double point, passed
at the parameters `π / 6` and `5π / 6`; and in both diagrams the third component meets no
other.  (The first two components form a clasp, and a sequence of isotopies and moves keeps
the parity of the number of vertices at which one component passes over another.) -/
theorem exists_isReidemeisterRelatedVia_clasp :
    ∃ D D' : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 3,
      D.IsMove1 D' ∧ D.IsReidemeisterRelatedVia false (Equiv.refl (Fin 3)) D' ∧
      (∀ e : Fin 3 ≃ Fin 3, D.IsReidemeisterRelatedVia false e D' → e 2 = 2) ∧
      (∀ t, D' 0 t = D 0 t ∧ D' 1 t = D 1 t) ∧
      (∀ t, D 2 t = !₂[Real.cos t, 10 + Real.sin t]) ∧
      D' 2 (Real.pi / 6) = D' 2 (5 * Real.pi / 6) ∧
      ∀ i s t, i ≠ 2 → D 2 s ≠ D i t ∧ D' 2 s ≠ D' i t := by
  have hk : (claspKink false).IsMove1 (claspKink true) :=
    Or.inl ⟨_, _, _, _, _, _, addsKink_claspKink⟩
  have hshift : ∀ x y : ℝ, (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) + Witness.claspShift =
      !₂[x, 10 + y] := by
    intro x y
    ext i
    fin_cases i
    · simp [Witness.claspShift]
    · simp [Witness.claspShift, add_comm]
  refine ⟨claspKink false, claspKink true, hk, IsReidemeisterRelatedVia.of_isMove1 hk,
    fun e he => ?_, fun t => ⟨?_, ?_⟩, fun t => ?_, ?_, fun i s t hi =>
      ⟨claspKink_two_ne false hi s t, claspKink_two_ne true hi s t⟩⟩
  · have h01 : e 0 ≠ e 1 := fun h => absurd (e.injective h) (by decide)
    have h02 : e 0 ≠ e 2 := fun h => absurd (e.injective h) (by decide)
    have h12 : e 1 ≠ e 2 := fun h => absurd (e.injective h) (by decide)
    have hor : e 2 ≠ 2 → e 0 = 2 ∨ e 1 = 2 := by
      generalize e 0 = x at h01 h02 ⊢
      generalize e 1 = y at h01 h12 ⊢
      generalize e 2 = z at h02 h12 ⊢
      revert x y z
      decide
    by_contra h2
    have hpar := he.moveEquivalentVia.ncard_overPoints_mod_two (i := 0) (j := 1) (by decide)
    rw [overPoints_claspKink_eq_empty true h01 (hor h2), overPoints_claspKink_zero_one,
      Set.ncard_empty, Set.ncard_singleton] at hpar
    exact absurd hpar (by decide)
  · rw [claspKink_zero_apply, claspKink_zero_apply]
  · rw [claspKink_one_apply, claspKink_one_apply]
  · rw [claspKink_two_apply, Witness.kinkDiagram_false_false_apply, hshift]
  · rw [claspKink_two_apply, claspKink_two_apply, Witness.kinkDiagram_pi_div_six,
      Witness.kinkDiagram_five_pi_div_six]

/-- Opposite corners give the same crossing.  The diagram `claspKink false` in the plane consists of
a clasp and a separate round circle, and `claspKink true` of the same clasp and the circle with a
kink.  The diagram `flippedClasp` arises from `claspKink true` by marking the opposite corner at one
vertex of the clasp, so that it has the same curves and the same upper branches.  It is one
Reidemeister move apart from `claspKink false`, in both directions, as `claspKink true` is. -/
theorem isReidemeisterRelatedVia_flippedClasp :
    (claspKink true).FlipEquivalent ComplementaryLemmas.flippedClasp ∧
      (claspKink false).IsReidemeisterRelatedVia false (Equiv.refl (Fin 3))
        ComplementaryLemmas.flippedClasp ∧
      ComplementaryLemmas.flippedClasp.IsReidemeisterRelatedVia false (Equiv.refl (Fin 3))
        (claspKink false) := by
  have hf := ComplementaryLemmas.flipEquivalent_flippedClasp
  have h : (claspKink false).IsReidemeisterRelatedVia false (Equiv.refl (Fin 3))
      ComplementaryLemmas.flippedClasp :=
    (isReidemeisterRelatedVia_congr (ComplementaryLemmas.FlipEquivalent.refl _) hf).1
      (IsReidemeisterRelatedVia.of_isMove1 (Or.inl ⟨_, _, _, _, _, _, addsKink_claspKink⟩))
  exact ⟨hf, h, h.symm⟩

end MarkedDiagram

end Diagram
