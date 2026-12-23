/-
Plane diagrams as marked diagrams in the plane; the Reidemeister moves of plane diagrams as moves
of marked diagrams.
-/
import Canon.Diagram.MarkedMoves
import Canon.Lemmas.Diagram.MarkedChart

/-!
# Plane diagrams as marked diagrams

A plane diagram becomes a marked diagram in the plane when at every crossing one of the two
corners is marked that are swept when turning counterclockwise from the upper branch to the lower
one.  Read in a round disc of the plane, through the affine chart which maps the disc onto the
unit disc, the marked corners give back the overcrossings, and the three Reidemeister moves of
plane diagrams become the three moves of marked diagrams.  A disc chart of the plane of the
other handedness exchanges upper and lower at all the crossings of its disc at once.

* `Diagram.MarkedDiagram.isDiscChart_discChart`, `disc_discChart`: the affine chart of a round
  disc is a disc chart, and its closed disc is the round disc.
* `Diagram.MarkedDiagram.overIn_ofPlane_iff`: in a round disc, the marked corners of the marked
  diagram of a plane diagram make a branch pass over exactly if it is the overcrossing.
* `Diagram.MarkedDiagram.isMove1_ofPlane`, `isMove2_ofPlane`, `isMove3_ofPlane`: plane diagrams
  that differ by a Reidemeister move give marked diagrams that differ by the move of the same
  kind.
* `Diagram.MarkedDiagram.IsDiscChart.overIn_ofPlane_iff_isOver`: a disc chart of the plane keeps
  the sense of rotation on its whole disc or reverses it on its whole disc, and reads all the
  crossings in its disc accordingly.
* `Diagram.MarkedDiagram.AddsBigon.isOver_of_ofPlane`, `not_isMove2_clasp`: a move `R̄₂` between
  marked diagrams of plane diagrams makes one arc the overcrossing at both new crossings; the
  clasp does not arise from two disjoint circles by a move `R̄₂`.
* `Diagram.MarkedDiagram.tait_ofPlane_knot`: the Tait number of the marked diagram of a plane
  knot diagram is its writhe.
* `Diagram.MarkedDiagram.exists_isotopicVia_ofPlane`, `exists_moveEquivalentVia_ofPlane`: plane
  diagrams which are plane isotopic give isotopic marked diagrams, and plane diagrams related by
  isotopies of the plane and Reidemeister moves give marked diagrams related by isotopies and
  moves, with the correspondence of the components given by the isotopies of the plane.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Diagram

namespace MarkedDiagram

variable {n : ℕ}

/-! ### Round discs of the plane -/

/-- The affine chart `discChart c r` of a round disc is a smooth chart of the plane which
contains the closed unit disc. -/
theorem isDiscChart_discChart (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (hr : r ≠ 0) :
    IsDiscChart 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (discChart c r hr) :=
  discChart_smooth c r hr

/-- The closed disc of the affine chart `discChart c r` is the closed disc with centre `c` and
radius `r`. -/
theorem disc_discChart (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    disc (discChart c r hr.ne') = Metric.closedBall c r :=
  discChart_symm_image c hr

/-- **Marked corners give back the overcrossings.**  At a crossing of a plane diagram, read in
the affine chart of a round disc, the marked corner of the marked diagram of the plane diagram
makes the branch `(i, s)` pass over the branch `(j, t)` exactly if `(i, s)` is the overcrossing
of the plane diagram. -/
theorem overIn_ofPlane_iff {P : PlaneDiagram n} (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : r ≠ 0) {i j : Fin n} {s t : ℝ} (h : P i s = P j t) (hne : ¬ SameParam i j s t) :
    (ofPlane P).OverIn (discChart c r hr) i s j t ↔ P.IsOver i s := by
  rw [← planeDet_aheadSign_ofPlane_pos_iff h hne]
  unfold OverIn markedDir
  rw [deriv_discChart_ofPlane, deriv_discChart_ofPlane, smul_smul, smul_smul,
    planeDet_smul_smul, planeDet_smul_smul]
  have hr' : 0 < r⁻¹ * r⁻¹ := mul_self_pos.2 (inv_ne_zero hr)
  have e : (ofPlane P).aheadSign i s * r⁻¹ * ((ofPlane P).aheadSign j t * r⁻¹) *
      planeDet (deriv (P i) s) (deriv (P j) t) = r⁻¹ * r⁻¹ * ((ofPlane P).aheadSign i s *
        (ofPlane P).aheadSign j t * planeDet (deriv (P i) s) (deriv (P j) t)) := by ring
  rw [e]
  exact mul_pos_iff_of_pos_left hr'

/-! ### Arcs -/

/-- The double points of an arc of the marked diagram of a plane diagram: the pairs of
parameters of the double points of the arc of the plane diagram, taken in both orders. -/
theorem arcSelfMeet_ofPlane (P : PlaneDiagram n) (i : Fin n) (a b : ℝ) :
    (ofPlane P).arcSelfMeet i a b = P.arcSelfMeet i a b ∪ Prod.swap '' P.arcSelfMeet i a b := by
  ext ⟨s, t⟩
  constructor
  · rintro ⟨hs, ht, hne, e⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Or.inl ⟨hs, ht, hlt, e⟩
    · exact Or.inr ⟨(t, s), ⟨ht, hs, hlt, e.symm⟩, rfl⟩
  · rintro (⟨hs, ht, hlt, e⟩ | ⟨⟨t', s'⟩, ⟨ht, hs, hlt, e⟩, heq⟩)
    · exact ⟨hs, ht, hlt.ne, e⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hs, ht, hlt.ne', e.symm⟩

/-- An arc of a plane diagram without double points has none in the marked diagram. -/
theorem arcSelfMeet_ofPlane_eq_empty {P : PlaneDiagram n} {i : Fin n} {a b : ℝ}
    (h : P.arcSelfMeet i a b = ∅) : (ofPlane P).arcSelfMeet i a b = ∅ := by
  rw [arcSelfMeet_ofPlane, h, image_empty, union_empty]

/-- An arc of a plane diagram with one double point, passed at the parameters `s < t`, has in
the marked diagram the two pairs `(s, t)` and `(t, s)`. -/
theorem arcSelfMeet_ofPlane_eq_pair {P : PlaneDiagram n} {i : Fin n} {a b s t : ℝ}
    (h : P.arcSelfMeet i a b = {(s, t)}) : (ofPlane P).arcSelfMeet i a b = {(s, t), (t, s)} := by
  rw [arcSelfMeet_ofPlane, h, image_singleton, singleton_union, Prod.swap_prod_mk]

/-- The meeting points of two arcs are the same in a plane diagram and in its marked diagram. -/
theorem arcMeet_ofPlane (P : PlaneDiagram n) (i : Fin n) (a b : ℝ) (j : Fin n) (a' b' : ℝ) :
    (ofPlane P).arcMeet i a b j a' b' = P.arcMeet i a b j a' b' := rfl

/-! ### The moves -/

section Moves

variable {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- A kink added to a plane diagram inside a round disc is a kink added to its marked diagram
inside the disc of the chart of the round disc. -/
theorem addsKink_ofPlane {i : Fin n} {a b s t : ℝ}
    (h : PlaneDiagram.AddsKink D D' c r i a b s t) :
    AddsKink (ofPlane D) (ofPlane D') (discChart c r h.radius_pos.ne') i a b s t := by
  refine ⟨isDiscChart_discChart c r _, fun j u hu => ⟨(h.1.1 j u hu).1, ?_⟩, fun j u => ?_,
    fun j u => ?_, arcSelfMeet_ofPlane_eq_empty h.2.1, arcSelfMeet_ofPlane_eq_pair h.2.2⟩
  · exact ofPlane_isAhead_iff_of_changedInDisc h.1
      (fun p hp hc => absurd hp (h.notMem_crossings_of_mem_closedBall hc)) hu
  · rw [disc_discChart c h.radius_pos]
    exact h.1.2.1.1 j u
  · rw [disc_discChart c h.radius_pos]
    exact h.1.2.2.1 j u

/-- **The first move.**  Plane diagrams which differ by a first Reidemeister move give marked
diagrams which differ by a move `R̄₁`. -/
theorem isMove1_ofPlane (h : D.IsOmega1 D') : (ofPlane D).IsMove1 (ofPlane D') := by
  rcases h with ⟨c, r, i, a, b, s, t, h⟩ | ⟨c, r, i, a, b, s, t, h⟩
  · exact Or.inl ⟨_, i, a, b, s, t, addsKink_ofPlane h⟩
  · exact Or.inr ⟨_, i, a, b, s, t, addsKink_ofPlane h⟩

/-- A strand of a plane diagram pushed over another inside a round disc is a strand of its
marked diagram pushed over another inside the disc of the chart of the round disc. -/
theorem addsBigon_ofPlane {i j : Fin n} {a b a' b' : ℝ} {p q : ℝ × ℝ}
    (h : PlaneDiagram.AddsBigon D D' c r i j a b a' b' p q) :
    AddsBigon (ofPlane D) (ofPlane D') (discChart c r h.radius_pos.ne') i j a b a' b' p q := by
  have hp := h.fst_mem_arcMeet
  have hq := h.snd_mem_arcMeet
  refine ⟨isDiscChart_discChart c r _,
    fun k u hu hu' => ⟨(h.1.1 k u (not_or.2 ⟨hu, hu'⟩)).1, ?_⟩, fun k u => ?_, fun k u => ?_,
    arcSelfMeet_ofPlane_eq_empty h.2.1, arcSelfMeet_ofPlane_eq_empty h.2.2.1, h.2.2.2.1,
    arcSelfMeet_ofPlane_eq_empty h.2.2.2.2.1, arcSelfMeet_ofPlane_eq_empty h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, fun e => h.fst_lt.ne (congrArg Prod.fst e), ?_, ?_⟩
  · exact ofPlane_isAhead_iff_of_changedInDisc h.1
      (fun x hx hc => absurd hx (h.notMem_crossings_of_mem_closedBall hc)) (not_or.2 ⟨hu, hu'⟩)
  · rw [disc_discChart c h.radius_pos]
    exact h.1.2.1.1 k u
  · rw [disc_discChart c h.radius_pos]
    exact h.1.2.2.1 k u
  · exact (overIn_ofPlane_iff c _ hp.2.2 (h.not_sameParam hp.1 hp.2.1)).2 h.2.2.2.2.2.2.2.2.1
  · exact (overIn_ofPlane_iff c _ hq.2.2 (h.not_sameParam hq.1 hq.2.1)).2 h.2.2.2.2.2.2.2.2.2

/-- **The second move.**  Plane diagrams which differ by a second Reidemeister move give marked
diagrams which differ by a move `R̄₂`. -/
theorem isMove2_ofPlane (h : D.IsOmega2 D') : (ofPlane D).IsMove2 (ofPlane D') := by
  rcases h with ⟨c, r, i, j, a, b, a', b', p, q, h⟩ | ⟨c, r, i, j, a, b, a', b', p, q, h⟩
  · exact Or.inl ⟨_, i, j, a, b, a', b', p, q, addsBigon_ofPlane h⟩
  · exact Or.inr ⟨_, i, j, a, b, a', b', p, q, addsBigon_ofPlane h⟩

/-- A triangle of three layered arcs of a plane diagram in a round disc, whose three crossings
are genuine double points, is a triangle of its marked diagram in the disc of the chart of the
round disc. -/
theorem isTriangle_ofPlane {P : PlaneDiagram n} (hr : 0 < r) {i j k : Fin n}
    {a b a' b' a'' b'' : ℝ} {x y z : ℝ × ℝ}
    (h : P.IsTriangle c r i j k a b a' b' a'' b'' x y z) (hx : ¬ SameParam i j x.1 x.2)
    (hy : ¬ SameParam i k y.1 y.2) (hz : ¬ SameParam j k z.1 z.2) :
    (ofPlane P).IsTriangle (discChart c r hr.ne') i j k a b a' b' a'' b'' x y z := by
  refine ⟨fun l u => ?_, arcSelfMeet_ofPlane_eq_empty h.2.1,
    arcSelfMeet_ofPlane_eq_empty h.2.2.1, arcSelfMeet_ofPlane_eq_empty h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
  · rw [disc_discChart c hr]
    exact h.1.1 l u
  · exact (overIn_ofPlane_iff c hr.ne' h.mem_top_middle.2.2 hx).2 h.2.2.2.2.2.2.2.1
  · exact (overIn_ofPlane_iff c hr.ne' h.mem_top_bottom.2.2 hy).2 h.2.2.2.2.2.2.2.2.1
  · exact (overIn_ofPlane_iff c hr.ne' h.mem_middle_bottom.2.2 hz).2 h.2.2.2.2.2.2.2.2.2

/-- **The third move.**  Plane diagrams which differ by a third Reidemeister move give marked
diagrams which differ by a move `R̄₃`. -/
theorem isMove3_ofPlane (h : D.IsOmega3 D') : (ofPlane D).IsMove3 (ofPlane D') := by
  obtain ⟨c, r, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩ := h
  have h' := h.reverse
  refine ⟨discChart c r h.radius_pos.ne', i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z',
    isDiscChart_discChart c r _, fun l u hi hj hk => ⟨(h.1 l u hi hj hk).1, ?_⟩,
    isTriangle_ofPlane h.radius_pos h.2.1 h.not_sameParam_top_middle
      h.not_sameParam_top_bottom h.not_sameParam_middle_bottom,
    isTriangle_ofPlane h.radius_pos h.2.2.1 h'.not_sameParam_top_middle
      h'.not_sameParam_top_bottom h'.not_sameParam_middle_bottom, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2⟩
  refine ofPlane_isAhead_iff_of_changedInDisc h.changedInDisc (fun p hp hc => ?_)
    (fun hO => hO.elim hi fun hO' => hO'.elim hj hk)
  rcases h.2.1.eq_of_mem_crossings hp hc with rfl | rfl | rfl
  · exact h.apply_top_middle_mem_ball
  · exact h.apply_top_bottom_mem_ball
  · exact h.apply_middle_bottom_mem_ball

end Moves

/-! ### The handedness of a disc chart -/

section Handedness

variable {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))}

/-- **Charts of either handedness.**  A disc chart of the plane reads all the crossings in its
disc in the same way: either, at every crossing in the disc of every plane diagram, the marked
corners make a branch pass over exactly if it is the overcrossing, or at every such crossing
they make a branch pass over exactly if the other branch is the overcrossing. -/
theorem IsDiscChart.overIn_ofPlane_iff_isOver
    (he : IsDiscChart 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e) :
    (∀ (n : ℕ) (P : PlaneDiagram n) (i j : Fin n) (s t : ℝ), P i s = P j t →
        ¬ SameParam i j s t → P i s ∈ disc e →
        ((ofPlane P).OverIn e i s j t ↔ P.IsOver i s)) ∨
      ∀ (n : ℕ) (P : PlaneDiagram n) (i j : Fin n) (s t : ℝ), P i s = P j t →
        ¬ SameParam i j s t → P i s ∈ disc e →
        ((ofPlane P).OverIn e i s j t ↔ P.IsOver j t) :=
  planeDet_chart_ofPlane_pos_iff_isOver he.1 he.2.1 he.2.2

end Handedness

/-! ### From marked moves back to the overcrossings -/

section Back

variable {D D' : PlaneDiagram n}
  {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))}

/-- If the marked diagram of the plane diagram `D'` is the marked diagram of `D` with one strand
pushed over another, inside the disc of any chart, then the two new vertices are two different
crossings of `D'`, and one of the two arcs is the overcrossing of `D'` at both of them: the
first arc if the chart keeps the sense of rotation, the second if it reverses it. -/
theorem AddsBigon.isOver_of_ofPlane {i j : Fin n} {a b a' b' : ℝ} {p q : ℝ × ℝ}
    (h : AddsBigon (ofPlane D) (ofPlane D') e i j a b a' b' p q) :
    D' i p.1 = D' j p.2 ∧ D' i q.1 = D' j q.2 ∧ D' i p.1 ≠ D' i q.1 ∧
      ¬ SameParam i j p.1 p.2 ∧ ¬ SameParam i j q.1 q.2 ∧
      (D'.IsOver i p.1 ∧ D'.IsOver i q.1 ∨ D'.IsOver j p.2 ∧ D'.IsOver j q.2) := by
  obtain ⟨he, -, -, hdisc, -, -, h0, hs1, hs2, hm, hpq, ho1, ho2⟩ := h
  have hp : p ∈ (ofPlane D').arcMeet i a b j a' b' := hm ▸ mem_insert _ _
  have hq : q ∈ (ofPlane D').arcMeet i a b j a' b' :=
    hm ▸ mem_insert_of_mem _ (mem_singleton _)
  have hns : ∀ x ∈ (ofPlane D').arcMeet i a b j a' b', ¬ SameParam i j x.1 x.2 := by
    intro x hx hs
    have hmem : x ∈ (ofPlane D).arcMeet i a b j a' b' :=
      ⟨hx.1, hx.2.1, D.apply_eq_of_sameParam hs⟩
    rw [h0] at hmem
    exact hmem
  have hdp : D' i p.1 ∈ disc e := (hdisc i p.1).2 (Or.inl (PlaneDiagram.onArc_of_mem hp.1))
  have hdq : D' i q.1 ∈ disc e := (hdisc i q.1).2 (Or.inl (PlaneDiagram.onArc_of_mem hq.1))
  have hne : D' i p.1 ≠ D' i q.1 := by
    intro heq
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
      have hmem : (p.2, q.2) ∈ (ofPlane D').arcSelfMeet j a' b' :=
        ⟨hp.2.1, hq.2.1, h2, (hp.2.2.symm.trans heq).trans hq.2.2⟩
      rw [hs2] at hmem
      exact hmem
    · have hmem : (p.1, q.1) ∈ (ofPlane D').arcSelfMeet i a b := ⟨hp.1, hq.1, h1, heq⟩
      rw [hs1] at hmem
      exact hmem
  refine ⟨hp.2.2, hq.2.2, hne, hns p hp, hns q hq, ?_⟩
  rcases he.overIn_ofPlane_iff_isOver with hA | hB
  · exact Or.inl ⟨(hA n D' i j p.1 p.2 hp.2.2 (hns p hp) hdp).1 ho1,
      (hA n D' i j q.1 q.2 hq.2.2 (hns q hq) hdq).1 ho2⟩
  · exact Or.inr ⟨(hB n D' i j p.1 p.2 hp.2.2 (hns p hp) hdp).1 ho1,
      (hB n D' i j q.1 q.2 hq.2.2 (hns q hq) hdq).1 ho2⟩

end Back

/-! ### The clasp -/

/-- In the clasp, the diagram of the circle and the finger in which the finger passes over the
circle at the upper crossing and under it at the lower one, each of the two curves is the
overcrossing at one crossing only. -/
theorem clasp_apply_eq_of_isOver {m : Fin 2} {u v : ℝ}
    (hu : (Witness.bigonDiagram true true false).IsOver m u)
    (hv : (Witness.bigonDiagram true true false).IsOver m v) :
    Witness.bigonDiagram true true false m u = Witness.bigonDiagram true true false m v := by
  have key : ∀ (m : Fin 2) (u v : ℝ), (Witness.bigonDiagram true true false).IsOver m u →
      (Witness.bigonDiagram true true false).IsOver m v →
      Witness.bigonDiagram true true false m u = Witness.bigonDiagram true true false m v := by
    refine Fin.forall_fin_two.2 ⟨fun u v hu hv => ?_, fun u v hu hv => ?_⟩
    · have hsin : ∀ w, (Witness.bigonDiagram true true false).IsOver 0 w →
          Real.cos w = 1 / 2 ∧ Real.sin w = -(Real.sqrt 3 / 2) := by
        intro w hw
        obtain ⟨-, hc, hneg⟩ := (Witness.bigonDiagram_isOver_zero_iff true true false w).1 hw
        rcases Witness.sin_eq_of_cos_sq_eq (t := w) (by rw [hc]; norm_num) with h | h
        · exact absurd ((Witness.bigonHeight_neg_iff_upper true false h).1 hneg) (by decide)
        · exact ⟨hc, h⟩
      rw [Witness.bigonDiagram_zero_apply, Witness.bigonDiagram_zero_apply, (hsin u hu).1,
        (hsin u hu).2, (hsin v hv).1, (hsin v hv).2]
    · have hsin : ∀ w, (Witness.bigonDiagram true true false).IsOver 1 w →
          Real.cos w = -1 / 2 ∧ Real.sin w = Real.sqrt 3 / 2 := by
        intro w hw
        obtain ⟨-, hc, hpos⟩ := (Witness.bigonDiagram_isOver_one_iff true true false w).1 hw
        rcases Witness.sin_eq_of_cos_sq_eq (t := w) (by rw [hc]; norm_num) with h | h
        · exact ⟨hc, h⟩
        · exact absurd ((Witness.bigonHeight_pos_iff_lower true false h).1 hpos) (by decide)
      rw [Witness.bigonDiagram_one_apply, Witness.bigonDiagram_one_apply,
        Witness.fingerX_congr true ((hsin u hu).1.trans (hsin v hv).1.symm), (hsin u hu).2,
        (hsin v hv).2]
  exact key m u v hu hv

/-- **The clasp is not a move `R̄₂`**, whatever the chart, the disc and the arcs: the marked
diagram of the clasp, in which the finger passes over the circle at one crossing and under it
at the other, does not differ from the marked diagram of the two disjoint circles by a move
`R̄₂`, although it has two vertices more, between the same two arcs.  Read in a chart of either
handedness, the marked corners make no arc the upper one at both vertices. -/
theorem not_isMove2_clasp (o₁ o₂ : Bool) :
    ¬ (ofPlane (Witness.bigonDiagram false o₁ o₂)).IsMove2
      (ofPlane (Witness.bigonDiagram true true false)) := by
  rintro (⟨e, i, j, a, b, a', b', p, q, h⟩ | ⟨e, i, j, a, b, a', b', p, q, h⟩)
  · obtain ⟨e1, e2, hne, -, -, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h.isOver_of_ofPlane
    · exact hne (clasp_apply_eq_of_isOver h1 h2)
    · exact hne ((e1.trans (clasp_apply_eq_of_isOver h1 h2)).trans e2.symm)
  · obtain ⟨e1, -, -, hns, -, -⟩ := h.isOver_of_ofPlane
    have hmem := (Witness.bigonDiagram false o₁ o₂).mem_crossings e1 hns
    rw [Witness.crossings_bigonDiagram_false] at hmem
    exact hmem

/-! ### The Tait number and the writhe -/

/-- The marks of the marked diagram of a plane diagram depend only on the point of the
circles. -/
theorem ofPlane_isAhead_iff_of_sameParam {P : PlaneDiagram n} {k k' : Fin n} {u u' : ℝ}
    (hs : SameParam k k' u u') : (ofPlane P).IsAhead k u ↔ (ofPlane P).IsAhead k' u' := by
  rw [ofPlane_isAhead_iff, ofPlane_isAhead_iff, P.over_iff_of_sameParam hs,
    P.apply_eq_of_sameParam hs, P.deriv_eq_of_sameParam hs]
  refine or_congr_right (exists_congr fun i => exists_congr fun s =>
    and_congr_right fun _ => and_congr_left fun _ => not_congr ?_)
  exact ⟨fun h => h.trans hs, fun h => h.trans hs.symm⟩

/-- At a crossing of the `i`-th curve of a plane diagram with itself, passed on the upper branch
at the parameter `s`, the sign of the vertex of the marked diagram is the local writhe. -/
theorem selfSign_ofPlane_of_isOver {P : PlaneDiagram n} {i : Fin n} {s t : ℝ}
    (h : P i s = P i t) (hne : ¬ SameParam i i s t) (ho : P.IsOver i s) :
    (ofPlane P).selfSign i (P i s) = P.localWrithe (P i s) := by
  have hu : ¬ P.IsOver i t := (P.isOver_xor h hne).1 ho
  have hA := ofPlane_isAhead_iff_of_not_isOver h hne hu
  have hs : (ofPlane P).IsAhead i s := ofPlane_isAhead_of_isOver ho
  rw [P.localWrithe_of_over h hne ho]
  unfold selfSign
  by_cases hpos : 0 < planeDet (deriv (P i) s) (deriv (P i) t)
  · rw [if_pos hpos, if_pos]
    exact ⟨s, t, rfl, h.symm, hne, iff_of_true hs (hA.2 hpos)⟩
  · rw [if_neg hpos, if_neg, if_pos ⟨s, t, rfl, h.symm, hne⟩]
    rintro ⟨s', t', h1, h2, hne', hiff⟩
    have ht : ¬ (ofPlane P).IsAhead i t := fun hh => hpos (hA.1 hh)
    rcases P.sameParam_or_sameParam h h1 hne with e1 | e1 <;>
      rcases P.sameParam_or_sameParam h h2 hne with e2 | e2
    · exact hne' (e1.trans e2.symm)
    · rw [ofPlane_isAhead_iff_of_sameParam e1, ofPlane_isAhead_iff_of_sameParam e2] at hiff
      exact ht (hiff.1 hs)
    · rw [ofPlane_isAhead_iff_of_sameParam e1, ofPlane_isAhead_iff_of_sameParam e2] at hiff
      exact ht (hiff.2 hs)
    · exact hne' (e1.trans e2.symm)

/-- At a crossing of the `i`-th curve of a plane diagram with itself, the sign of the vertex of
the marked diagram is the local writhe of the crossing. -/
theorem selfSign_ofPlane {P : PlaneDiagram n} {i : Fin n} {s t : ℝ} (h : P i s = P i t)
    (hne : ¬ SameParam i i s t) : (ofPlane P).selfSign i (P i s) = P.localWrithe (P i s) := by
  by_cases ho : P.IsOver i s
  · exact selfSign_ofPlane_of_isOver h hne ho
  · have ho' : P.IsOver i t := not_not.1 fun hu => ho ((P.isOver_xor h hne).2 hu)
    rw [h]
    exact selfSign_ofPlane_of_isOver h.symm (fun hs => hne hs.symm) ho'

/-- For a knot diagram in the plane, the sign of every point as a vertex of the marked diagram
is its local writhe. -/
theorem selfSign_ofPlane_knot (P : PlaneDiagram 1) (x : EuclideanSpace ℝ (Fin 2)) :
    (ofPlane P).selfSign 0 x = P.localWrithe x := by
  by_cases hx : x ∈ P.crossings
  · obtain ⟨i, j, s, t, rfl, h2, hne⟩ := hx
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    exact selfSign_ofPlane h2.symm hne
  · rw [P.localWrithe_eq_zero hx]
    unfold selfSign
    rw [if_neg, if_neg]
    · rintro ⟨s, t, h1, h2, hne⟩
      exact hx ⟨0, 0, s, t, h1, h2, hne⟩
    · rintro ⟨s, t, h1, h2, hne, -⟩
      exact hx ⟨0, 0, s, t, h1, h2, hne⟩

/-- **The Tait number of a knot diagram is its writhe**: the Tait number of the marked diagram
of a plane knot diagram is the writhe of the plane diagram. -/
theorem tait_ofPlane_knot (P : PlaneDiagram 1) : (ofPlane P).tait 0 = P.writhe := by
  unfold tait PlaneDiagram.writhe
  rw [finsum_mem_def]
  refine finsum_congr fun x => ?_
  rw [selfSign_ofPlane_knot]
  by_cases hx : x ∈ P.crossings
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, P.localWrithe_eq_zero hx]

/-! ### Isotopies of the plane and the generated relation -/

section Isotopy

variable {D D' : PlaneDiagram n} {φ : Fin n → ℝ → ℝ}
  {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

/-- If the curves of `D'` are the images, under a differentiable map `g` of the plane which
keeps the sense of rotation, of the curves of `D` with changed parameters, then at a common
point of two branches the velocities of `D'` have a positive determinant exactly if those of
`D` have one. -/
theorem planeDet_deriv_image_pos_iff (hφ : ∀ i, IsCircleReparam (φ i))
    (hgd : Differentiable ℝ g) (hpos : ∀ x, 0 < jacobian g x)
    (hD' : ∀ i t, D' i t = g (D i (φ i t))) {i k : Fin n} {s t : ℝ}
    (h : D i (φ i s) = D k (φ k t)) :
    0 < planeDet (deriv (D' i) s) (deriv (D' k) t) ↔
      0 < planeDet (deriv (D i) (φ i s)) (deriv (D k) (φ k t)) := by
  have hderiv : ∀ (l : Fin n) (u : ℝ), deriv (D' l) u =
      fderiv ℝ g (D l (φ l u)) (deriv (φ l) u • deriv (D l) (φ l u)) := by
    intro l u
    have hfun : D' l = g ∘ fun v => D l (φ l v) := funext fun v => hD' l v
    have h1 : HasDerivAt (fun v => D l (φ l v)) (deriv (φ l) u • deriv (D l) (φ l u)) u := by
      have hD1 : HasDerivAt (D l) (deriv (D l) (φ l u)) (φ l u) :=
        ((D.contDiff l).differentiable (by simp) _).hasDerivAt
      have hφ1 : HasDerivAt (φ l) (deriv (φ l) u) u :=
        ((hφ l).1.differentiable (by simp) _).hasDerivAt
      exact hD1.scomp u hφ1
    rw [hfun]
    exact ((hgd _).hasFDerivAt.comp_hasDerivAt u h1).deriv
  rw [hderiv i s, hderiv k t, h, planeDet_map, planeDet_smul_smul, ← mul_assoc]
  exact mul_pos_iff_of_pos_left (mul_pos (hpos _) (mul_pos ((hφ i).2.2 _) ((hφ k).2.2 _)))

/-- If the curves of `D'` are the images, under an injective differentiable map `g` of the plane
which keeps the sense of rotation, of the curves of `D` with changed parameters, and the
overcrossings correspond, then the marks of the marked diagrams correspond. -/
theorem ofPlane_isAhead_image_iff (hφ : ∀ i, IsCircleReparam (φ i))
    (hg : Function.Injective g) (hgd : Differentiable ℝ g) (hpos : ∀ x, 0 < jacobian g x)
    (hD' : ∀ i t, D' i t = g (D i (φ i t)))
    (hover : ∀ i t, D'.IsOver i t ↔ D.IsOver i (φ i t)) (k : Fin n) (t : ℝ) :
    (ofPlane D').IsAhead k t ↔ (ofPlane D).IsAhead k (φ k t) := by
  rw [ofPlane_isAhead_iff, ofPlane_isAhead_iff, hover]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨i, s, e, hne, hp⟩
    have e' : D i (φ i s) = D k (φ k t) := hg (by rw [← hD', ← hD', e])
    exact ⟨i, φ i s, e', fun hs => hne ((sameParam_reparam_iff hφ).1 hs),
      (planeDet_deriv_image_pos_iff hφ hgd hpos hD' e').1 hp⟩
  · rintro ⟨i, s₀, e, hne, hp⟩
    obtain ⟨s, rfl⟩ := (hφ i).surjective s₀
    exact ⟨i, s, by rw [hD', hD', e],
      fun hs => hne ((sameParam_reparam_iff hφ).2 hs),
      (planeDet_deriv_image_pos_iff hφ hgd hpos hD' e).2 hp⟩

/-- **Isotopies of the plane, the numbering kept.**  If an isotopy of the plane carries each
component of a plane diagram onto the component of another with the same number, the marked
diagrams are isotopic, every component staying in its place. -/
theorem isotopicVia_ofPlane (h : D.NumberedIsotopic D') :
    (ofPlane D).IsotopicVia (Equiv.refl (Fin n)) (ofPlane D') := by
  obtain ⟨φ, hφ, ⟨-, -, ψ, hψ, hψ0, hψ1⟩, hover⟩ := h
  have hD' : ∀ i t, D' i t = ψ 1 (D i (φ i t)) := fun i t => (congrFun hψ1 (i, t)).symm
  have hmarks := ofPlane_isAhead_image_iff hφ (ψ 1).injective
    ((ψ 1).contDiff.differentiable (by simp))
    (fun x => planeDet_fderiv_isotopy_pos ψ hψ hψ0 1 x) hD' hover
  refine ⟨fun _ => false, φ, hφ, ⟨inferInstance, inferInstance, ψ, hψ, hψ0, hψ1⟩, fun i t => ?_⟩
  rw [← hmarks]
  constructor
  · rintro ⟨-, h2⟩
    exact h2.2 rfl
  · intro hA
    exact ⟨(ofPlane D').isAhead_crossing hA, fun _ => rfl, fun _ => hA⟩

/-- The marked diagram of a plane diagram with relabelled components is the marked diagram of the
plane diagram, relabelled. -/
theorem ofPlane_reindex (P : PlaneDiagram n) (σ : Equiv.Perm (Fin n)) :
    ofPlane (P.reindex σ) = (ofPlane P).reindex σ := by
  refine MarkedDiagram.ext (fun _ _ => rfl) fun k u => ?_
  show (P.IsOver (σ k) u ∨ ∃ i s, P (σ i) s = P (σ k) u ∧ ¬ SameParam i k s u ∧
      0 < planeDet (deriv (P (σ i)) s) (deriv (P (σ k)) u)) ↔
    (P.IsOver (σ k) u ∨ ∃ i s, P i s = P (σ k) u ∧ ¬ SameParam i (σ k) s u ∧
      0 < planeDet (deriv (P i) s) (deriv (P (σ k)) u))
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨i, s, e, hne, hp⟩
    exact ⟨σ i, s, e, fun hs => hne ⟨σ.injective hs.1, hs.2⟩, hp⟩
  · rintro ⟨i, s, e, hne, hp⟩
    refine ⟨σ.symm i, s, by rwa [Equiv.apply_symm_apply], fun hs => hne ⟨?_, hs.2⟩, ?_⟩
    · rw [← hs.1, Equiv.apply_symm_apply]
    · rwa [Equiv.apply_symm_apply]

/-- **Isotopies of the plane.**  Plane diagrams which are plane isotopic give marked diagrams
which are isotopic; the correspondence of the components is the one given by the isotopy of the
plane. -/
theorem exists_isotopicVia_ofPlane (h : D.PlaneIsotopic D') :
    ∃ e : Fin n ≃ Fin n, (ofPlane D).IsotopicVia e (ofPlane D') := by
  obtain ⟨σ, h⟩ := h
  have h1 : D.NumberedIsotopic (D'.reindex σ⁻¹) := by
    have h2 := (h.symm.reindex σ⁻¹).symm
    rwa [PlaneDiagram.reindex_reindex, mul_inv_cancel, PlaneDiagram.reindex_one] at h2
  obtain ⟨ε, φ, hφ, hiso, hmark⟩ := isotopicVia_ofPlane h1
  refine ⟨σ⁻¹, ε, φ, hφ, ?_, ?_⟩
  · rw [← ofPlane_reindex]
    exact hiso
  · rw [← ofPlane_reindex]
    exact hmark

/-- **The generated relation.**  Plane diagrams which are related by isotopies of the plane and
Reidemeister moves give marked diagrams which are related by isotopies and moves `R̄₁`, `R̄₂`,
`R̄₃`; the correspondence of the components is the one given by the isotopies of the plane. -/
theorem exists_moveEquivalentVia_ofPlane (h : D.ReidemeisterEquivalent D') :
    ∃ e : Fin n ≃ Fin n, (ofPlane D).MoveEquivalentVia e (ofPlane D') := by
  rw [PlaneDiagram.reidemeisterEquivalent_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨_, MoveEquivalentVia.refl⟩
  | tail _ hstep ih =>
    obtain ⟨e, ih⟩ := ih
    rcases hstep with hiso | h1 | h2 | h3
    · obtain ⟨e', he'⟩ := exists_isotopicVia_ofPlane hiso
      exact ⟨_, MoveEquivalentVia.isotopy ih he'⟩
    · exact ⟨e, MoveEquivalentVia.move1 ih (isMove1_ofPlane h1)⟩
    · exact ⟨e, MoveEquivalentVia.move2 ih (isMove2_ofPlane h2)⟩
    · exact ⟨e, MoveEquivalentVia.move3 ih (isMove3_ofPlane h3)⟩

end Isotopy

end MarkedDiagram

end Diagram
