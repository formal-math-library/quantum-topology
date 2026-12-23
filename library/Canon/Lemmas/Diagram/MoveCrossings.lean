/-
Crossings of plane diagrams under the Reidemeister moves.
-/
import Canon.Diagram.PlaneMoves
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.Diagram.PlaneMoveRelations

/-!
# Crossings of plane diagrams under the Reidemeister moves

Consequences of the definitions of the local moves on plane diagrams
(`Canon.Diagram.PlaneMoves`): what a move does to the arcs in its disc, to the crossings of the
diagram, to their number and to the writhe.

## Main definitions

* `Diagram.PlaneDiagram.overPoints`: the points at which one curve of a diagram passes over
  another.

## Main results

* `Diagram.PlaneDiagram.OnArc.exists_sameParam`, `lt_add_two_pi_of_arcSelfMeet_eq_empty`: a point
  of a closed arc is given by a parameter of the interval; an arc without double points is shorter
  than the circle.
* `Diagram.PlaneDiagram.ChangedInDisc.mem_crossings_iff`, `ChangedInDisc.localWrithe_eq`: two
  diagrams that differ only inside a disc have the same crossings, with the same signs, outside
  the disc.
* `Diagram.PlaneDiagram.AddsKink.crossings_eq`, `AddsKink.crossingNumber_eq`,
  `AddsKink.writhe_eq`: the first move adds exactly one crossing, in the interior of the disc, and
  changes the writhe by its sign.
* `Diagram.PlaneDiagram.AddsTwoCurls.crossingNumber_eq`, `AddsTwoCurls.writhe_eq`: the framed
  first move adds two crossings and keeps the writhe.
* `Diagram.PlaneDiagram.AddsKink.addsTwoCurls`, `AddsKink.isFOmega1_of_addsKink`: a kink followed
  by a second kink on the same arc inside its disc, with the loops turning the same way and
  opposite choices of the overcrossing, is a framed first move.
* `Diagram.PlaneDiagram.IsForwardMove.exists_isFOmega1_of_placed`: a first move followed by a
  small kink of the complementary form, placed on its arc after the crossing, is a framed first
  move.
* `Diagram.PlaneDiagram.AddsBigon.crossingNumber_eq`, `AddsBigon.writhe_eq`: the second move adds
  two crossings and keeps the writhe.
* `Diagram.PlaneDiagram.SlidesTriangle.crossings_inter_closedBall`,
  `SlidesTriangle.crossingNumber_eq`: the three crossings of a third move are the only crossings
  in its disc, and the move keeps the number of crossings.
* `Diagram.PlaneDiagram.NumberedIsotopic.ncard_overPoints`, `AddsBigon.ncard_overPoints`,
  `SlidesTriangle.ncard_overPoints`: how the moves change the number of points at which one curve
  passes over another.
* `Diagram.PlaneDiagram.SlidesTriangle.reorient_middle`,
  `SlidesTriangle.isForwardMove_reorient_middle`: reversing the middle strand of a third move
  gives a third move, of the oriented form with the two signs of the middle strand changed.
* `Diagram.PlaneDiagram.AddsKink.congr`, `AddsTwoCurls.congr`, `AddsBigon.congr`,
  `SlidesTriangle.congr`: a move depends only on what its disc contains: two diagrams that agree
  with the diagrams of a move on the arcs of the move, stay outside the disc elsewhere and agree
  with each other there, differ by the same move.
-/

open Set

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-! ### Arcs of the circles -/

/-- A parameter between `a` and `b` lies on the closed arc `[a, b]`. -/
theorem onArc_of_mem {i : Fin n} {a b u : ℝ} (hu : u ∈ Icc a b) : OnArc i a b i u :=
  ⟨rfl, 0, by simpa using hu⟩

/-- A parameter strictly between `a` and `b` lies on the open arc `(a, b)`. -/
theorem inArc_of_mem {i : Fin n} {a b u : ℝ} (hu : u ∈ Ioo a b) : InArc i a b i u :=
  ⟨rfl, 0, by simpa using hu⟩

/-- The open arc is contained in the closed arc. -/
theorem InArc.onArc {i j : Fin n} {a b u : ℝ} (h : InArc i a b j u) : OnArc i a b j u := by
  obtain ⟨rfl, k, hk⟩ := h
  exact ⟨rfl, k, Ioo_subset_Icc_self hk⟩

/-- A point of the closed arc `[a, b]` of the `i`-th circle is the same point of the circles as
some parameter between `a` and `b`. -/
theorem OnArc.exists_sameParam {i j : Fin n} {a b u : ℝ} (h : OnArc i a b j u) :
    ∃ v ∈ Icc a b, SameParam j i u v := by
  obtain ⟨rfl, k, hk⟩ := h
  exact ⟨u + k * (2 * Real.pi), hk, rfl, -k, by push_cast; ring⟩

/-- A point of the open arc `(a, b)` of the `i`-th circle is the same point of the circles as
some parameter strictly between `a` and `b`. -/
theorem InArc.exists_sameParam {i j : Fin n} {a b u : ℝ} (h : InArc i a b j u) :
    ∃ v ∈ Ioo a b, SameParam j i u v := by
  obtain ⟨rfl, k, hk⟩ := h
  exact ⟨u + k * (2 * Real.pi), hk, rfl, -k, by push_cast; ring⟩

/-- If the arc `[a, b]` is shorter than the circle, its end point `a` is not on the open arc. -/
theorem not_inArc_left {i : Fin n} {a b : ℝ} (hab : b < a + 2 * Real.pi) : ¬ InArc i a b i a := by
  rintro ⟨-, k, hk1, hk2⟩
  have hpi := Real.pi_pos
  have h1 : (0 : ℝ) < k := by
    by_contra h
    have : (k : ℝ) * (2 * Real.pi) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by positivity)
    linarith
  have h2 : (1 : ℝ) ≤ k := by
    have : 1 ≤ k := by
      have : 0 < k := by exact_mod_cast h1
      omega
    exact_mod_cast this
  nlinarith

/-- If the arc `[a, b]` is shorter than the circle, its end point `b` is not on the open arc. -/
theorem not_inArc_right {i : Fin n} {a b : ℝ} (hab : b < a + 2 * Real.pi) :
    ¬ InArc i a b i b := by
  rintro ⟨-, k, hk1, hk2⟩
  have hpi := Real.pi_pos
  have h1 : (k : ℝ) < 0 := by
    by_contra h
    have : 0 ≤ (k : ℝ) * (2 * Real.pi) := mul_nonneg (not_lt.1 h) (by positivity)
    linarith
  have h2 : (k : ℝ) ≤ -1 := by
    have : k ≤ -1 := by
      have : k < 0 := by exact_mod_cast h1
      omega
    exact_mod_cast this
  nlinarith

/-- Two parameters of an arc shorter than the circle are the same point of the circles only if
they are equal. -/
theorem eq_of_sameParam_of_mem_Icc {i j : Fin n} {a b s t : ℝ} (hab : b < a + 2 * Real.pi)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (h : SameParam i j s t) : s = t := by
  obtain ⟨-, k, hk⟩ := h
  have hpi := Real.pi_pos
  have hk0 : k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have h2 : (k : ℝ) ≤ -1 := by
        have : k ≤ -1 := by omega
        exact_mod_cast this
      nlinarith [hs.1, hs.2, ht.1, ht.2]
    · have h2 : (1 : ℝ) ≤ k := by
        have : 1 ≤ k := by omega
        exact_mod_cast this
      nlinarith [hs.1, hs.2, ht.1, ht.2]
  rw [hk0] at hk
  simpa [sub_eq_zero] using hk

/-! ### Double points of an arc -/

/-- An arc without double points is shorter than the circle. -/
theorem lt_add_two_pi_of_arcSelfMeet_eq_empty {D : PlaneDiagram n} {i : Fin n} {a b : ℝ}
    (h : D.arcSelfMeet i a b = ∅) : b < a + 2 * Real.pi := by
  by_contra hab
  have hpi := Real.pi_pos
  have hmem : (a, a + 2 * Real.pi) ∈ D.arcSelfMeet i a b :=
    ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, not_lt.1 hab⟩, by simp; positivity,
      (D.periodic i a).symm⟩
  rw [h] at hmem
  exact hmem

/-- A double point of an arc shorter than the circle is a crossing of the diagram. -/
theorem mem_crossings_of_mem_arcSelfMeet {D : PlaneDiagram n} {i : Fin n} {a b : ℝ} {p : ℝ × ℝ}
    (hab : b < a + 2 * Real.pi) (hp : p ∈ D.arcSelfMeet i a b) : D i p.1 ∈ D.crossings := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  exact D.mem_crossings h4 fun h => h3.ne (eq_of_sameParam_of_mem_Icc hab h1 h2 h)

/-- Two different points of one closed arc with the same image under a diagram give a double
point of the arc. -/
theorem exists_mem_arcSelfMeet_of_onArc (E : PlaneDiagram n) {i l l' : Fin n} {a b u v : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hu : OnArc i a b l u) (hv : OnArc i a b l' v)
    (hne : ¬ SameParam l l' u v) (hpu : E l u = p) (hpv : E l' v = p) :
    ∃ q ∈ E.arcSelfMeet i a b, E i q.1 = p := by
  obtain ⟨u', hu', hlu⟩ := hu.exists_sameParam
  obtain ⟨v', hv', hlv⟩ := hv.exists_sameParam
  have hu'' : E i u' = p := (E.apply_eq_of_sameParam hlu).symm.trans hpu
  have hv'' : E i v' = p := (E.apply_eq_of_sameParam hlv).symm.trans hpv
  have hne' : u' ≠ v' := by
    rintro rfl
    exact hne (hlu.trans hlv.symm)
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · exact ⟨(u', v'), ⟨hu', hv', hlt, hu''.trans hv''.symm⟩, hu''⟩
  · exact ⟨(v', u'), ⟨hv', hu', hlt, hv''.trans hu''.symm⟩, hv''⟩

/-- A point of one closed arc and a point of another with the same image under a diagram give a
meeting point of the two arcs. -/
theorem exists_mem_arcMeet_of_onArc (E : PlaneDiagram n) {i j l l' : Fin n} {a b a' b' u v : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} (hu : OnArc i a b l u) (hv : OnArc j a' b' l' v)
    (hpu : E l u = p) (hpv : E l' v = p) :
    ∃ q ∈ E.arcMeet i a b j a' b', E i q.1 = p := by
  obtain ⟨u', hu', hlu⟩ := hu.exists_sameParam
  obtain ⟨v', hv', hlv⟩ := hv.exists_sameParam
  have hu'' : E i u' = p := (E.apply_eq_of_sameParam hlu).symm.trans hpu
  have hv'' : E j v' = p := (E.apply_eq_of_sameParam hlv).symm.trans hpv
  exact ⟨(u', v'), ⟨hu', hv', hu''.trans hv''.symm⟩, hu''⟩

/-! ### Diagrams that differ inside a disc -/

/-- In a diagram that meets a disc in arcs, the open arcs are part of the closed arcs. -/
theorem MeetsDisc.closed_of_open {D : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {C O : Fin n → ℝ → Prop} (h : D.MeetsDisc c r C O) {j : Fin n} {u : ℝ} (hO : O j u) : C j u :=
  (h.1 j u).1 (Metric.ball_subset_closedBall ((h.2 j u).2 hO))

/-- A crossing in the closed disc of a diagram that meets the disc in arcs is the common image of
two different points of the closed arcs. -/
theorem MeetsDisc.exists_of_mem_crossings {D : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} {C O : Fin n → ℝ → Prop} (h : D.MeetsDisc c r C O) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ D.crossings) (hball : p ∈ Metric.closedBall c r) :
    ∃ j k u v, D j u = p ∧ D k v = p ∧ ¬ SameParam j k u v ∧ C j u ∧ C k v := by
  obtain ⟨j, k, u, v, hu, hv, hne⟩ := hp
  exact ⟨j, k, u, v, hu, hv, hne, (h.1 j u).1 (hu ▸ hball), (h.1 k v).1 (hv ▸ hball)⟩

/-- Two diagrams that differ only inside a disc have the same crossings outside the open disc. -/
theorem ChangedInDisc.mem_crossings_iff {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} {C O : Fin n → ℝ → Prop} (h : ChangedInDisc D D' c r C O)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ Metric.ball c r) :
    p ∈ D'.crossings ↔ p ∈ D.crossings := by
  obtain ⟨h1, h2, h3⟩ := h
  constructor
  · rintro ⟨j, k, s, t, hs, ht, hne⟩
    have hOs : ¬ O j s := fun hO => hp (hs ▸ (h3.2 j s).2 hO)
    have hOt : ¬ O k t := fun hO => hp (ht ▸ (h3.2 k t).2 hO)
    exact ⟨j, k, s, t, (h1 j s hOs).1 ▸ hs, (h1 k t hOt).1 ▸ ht, hne⟩
  · rintro ⟨j, k, s, t, hs, ht, hne⟩
    have hOs : ¬ O j s := fun hO => hp (hs ▸ (h2.2 j s).2 hO)
    have hOt : ¬ O k t := fun hO => hp (ht ▸ (h2.2 k t).2 hO)
    exact ⟨j, k, s, t, ((h1 j s hOs).1).trans hs, ((h1 k t hOt).1).trans ht, hne⟩

/-- Two diagrams that differ only inside a disc have the same overcrossings, the same points and
the same tangent vectors at every parameter that is not on the closed arcs. -/
theorem ChangedInDisc.deriv_eq {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} {C O : Fin n → ℝ → Prop} (h : ChangedInDisc D D' c r C O) {j : Fin n} {u : ℝ}
    (hu : ¬ C j u) : deriv (D' j) u = deriv (D j) u := by
  obtain ⟨h1, h2, -⟩ := h
  have hopen : IsOpen {v : ℝ | D j v ∉ Metric.closedBall c r} :=
    (Metric.isClosed_closedBall.preimage (D.contDiff j).continuous).isOpen_compl
  have hmem : u ∈ {v : ℝ | D j v ∉ Metric.closedBall c r} := fun hv => hu ((h2.1 j u).1 hv)
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [hopen.mem_nhds hmem] with v hv
  exact (h1 j v fun hO => hv (Metric.ball_subset_closedBall ((h2.2 j v).2 hO))).1

/-- Two diagrams that differ only inside a disc have the same local writhe at every point outside
the closed disc. -/
theorem ChangedInDisc.localWrithe_eq {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)}
    {r : ℝ} {C O : Fin n → ℝ → Prop} (h : ChangedInDisc D D' c r C O)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∉ Metric.closedBall c r) :
    D'.localWrithe p = D.localWrithe p := by
  have key : ∀ j u, (D' j u = p ↔ D j u = p) ∧
      (D j u = p → (D'.IsOver j u ↔ D.IsOver j u) ∧ deriv (D' j) u = deriv (D j) u) := by
    intro j u
    by_cases hC : C j u
    · have h1 : D j u ≠ p := fun e => hp (e ▸ (h.2.1.1 j u).2 hC)
      have h2 : D' j u ≠ p := fun e => hp (e ▸ (h.2.2.1 j u).2 hC)
      exact ⟨⟨fun e => absurd e h2, fun e => absurd e h1⟩, fun e => absurd e h1⟩
    · have hO : ¬ O j u := fun hO => hC (h.2.1.closed_of_open hO)
      have h1 := h.1 j u hO
      exact ⟨by rw [h1.1], fun _ => ⟨h1.2, h.deriv_eq hC⟩⟩
  have hcongr : ∀ i j s t,
      (D' i s = p ∧ D' j t = p ∧ D'.IsOver i s ∧ ¬ D'.IsOver j t ∧
          0 < planeDet (deriv (D' i) s) (deriv (D' j) t) ↔
        D i s = p ∧ D j t = p ∧ D.IsOver i s ∧ ¬ D.IsOver j t ∧
          0 < planeDet (deriv (D i) s) (deriv (D j) t)) ∧
      (D' i s = p ∧ D' j t = p ∧ D'.IsOver i s ∧ ¬ D'.IsOver j t ∧
          planeDet (deriv (D' i) s) (deriv (D' j) t) < 0 ↔
        D i s = p ∧ D j t = p ∧ D.IsOver i s ∧ ¬ D.IsOver j t ∧
          planeDet (deriv (D i) s) (deriv (D j) t) < 0) := by
    intro i j s t
    by_cases hs : D i s = p
    · by_cases ht : D j t = p
      · obtain ⟨h1, h2⟩ := (key i s).2 hs
        obtain ⟨h3, h4⟩ := (key j t).2 ht
        rw [(key i s).1, (key j t).1, h1, h3, h2, h4]
        exact ⟨Iff.rfl, Iff.rfl⟩
      · have ht' : ¬ D' j t = p := fun e => ht ((key j t).1.1 e)
        exact ⟨⟨fun e => absurd e.2.1 ht', fun e => absurd e.2.1 ht⟩,
          ⟨fun e => absurd e.2.1 ht', fun e => absurd e.2.1 ht⟩⟩
    · have hs' : ¬ D' i s = p := fun e => hs ((key i s).1.1 e)
      exact ⟨⟨fun e => absurd e.1 hs', fun e => absurd e.1 hs⟩,
        ⟨fun e => absurd e.1 hs', fun e => absurd e.1 hs⟩⟩
  unfold localWrithe
  classical
  refine if_congr ?_ rfl (if_congr ?_ rfl rfl)
  · exact exists_congr fun i => exists_congr fun j => exists_congr fun s => exists_congr fun t =>
      (hcongr i j s t).1
  · exact exists_congr fun i => exists_congr fun j => exists_congr fun s => exists_congr fun t =>
      (hcongr i j s t).2

/-! ### Discs that contain a single arc -/

section OneArc

variable {D D' E : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i : Fin n} {a b : ℝ}

/-- A crossing, in the closed disc, of a diagram that meets the disc in a single arc comes from a
double point of the arc. -/
theorem MeetsDisc.exists_mem_arcSelfMeet (hE : E.MeetsDisc c r (OnArc i a b) (InArc i a b))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ E.crossings) (hball : p ∈ Metric.closedBall c r) :
    ∃ q ∈ E.arcSelfMeet i a b, E i q.1 = p := by
  obtain ⟨j, k, u, v, hu, hv, hne, hCu, hCv⟩ := hE.exists_of_mem_crossings hp hball
  exact E.exists_mem_arcSelfMeet_of_onArc hCu hCv hne hu hv

/-- A diagram that meets a disc in a single arc without double points has no crossing in the
closed disc. -/
theorem MeetsDisc.notMem_crossings (hE : E.MeetsDisc c r (OnArc i a b) (InArc i a b))
    (h0 : E.arcSelfMeet i a b = ∅) {p : EuclideanSpace ℝ (Fin 2)}
    (hball : p ∈ Metric.closedBall c r) : p ∉ E.crossings := by
  intro hp
  obtain ⟨q, hq, -⟩ := hE.exists_mem_arcSelfMeet hp hball
  rw [h0] at hq
  exact hq

/-- If two diagrams differ only on an arc inside a disc and the arc of the first has no double
point, then every double point of the arc of the second has its two parameters in the interior of
the arc. -/
theorem ChangedInDisc.mem_Ioo_of_mem_arcSelfMeet
    (h : ChangedInDisc D D' c r (OnArc i a b) (InArc i a b)) (h0 : D.arcSelfMeet i a b = ∅)
    {q : ℝ × ℝ} (hq : q ∈ D'.arcSelfMeet i a b) : q.1 ∈ Ioo a b ∧ q.2 ∈ Ioo a b := by
  have hab := lt_add_two_pi_of_arcSelfMeet_eq_empty h0
  obtain ⟨hs, ht, hst, heq⟩ := hq
  have hsphere : ∀ u, u = a ∨ u = b → D' i u ∉ Metric.ball c r := by
    rintro u (rfl | rfl) hu
    · exact not_inArc_left hab ((h.2.2.2 i u).1 hu)
    · exact not_inArc_right hab ((h.2.2.2 i u).1 hu)
  have hball : ∀ u ∈ Ioo a b, D' i u ∈ Metric.ball c r := fun u hu =>
    (h.2.2.2 i u).2 (inArc_of_mem hu)
  have hagree : ∀ u, u = a ∨ u = b → D' i u = D i u := by
    rintro u (rfl | rfl)
    · exact (h.1 i u (not_inArc_left hab)).1
    · exact (h.1 i u (not_inArc_right hab)).1
  have hends : D i a ≠ D i b := by
    intro e
    have hmem : (a, b) ∈ D.arcSelfMeet i a b :=
      ⟨left_mem_Icc.2 (hs.1.trans hs.2), right_mem_Icc.2 (hs.1.trans hs.2),
        lt_of_le_of_lt hs.1 (lt_of_lt_of_le hst ht.2), e⟩
    rw [h0] at hmem
    exact hmem
  have hsa : q.1 ≠ a := by
    intro e
    rcases eq_or_lt_of_le ht.2 with htb | htb
    · exact hends (by
        rw [← hagree a (Or.inl rfl), ← hagree b (Or.inr rfl), ← e, heq, htb])
    · exact hsphere q.1 (Or.inl e) (heq ▸ hball q.2 ⟨e ▸ hst, htb⟩)
  have htb : q.2 ≠ b := by
    intro e
    rcases eq_or_lt_of_le hs.1 with hsa' | hsa'
    · exact hsa hsa'.symm
    · exact hsphere q.2 (Or.inr e) (heq ▸ hball q.1 ⟨hsa', e ▸ hst⟩)
  exact ⟨⟨lt_of_le_of_ne hs.1 (Ne.symm hsa), hst.trans_le ht.2⟩,
    ⟨hs.1.trans_lt hst, lt_of_le_of_ne ht.2 htb⟩⟩

/-- If two diagrams differ only on an arc inside a disc and the arc of the first has no double
point, then the crossings of the second are those of the first together with the double points of
its arc. -/
theorem ChangedInDisc.crossings_eq_union
    (h : ChangedInDisc D D' c r (OnArc i a b) (InArc i a b)) (h0 : D.arcSelfMeet i a b = ∅) :
    D'.crossings = D.crossings ∪ (fun q : ℝ × ℝ => D' i q.1) '' D'.arcSelfMeet i a b := by
  have hab := lt_add_two_pi_of_arcSelfMeet_eq_empty h0
  ext p
  by_cases hball : p ∈ Metric.ball c r
  · constructor
    · intro hp
      obtain ⟨q, hq, hqp⟩ :=
        h.2.2.exists_mem_arcSelfMeet hp (Metric.ball_subset_closedBall hball)
      exact Or.inr ⟨q, hq, hqp⟩
    · rintro (hp | ⟨q, hq, rfl⟩)
      · exact absurd hp (h.2.1.notMem_crossings h0 (Metric.ball_subset_closedBall hball))
      · exact mem_crossings_of_mem_arcSelfMeet hab hq
  · rw [h.mem_crossings_iff hball]
    constructor
    · exact fun hp => Or.inl hp
    · rintro (hp | ⟨q, hq, rfl⟩)
      · exact hp
      · exact absurd ((h.2.2.2 i q.1).2
          (inArc_of_mem (h.mem_Ioo_of_mem_arcSelfMeet h0 hq).1)) hball

/-- If two diagrams differ only on an arc inside a disc and the arc of the first has no double
point, then the crossings of the first keep their signs in the second. -/
theorem ChangedInDisc.localWrithe_eq_of_mem_crossings
    (h : ChangedInDisc D D' c r (OnArc i a b) (InArc i a b)) (h0 : D.arcSelfMeet i a b = ∅)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ D.crossings) :
    D'.localWrithe p = D.localWrithe p :=
  h.localWrithe_eq fun hball => h.2.1.notMem_crossings h0 hball hp

end OneArc

/-! ### The first move -/

namespace AddsKink

variable {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i : Fin n}
  {a b s t : ℝ}

/-- The arc of a first move is shorter than the circle. -/
theorem lt_add_two_pi (h : AddsKink D D' c r i a b s t) : b < a + 2 * Real.pi :=
  lt_add_two_pi_of_arcSelfMeet_eq_empty h.2.1

/-- The parameters of the new crossing of a first move form a double point of the arc. -/
theorem mem_arcSelfMeet (h : AddsKink D D' c r i a b s t) : (s, t) ∈ D'.arcSelfMeet i a b := by
  rw [h.2.2]
  exact mem_singleton _

/-- The first parameter of the new crossing comes before the second. -/
theorem lt (h : AddsKink D D' c r i a b s t) : s < t := h.mem_arcSelfMeet.2.2.1

/-- The two parameters of the new crossing have the same image. -/
theorem apply_eq (h : AddsKink D D' c r i a b s t) : D' i s = D' i t := h.mem_arcSelfMeet.2.2.2

/-- The arc of a first move is not reduced to a point. -/
theorem left_lt_right (h : AddsKink D D' c r i a b s t) : a < b := by
  have hmem : (s, t) ∈ D'.arcSelfMeet i a b := by
    rw [h.2.2]
    exact mem_singleton _
  exact lt_of_le_of_lt hmem.1.1 (lt_of_lt_of_le hmem.2.2.1 hmem.2.1.2)

/-- The end points of the arc of a first move have different images. -/
theorem apply_left_ne_right (h : AddsKink D D' c r i a b s t) : D i a ≠ D i b := by
  intro hab
  have hmem : (a, b) ∈ D.arcSelfMeet i a b :=
    ⟨left_mem_Icc.2 h.left_lt_right.le, right_mem_Icc.2 h.left_lt_right.le, h.left_lt_right, hab⟩
  rw [h.2.1] at hmem
  exact hmem

/-- The disc of a first move has positive radius. -/
theorem radius_pos (h : AddsKink D D' c r i a b s t) : 0 < r := by
  by_contra hr
  have ha : D i a ∈ Metric.closedBall c r :=
    (h.1.2.1.1 i a).2 (onArc_of_mem (left_mem_Icc.2 h.left_lt_right.le))
  have hb : D i b ∈ Metric.closedBall c r :=
    (h.1.2.1.1 i b).2 (onArc_of_mem (right_mem_Icc.2 h.left_lt_right.le))
  have hsub : Metric.closedBall c r ⊆ {c} := by
    intro x hx
    have : dist x c ≤ 0 := (Metric.mem_closedBall.1 hx).trans (not_lt.1 hr)
    exact dist_le_zero.1 this
  exact h.apply_left_ne_right ((hsub ha).trans (hsub hb).symm)

/-- The new crossing of a first move lies in the interior of the arc: its parameters are strictly
between the end points. -/
theorem mem_Ioo (h : AddsKink D D' c r i a b s t) : s ∈ Ioo a b ∧ t ∈ Ioo a b :=
  h.1.mem_Ioo_of_mem_arcSelfMeet h.2.1 h.mem_arcSelfMeet

/-- The new crossing of a first move lies in the open disc. -/
theorem apply_mem_ball (h : AddsKink D D' c r i a b s t) : D' i s ∈ Metric.ball c r :=
  (h.1.2.2.2 i s).2 (inArc_of_mem h.mem_Ioo.1)

/-- The new crossing of a first move is a crossing of the new diagram. -/
theorem apply_mem_crossings (h : AddsKink D D' c r i a b s t) : D' i s ∈ D'.crossings :=
  mem_crossings_of_mem_arcSelfMeet h.lt_add_two_pi h.mem_arcSelfMeet

/-- The old diagram of a first move has no crossing in the closed disc. -/
theorem notMem_crossings_of_mem_closedBall (h : AddsKink D D' c r i a b s t)
    {p : EuclideanSpace ℝ (Fin 2)} (hball : p ∈ Metric.closedBall c r) : p ∉ D.crossings :=
  h.1.2.1.notMem_crossings h.2.1 hball

/-- The new crossing of a first move is not a crossing of the old diagram. -/
theorem apply_notMem_crossings (h : AddsKink D D' c r i a b s t) : D' i s ∉ D.crossings :=
  h.notMem_crossings_of_mem_closedBall (Metric.ball_subset_closedBall h.apply_mem_ball)

/-- **A first move adds exactly one crossing**: the crossings of the new diagram are those of the
old one together with the crossing of the kink. -/
theorem crossings_eq (h : AddsKink D D' c r i a b s t) :
    D'.crossings = insert (D' i s) D.crossings := by
  rw [h.1.crossings_eq_union h.2.1, h.2.2, image_singleton, union_singleton]

/-- A first move raises the number of crossings by one. -/
theorem crossingNumber_eq (h : AddsKink D D' c r i a b s t) :
    D'.crossingNumber = D.crossingNumber + 1 := by
  unfold crossingNumber
  rw [h.crossings_eq, ncard_insert_of_notMem h.apply_notMem_crossings D.finite_crossings]

/-- A first move changes the writhe by the sign of the new crossing. -/
theorem writhe_eq (h : AddsKink D D' c r i a b s t) :
    D'.writhe = D.writhe + D'.localWrithe (D' i s) := by
  unfold writhe
  rw [h.crossings_eq, finsum_mem_insert _ h.apply_notMem_crossings D.finite_crossings, add_comm]
  congr 1
  exact finsum_mem_congr rfl fun p hp => h.1.localWrithe_eq_of_mem_crossings h.2.1 hp

/-- The sign of the new crossing of a first move: it is positive exactly if the branch through the
first parameter is the overcrossing and the tangent at the second parameter points to the left of
the tangent at the first, or the branch through the second parameter is the overcrossing and the
tangent at the second parameter points to the right of the tangent at the first. -/
theorem localWrithe_apply (h : AddsKink D D' c r i a b s t) : open Classical in
    D'.localWrithe (D' i s) =
      if (D'.IsOver i s ↔ 0 < planeDet (deriv (D' i) s) (deriv (D' i) t)) then 1 else -1 := by
  have hne : ¬ SameParam i i s t := fun hsame =>
    h.lt.ne (eq_of_sameParam_of_mem_Icc h.lt_add_two_pi (Ioo_subset_Icc_self h.mem_Ioo.1)
      (Ioo_subset_Icc_self h.mem_Ioo.2) hsame)
  have hd := D'.planeDet_deriv_ne_zero h.apply_eq hne
  by_cases ho : D'.IsOver i s
  · rw [D'.localWrithe_of_over h.apply_eq hne ho]
    simp only [ho, true_iff]
  · have ho' : D'.IsOver i t := not_not.1 fun hu => ho ((D'.isOver_xor h.apply_eq hne).2 hu)
    have hne' : ¬ SameParam i i t s := fun hsame => hne hsame.symm
    rw [h.apply_eq, D'.localWrithe_of_over h.apply_eq.symm hne' ho', planeDet_swap]
    simp only [ho, false_iff, not_lt, Left.neg_pos_iff]
    by_cases hpos : 0 < planeDet (deriv (D' i) s) (deriv (D' i) t)
    · rw [if_neg (not_lt.2 hpos.le), if_neg (not_le.2 hpos)]
    · have hneg : planeDet (deriv (D' i) s) (deriv (D' i) t) < 0 :=
        lt_of_le_of_ne (not_lt.1 hpos) hd
      rw [if_pos hneg, if_pos hneg.le]

end AddsKink

/-! ### The framed first move -/

namespace AddsTwoCurls

variable {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i : Fin n}
  {a b : ℝ} {p q : ℝ × ℝ}

/-- The arc of a framed first move is shorter than the circle. -/
theorem lt_add_two_pi (h : AddsTwoCurls D D' c r i a b p q) : b < a + 2 * Real.pi :=
  lt_add_two_pi_of_arcSelfMeet_eq_empty h.2.1

/-- The parameters of the first curl form a double point of the arc. -/
theorem fst_mem_arcSelfMeet (h : AddsTwoCurls D D' c r i a b p q) :
    p ∈ D'.arcSelfMeet i a b := by
  rw [h.2.2.1]
  exact mem_insert _ _

/-- The parameters of the second curl form a double point of the arc. -/
theorem snd_mem_arcSelfMeet (h : AddsTwoCurls D D' c r i a b p q) :
    q ∈ D'.arcSelfMeet i a b := by
  rw [h.2.2.1]
  exact mem_insert_of_mem _ (mem_singleton _)

/-- The four parameters of the two curls of a framed first move lie in the interior of the arc, in
their order: the first curl is closed before the second begins. -/
theorem parameters (h : AddsTwoCurls D D' c r i a b p q) :
    a < p.1 ∧ p.1 < p.2 ∧ p.2 < q.1 ∧ q.1 < q.2 ∧ q.2 < b :=
  ⟨(h.1.mem_Ioo_of_mem_arcSelfMeet h.2.1 h.fst_mem_arcSelfMeet).1.1,
    h.fst_mem_arcSelfMeet.2.2.1, h.2.2.2.1, h.snd_mem_arcSelfMeet.2.2.1,
    (h.1.mem_Ioo_of_mem_arcSelfMeet h.2.1 h.snd_mem_arcSelfMeet).2.2⟩

/-- The two new crossings of a framed first move are different points. -/
theorem apply_ne (h : AddsTwoCurls D D' c r i a b p q) : D' i p.1 ≠ D' i q.1 := by
  intro e
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.parameters
  have hmem : (p.1, q.1) ∈ D'.arcSelfMeet i a b :=
    ⟨h.fst_mem_arcSelfMeet.1, h.snd_mem_arcSelfMeet.1, h2.trans h3, e⟩
  rw [h.2.2.1] at hmem
  rcases hmem with hmem | hmem
  · have h6 : (p.1, q.1).2 = p.2 := congrArg Prod.snd hmem
    simp only at h6
    linarith
  · have h6 : (p.1, q.1).1 = q.1 := congrArg Prod.fst (mem_singleton_iff.1 hmem)
    simp only at h6
    linarith

/-- The new crossings of a framed first move are crossings of the new diagram. -/
theorem apply_mem_crossings (h : AddsTwoCurls D D' c r i a b p q) :
    D' i p.1 ∈ D'.crossings ∧ D' i q.1 ∈ D'.crossings :=
  ⟨mem_crossings_of_mem_arcSelfMeet h.lt_add_two_pi h.fst_mem_arcSelfMeet,
    mem_crossings_of_mem_arcSelfMeet h.lt_add_two_pi h.snd_mem_arcSelfMeet⟩

/-- The new crossings of a framed first move lie in the open disc. -/
theorem apply_mem_ball (h : AddsTwoCurls D D' c r i a b p q) :
    D' i p.1 ∈ Metric.ball c r ∧ D' i q.1 ∈ Metric.ball c r :=
  ⟨(h.1.2.2.2 i p.1).2
      (inArc_of_mem (h.1.mem_Ioo_of_mem_arcSelfMeet h.2.1 h.fst_mem_arcSelfMeet).1),
    (h.1.2.2.2 i q.1).2
      (inArc_of_mem (h.1.mem_Ioo_of_mem_arcSelfMeet h.2.1 h.snd_mem_arcSelfMeet).1)⟩

/-- The new crossings of a framed first move are not crossings of the old diagram. -/
theorem apply_notMem_crossings (h : AddsTwoCurls D D' c r i a b p q) :
    D' i p.1 ∉ D.crossings ∧ D' i q.1 ∉ D.crossings :=
  ⟨h.1.2.1.notMem_crossings h.2.1 (Metric.ball_subset_closedBall h.apply_mem_ball.1),
    h.1.2.1.notMem_crossings h.2.1 (Metric.ball_subset_closedBall h.apply_mem_ball.2)⟩

/-- **A framed first move adds exactly two crossings**: the crossings of the new diagram are those
of the old one together with the crossings of the two curls. -/
theorem crossings_eq (h : AddsTwoCurls D D' c r i a b p q) :
    D'.crossings = insert (D' i p.1) (insert (D' i q.1) D.crossings) := by
  rw [h.1.crossings_eq_union h.2.1, h.2.2.1, image_pair]
  ext x
  simp only [mem_union, mem_insert_iff, mem_singleton_iff]
  tauto

/-- A framed first move raises the number of crossings by two. -/
theorem crossingNumber_eq (h : AddsTwoCurls D D' c r i a b p q) :
    D'.crossingNumber = D.crossingNumber + 2 := by
  unfold crossingNumber
  rw [h.crossings_eq, ncard_insert_of_notMem _ (D.finite_crossings.insert _),
    ncard_insert_of_notMem h.apply_notMem_crossings.2 D.finite_crossings]
  rintro (e | e)
  · exact h.apply_ne e
  · exact h.apply_notMem_crossings.1 e

/-- **A framed first move keeps the writhe.** -/
theorem writhe_eq (h : AddsTwoCurls D D' c r i a b p q) : D'.writhe = D.writhe := by
  have hnot : D' i p.1 ∉ insert (D' i q.1) D.crossings := by
    rintro (e | e)
    · exact h.apply_ne e
    · exact h.apply_notMem_crossings.1 e
  unfold writhe
  rw [h.crossings_eq, finsum_mem_insert _ hnot (D.finite_crossings.insert _),
    finsum_mem_insert _ h.apply_notMem_crossings.2 D.finite_crossings, ← add_assoc,
    h.2.2.2.2.2, zero_add]
  exact finsum_mem_congr rfl fun x hx => h.1.localWrithe_eq_of_mem_crossings h.2.1 hx

end AddsTwoCurls

/-! ### Two kinks in a row -/

/-- Among the parameters of an arc `[a, b]` shorter than the circle, the points of the closed arc
`[a', b']` of the same circle, contained in `[a, b]`, are the parameters between `a'` and `b'`. -/
theorem onArc_iff_of_mem_Icc_of_subset {i : Fin n} {a b a' b' u : ℝ} (hab : b < a + 2 * Real.pi)
    (ha : a ≤ a') (hb : b' ≤ b) (hu : u ∈ Icc a b) : OnArc i a' b' i u ↔ u ∈ Icc a' b' := by
  refine ⟨fun h => ?_, onArc_of_mem⟩
  obtain ⟨v, hv, hsame⟩ := h.exists_sameParam
  have huv : u = v := eq_of_sameParam_of_mem_Icc hab hu ⟨ha.trans hv.1, hv.2.trans hb⟩ hsame
  rw [huv]
  exact hv

/-- Among the parameters of an arc `[a, b]` shorter than the circle, the points of the open arc
`(a', b')` of the same circle, contained in `[a, b]`, are the parameters strictly between `a'`
and `b'`. -/
theorem inArc_iff_of_mem_Icc_of_subset {i : Fin n} {a b a' b' u : ℝ} (hab : b < a + 2 * Real.pi)
    (ha : a ≤ a') (hb : b' ≤ b) (hu : u ∈ Icc a b) : InArc i a' b' i u ↔ u ∈ Ioo a' b' := by
  refine ⟨fun h => ?_, inArc_of_mem⟩
  obtain ⟨v, hv, hsame⟩ := h.exists_sameParam
  have huv : u = v := eq_of_sameParam_of_mem_Icc hab hu ⟨ha.trans hv.1.le, hv.2.le.trans hb⟩ hsame
  rw [huv]
  exact hv

namespace AddsKink

variable {D D' D'' : PlaneDiagram n} {c c' : EuclideanSpace ℝ (Fin 2)} {r r' : ℝ} {i : Fin n}
  {a b s t a' b' s' t' : ℝ}

/-- **Two kinks in a row make a framed first move.**  Let `D'` be the diagram `D` with a kink
added in a disc, and let `D''` be `D'` with a second kink added in a smaller disc, contained in
the open disc of the first, on the part of the arc that follows the loop of the first kink.  If
the two loops turn the same way and the branches passed first are the overcrossing at one of the
two crossings and the undercrossing at the other, then `D''` is `D` with two curls added in the
disc of the first kink, as in the framed first Reidemeister move. -/
theorem addsTwoCurls (h₁ : AddsKink D D' c r i a b s t)
    (h₂ : AddsKink D' D'' c' r' i a' b' s' t')
    (hball : Metric.closedBall c' r' ⊆ Metric.ball c r) (hta : t < a') (hbb : b' < b)
    (hturn : planeDet (deriv (D' i) s) (deriv (D' i) t) < 0 ↔
      planeDet (deriv (D'' i) s') (deriv (D'' i) t') < 0)
    (hover : D'.IsOver i s ↔ ¬ D''.IsOver i s') :
    AddsTwoCurls D D'' c r i a b (s, t) (s', t') := by
  have hab := h₁.lt_add_two_pi
  have hst := h₁.lt
  have hs := h₁.mem_Ioo.1
  have ht := h₁.mem_Ioo.2
  have hs' := h₂.mem_Ioo.1
  have ht' := h₂.mem_Ioo.2
  have haa' : a ≤ a' := (ht.1.trans hta).le
  have hb'b : b' ≤ b := hbb.le
  -- the arc of the second kink lies in the open arc of the first
  have hIn : ∀ j u, OnArc i a' b' j u → InArc i a b j u := by
    rintro j u ⟨rfl, k, hk⟩
    exact ⟨rfl, k, lt_of_lt_of_le (ht.1.trans hta) hk.1, lt_of_le_of_lt hk.2 hbb⟩
  -- parameters of the first arc and the arc of the second kink
  have hon : ∀ u ∈ Icc a b, OnArc i a' b' i u ↔ u ∈ Icc a' b' := fun u hu =>
    onArc_iff_of_mem_Icc_of_subset hab haa' hb'b hu
  have hin : ∀ u ∈ Icc a b, InArc i a' b' i u ↔ u ∈ Ioo a' b' := fun u hu =>
    inArc_iff_of_mem_Icc_of_subset hab haa' hb'b hu
  have hsI : s ∈ Icc a b := Ioo_subset_Icc_self hs
  have htI : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hs_off : ¬ OnArc i a' b' i s := fun h => by
    have := ((hon s hsI).1 h).1
    linarith
  have ht_off : ¬ OnArc i a' b' i t := fun h => by
    have := ((hon t htI).1 h).1
    linarith
  have hs_eq : D'' i s = D' i s := (h₂.1.1 i s fun h => hs_off h.onArc).1
  have ht_eq : D'' i t = D' i t := (h₂.1.1 i t fun h => ht_off h.onArc).1
  have hds : deriv (D'' i) s = deriv (D' i) s := h₂.1.deriv_eq hs_off
  have hdt : deriv (D'' i) t = deriv (D' i) t := h₂.1.deriv_eq ht_off
  refine ⟨⟨fun j u hu => ?_, h₁.1.2.1, fun j u => ?_, fun j u => ?_⟩, h₁.2.1, ?_, ?_, ?_, ?_⟩
  · -- outside the open arc the three diagrams agree
    have h2 := h₂.1.1 j u fun h => hu (hIn j u h.onArc)
    have h1 := h₁.1.1 j u hu
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  · -- the closed disc
    by_cases hO : InArc i a' b' j u
    · have hmem : D'' j u ∈ Metric.ball c r :=
        hball (Metric.ball_subset_closedBall ((h₂.1.2.2.2 j u).2 hO))
      exact ⟨fun _ => (hIn j u hO.onArc).onArc, fun _ => Metric.ball_subset_closedBall hmem⟩
    · rw [(h₂.1.1 j u hO).1]
      exact h₁.1.2.2.1 j u
  · -- the open disc
    by_cases hO : InArc i a' b' j u
    · have hmem : D'' j u ∈ Metric.ball c r :=
        hball (Metric.ball_subset_closedBall ((h₂.1.2.2.2 j u).2 hO))
      exact ⟨fun _ => hIn j u hO.onArc, fun _ => hmem⟩
    · rw [(h₂.1.1 j u hO).1]
      exact h₁.1.2.2.2 j u
  · -- the double points of the arc
    ext ⟨u, v⟩
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hu, hv, huv, heq⟩
      by_cases hu' : u ∈ Icc a' b'
      · by_cases hv' : v ∈ Icc a' b'
        · have hmem : (u, v) ∈ D''.arcSelfMeet i a' b' := ⟨hu', hv', huv, heq⟩
          rw [h₂.2.2] at hmem
          exact Or.inr (Prod.mk.injEq _ _ _ _ ▸ mem_singleton_iff.1 hmem)
        · exfalso
          have h1 : D'' i u ∈ Metric.closedBall c' r' := (h₂.1.2.2.1 i u).2 (onArc_of_mem hu')
          have h2 : D'' i v ∉ Metric.closedBall c' r' := fun h =>
            hv' ((hon v hv).1 ((h₂.1.2.2.1 i v).1 h))
          exact h2 (heq ▸ h1)
      · by_cases hv' : v ∈ Icc a' b'
        · exfalso
          have h1 : D'' i v ∈ Metric.closedBall c' r' := (h₂.1.2.2.1 i v).2 (onArc_of_mem hv')
          have h2 : D'' i u ∉ Metric.closedBall c' r' := fun h =>
            hu' ((hon u hu).1 ((h₂.1.2.2.1 i u).1 h))
          exact h2 (heq ▸ h1)
        · have hu'' : ¬ InArc i a' b' i u := fun h => hu' (Ioo_subset_Icc_self ((hin u hu).1 h))
          have hv'' : ¬ InArc i a' b' i v := fun h => hv' (Ioo_subset_Icc_self ((hin v hv).1 h))
          have heq' : D' i u = D' i v := by
            rw [← (h₂.1.1 i u hu'').1, ← (h₂.1.1 i v hv'').1]
            exact heq
          have hmem : (u, v) ∈ D'.arcSelfMeet i a b := ⟨hu, hv, huv, heq'⟩
          rw [h₁.2.2] at hmem
          exact Or.inl (Prod.mk.injEq _ _ _ _ ▸ mem_singleton_iff.1 hmem)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hsI, htI, hst, by rw [hs_eq, ht_eq]; exact h₁.apply_eq⟩
      · exact ⟨⟨haa'.trans hs'.1.le, hs'.2.le.trans hb'b⟩,
          ⟨haa'.trans ht'.1.le, ht'.2.le.trans hb'b⟩, h₂.lt, h₂.apply_eq⟩
  · -- the first curl comes before the second
    exact hta.trans hs'.1
  · -- the two loops turn the same way
    show planeDet (deriv (D'' i) s) (deriv (D'' i) t) < 0 ↔
      planeDet (deriv (D'' i) s') (deriv (D'' i) t') < 0
    rw [hds, hdt]
    exact hturn
  · -- the two crossings have opposite signs
    show D''.localWrithe (D'' i s) + D''.localWrithe (D'' i s') = 0
    have hout : D' i s ∉ Metric.closedBall c' r' := fun h => hs_off ((h₂.1.2.1.1 i s).1 h)
    have hne₁ : ¬ SameParam i i s t := fun hsame =>
      hst.ne (eq_of_sameParam_of_mem_Icc hab hsI htI hsame)
    have hne₂ : ¬ SameParam i i s' t' := fun hsame =>
      h₂.lt.ne (eq_of_sameParam_of_mem_Icc h₂.lt_add_two_pi (Ioo_subset_Icc_self hs')
        (Ioo_subset_Icc_self ht') hsame)
    have hd₁ := D'.planeDet_deriv_ne_zero h₁.apply_eq hne₁
    have hd₂ := D''.planeDet_deriv_ne_zero h₂.apply_eq hne₂
    rw [hs_eq, h₂.1.localWrithe_eq hout, h₁.localWrithe_apply, h₂.localWrithe_apply]
    have hpos : 0 < planeDet (deriv (D' i) s) (deriv (D' i) t) ↔
        0 < planeDet (deriv (D'' i) s') (deriv (D'' i) t') := by
      constructor
      · intro h
        by_contra h'
        exact absurd (hturn.2 (lt_of_le_of_ne (not_lt.1 h') hd₂)) (not_lt.2 h.le)
      · intro h
        by_contra h'
        exact absurd (hturn.1 (lt_of_le_of_ne (not_lt.1 h') hd₁)) (not_lt.2 h.le)
    by_cases hA : D'.IsOver i s <;> by_cases hP : 0 < planeDet (deriv (D' i) s) (deriv (D' i) t)
    · have hB : ¬ D''.IsOver i s' := hover.1 hA
      have hQ := hpos.1 hP
      simp [hA, hP, hB, hQ]
    · have hB : ¬ D''.IsOver i s' := hover.1 hA
      have hQ : ¬ 0 < planeDet (deriv (D'' i) s') (deriv (D'' i) t') := fun h => hP (hpos.2 h)
      simp [hA, hP, hB, hQ]
    · have hB : D''.IsOver i s' := not_not.1 fun h => hA (hover.2 h)
      have hQ := hpos.1 hP
      simp [hA, hP, hB, hQ]
    · have hB : D''.IsOver i s' := not_not.1 fun h => hA (hover.2 h)
      have hQ : ¬ 0 < planeDet (deriv (D'' i) s') (deriv (D'' i) t') := fun h => hP (hpos.2 h)
      simp [hA, hP, hB, hQ]

/-- **Two kinks in a row make a framed first move**, in terms of the oriented forms of the first
move: if `D'` is `D` with a kink of the form `(ccw, firstOver)` and `D''` is `D'` with a second
kink of the form `(ccw, !firstOver)`, added in a smaller disc inside the open disc of the first
kink, on the part of the arc that follows the loop of the first kink, then `D` and `D''` differ
by a framed first Reidemeister move. -/
theorem isFOmega1_of_addsKink {ccw firstOver : Bool} (h₁ : AddsKink D D' c r i a b s t)
    (hccw₁ : ccw = true ↔ planeDet (deriv (D' i) s) (deriv (D' i) t) < 0)
    (hfo₁ : firstOver = true ↔ D'.IsOver i s)
    (h₂ : AddsKink D' D'' c' r' i a' b' s' t')
    (hccw₂ : ccw = true ↔ planeDet (deriv (D'' i) s') (deriv (D'' i) t') < 0)
    (hfo₂ : (!firstOver) = true ↔ D''.IsOver i s')
    (hball : Metric.closedBall c' r' ⊆ Metric.ball c r) (hta : t < a') (hbb : b' < b) :
    D.IsFOmega1 D'' := by
  refine Or.inl ⟨c, r, i, a, b, (s, t), (s', t'),
    h₁.addsTwoCurls h₂ hball hta hbb (hccw₁.symm.trans hccw₂) ?_⟩
  rw [← hfo₁, ← hfo₂]
  cases firstOver <;> simp

end AddsKink

/-! ### A first move and a placed kink of the complementary form -/

section Placed

variable {D D' D'' : PlaneDiagram n} {c c' : EuclideanSpace ℝ (Fin 2)} {r r' : ℝ} {i : Fin n}
  {a b s t a' b' s' t' : ℝ}

/-- After a first move, the points of the arc that come after the new crossing are not crossings:
a parameter `l` between the second parameter of the crossing and the end of the arc is the only
point of the circles with its image. -/
theorem AddsKink.sameParam_of_apply_eq (h : AddsKink D D' c r i a b s t) {l : ℝ}
    (hl : l ∈ Ioo t b) {j : Fin n} {u : ℝ} (hu : D' i l = D' j u) : SameParam i j l u := by
  have hlab : l ∈ Ioo a b := ⟨h.mem_Ioo.2.1.trans hl.1, hl.2⟩
  have hmem : D' j u ∈ Metric.ball c r := hu ▸ (h.1.2.2.2 i l).2 (inArc_of_mem hlab)
  obtain ⟨v, hv, hsame⟩ := ((h.1.2.2.2 j u).1 hmem).exists_sameParam
  have hv' : D' i v = D' i l := ((D'.apply_eq_of_sameParam hsame).symm).trans hu.symm
  rcases lt_trichotomy l v with hlt | heq | hgt
  · have hmem' : (l, v) ∈ D'.arcSelfMeet i a b :=
      ⟨Ioo_subset_Icc_self hlab, Ioo_subset_Icc_self hv, hlt, hv'.symm⟩
    rw [h.2.2] at hmem'
    have e : l = s := congrArg Prod.fst hmem'
    exact absurd (h.lt.trans hl.1) (by rw [e]; exact lt_irrefl s)
  · rw [heq]
    exact hsame.symm
  · have hmem' : (v, l) ∈ D'.arcSelfMeet i a b :=
      ⟨Ioo_subset_Icc_self hv, Ioo_subset_Icc_self hlab, hgt, hv'⟩
    rw [h.2.2] at hmem'
    have e : l = t := congrArg Prod.snd hmem'
    exact absurd hl.1 (by rw [e]; exact lt_irrefl t)

/-- After a first move, the points of the arc that come after the new crossing lie in the open
disc of the move. -/
theorem AddsKink.apply_mem_ball_of_mem_Ioo (h : AddsKink D D' c r i a b s t) {l : ℝ}
    (hl : l ∈ Ioo t b) : D' i l ∈ Metric.ball c r :=
  (h.1.2.2.2 i l).2 (inArc_of_mem ⟨h.mem_Ioo.2.1.trans hl.1, hl.2⟩)

/-- **A first move followed by a small kink of the complementary form is a framed first move.**
Let `C τ E E'` be any relation between knot diagrams such that on every knot diagram `E`, at every
parameter `l` that is not a parameter of a crossing and for every `ρ > 0`, there is a diagram `E'`
with `C τ E E'` that is `E` with a kink of the oriented form `τ` added, inside the disc of radius
`ρ` about the point `E 0 l` and on the arc of the parameters between `l - ρ` and `l + ρ`.  If `D'`
is `D` with a kink of the oriented form `(ccw, fo)` added, then some diagram `D''` with
`C (ccw, !fo) D' D''` is obtained from `D` by one framed first move: the second kink is placed on
the arc of the first, after its crossing, with the same turning sense and the other branch
over. -/
theorem IsForwardMove.exists_isFOmega1_of_placed
    (C : Bool × Bool → PlaneDiagram 1 → PlaneDiagram 1 → Prop)
    (hK1 : ∀ (τ : Bool × Bool) (D : PlaneDiagram 1) (l : ℝ),
      (∀ t, D 0 t = D 0 l → ∃ k : ℤ, t - l = k * (2 * Real.pi)) → ∀ ρ > 0,
      ∃ (D' : PlaneDiagram 1) (c : EuclideanSpace ℝ (Fin 2)) (r a b s t : ℝ), C τ D D' ∧
        D.AddsKink D' c r 0 a b s t ∧
        (τ.1 = true ↔ planeDet (deriv (D' 0) s) (deriv (D' 0) t) < 0) ∧
        (τ.2 = true ↔ D'.IsOver 0 s) ∧
        Metric.closedBall c r ⊆ Metric.ball (D 0 l) ρ ∧ l - ρ < a ∧ b < l + ρ)
    {ccw fo : Bool} {D D' : PlaneDiagram 1} (h : D.IsForwardMove (.inl (ccw, fo)) D') :
    ∃ D'' : PlaneDiagram 1, C (ccw, !fo) D' D'' ∧ D.IsFOmega1 D'' := by
  obtain ⟨c, r, i, a, b, s, t, hk, hccw, hfo⟩ := h
  obtain rfl : i = 0 := Subsingleton.elim _ _
  have htb : t < b := hk.mem_Ioo.2.2
  have hlmem : (t + b) / 2 ∈ Ioo t b := ⟨by linarith, by linarith⟩
  have hmem := hk.apply_mem_ball_of_mem_Ioo hlmem
  have hd : 0 < r - dist (D' 0 ((t + b) / 2)) c := sub_pos.2 (Metric.mem_ball.1 hmem)
  have hρ0 : 0 < min ((t + b) / 2 - t) (min (b - (t + b) / 2) (r - dist (D' 0 ((t + b) / 2)) c)) :=
    lt_min (by linarith) (lt_min (by linarith) hd)
  have hplace : ∀ u, D' 0 u = D' 0 ((t + b) / 2) → ∃ k : ℤ, u - (t + b) / 2 = k * (2 * Real.pi) :=
    fun u hu => (hk.sameParam_of_apply_eq hlmem hu.symm).symm.2
  obtain ⟨D'', c₂, r₂, a₂, b₂, s₂, t₂, hC, hk₂, hccw₂, hfo₂, hsub₂, ha₂, hb₂⟩ :=
    hK1 (ccw, !fo) D' ((t + b) / 2) hplace _ hρ0
  have h1 : min ((t + b) / 2 - t) (min (b - (t + b) / 2) (r - dist (D' 0 ((t + b) / 2)) c)) ≤
      (t + b) / 2 - t := min_le_left _ _
  have h2 : min ((t + b) / 2 - t) (min (b - (t + b) / 2) (r - dist (D' 0 ((t + b) / 2)) c)) ≤
      b - (t + b) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : min ((t + b) / 2 - t) (min (b - (t + b) / 2) (r - dist (D' 0 ((t + b) / 2)) c)) ≤
      r - dist (D' 0 ((t + b) / 2)) c := (min_le_right _ _).trans (min_le_right _ _)
  have hball : Metric.closedBall c₂ r₂ ⊆ Metric.ball c r :=
    hsub₂.trans (Metric.ball_subset_ball' (by linarith))
  exact ⟨D'', hC, hk.isFOmega1_of_addsKink hccw hfo hk₂ hccw₂ hfo₂ hball (by linarith)
    (by linarith)⟩

end Placed

/-! ### The second move -/

/-- Among the parameters between `a` and `b`, the points of the open arc `(a, b)` of a circle are
those strictly between `a` and `b`, if the arc is shorter than the circle. -/
theorem inArc_iff_of_mem_Icc {i : Fin n} {a b u : ℝ} (hab : b < a + 2 * Real.pi)
    (hu : u ∈ Icc a b) : InArc i a b i u ↔ u ∈ Ioo a b := by
  refine ⟨fun h => ?_, inArc_of_mem⟩
  rcases eq_or_lt_of_le hu.1 with e | e
  · subst e
    exact absurd h (not_inArc_left hab)
  · rcases eq_or_lt_of_le hu.2 with e' | e'
    · subst e'
      exact absurd h (not_inArc_right hab)
    · exact ⟨e, e'⟩

/-- A crossing, in the closed disc, of a diagram that meets the disc in two arcs is a double point
of one of the arcs or a point where the two arcs meet. -/
theorem MeetsDisc.exists_mem_arcMeet {E : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {i j : Fin n} {a b a' b' : ℝ}
    (hE : E.MeetsDisc c r (fun k u => OnArc i a b k u ∨ OnArc j a' b' k u)
      (fun k u => InArc i a b k u ∨ InArc j a' b' k u))
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ E.crossings) (hball : p ∈ Metric.closedBall c r) :
    (∃ q ∈ E.arcSelfMeet i a b, E i q.1 = p) ∨ (∃ q ∈ E.arcSelfMeet j a' b', E j q.1 = p) ∨
      ∃ q ∈ E.arcMeet i a b j a' b', E i q.1 = p := by
  obtain ⟨l, l', u, v, hu, hv, hne, hCu, hCv⟩ := hE.exists_of_mem_crossings hp hball
  rcases hCu with hCu | hCu <;> rcases hCv with hCv | hCv
  · exact Or.inl (E.exists_mem_arcSelfMeet_of_onArc hCu hCv hne hu hv)
  · exact Or.inr (Or.inr (E.exists_mem_arcMeet_of_onArc hCu hCv hu hv))
  · exact Or.inr (Or.inr (E.exists_mem_arcMeet_of_onArc hCv hCu hv hu))
  · exact Or.inr (Or.inl (E.exists_mem_arcSelfMeet_of_onArc hCu hCv hne hu hv))

namespace AddsBigon

variable {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j : Fin n}
  {a b a' b' : ℝ} {p q : ℝ × ℝ}

/-- The upper arc of a second move is shorter than the circle. -/
theorem lt_add_two_pi (h : AddsBigon D D' c r i j a b a' b' p q) : b < a + 2 * Real.pi :=
  lt_add_two_pi_of_arcSelfMeet_eq_empty h.2.1

/-- The lower arc of a second move is shorter than the circle. -/
theorem lt_add_two_pi' (h : AddsBigon D D' c r i j a b a' b' p q) : b' < a' + 2 * Real.pi :=
  lt_add_two_pi_of_arcSelfMeet_eq_empty h.2.2.1

/-- The two arcs of a second move have no point of the circles in common: they are arcs of
different circles, or disjoint arcs of one circle. -/
theorem not_sameParam (h : AddsBigon D D' c r i j a b a' b' p q) {u v : ℝ} (hu : u ∈ Icc a b)
    (hv : v ∈ Icc a' b') : ¬ SameParam i j u v := by
  intro hs
  have hmem : (u, v) ∈ D.arcMeet i a b j a' b' := ⟨hu, hv, D.apply_eq_of_sameParam hs⟩
  rw [h.2.2.2.1] at hmem
  exact hmem

/-- The first pair of parameters of a second move is a meeting point of the two new arcs. -/
theorem fst_mem_arcMeet (h : AddsBigon D D' c r i j a b a' b' p q) :
    p ∈ D'.arcMeet i a b j a' b' := by
  rw [h.2.2.2.2.2.2.1]
  exact mem_insert _ _

/-- The second pair of parameters of a second move is a meeting point of the two new arcs. -/
theorem snd_mem_arcMeet (h : AddsBigon D D' c r i j a b a' b' p q) :
    q ∈ D'.arcMeet i a b j a' b' := by
  rw [h.2.2.2.2.2.2.1]
  exact mem_insert_of_mem _ (mem_singleton _)

/-- Along the upper arc, the first new crossing comes before the second. -/
theorem fst_lt (h : AddsBigon D D' c r i j a b a' b' p q) : p.1 < q.1 := h.2.2.2.2.2.2.2.1

/-- A meeting point of the two new arcs of a second move is interior to one of the arcs. -/
theorem mem_Ioo_or_mem_Ioo (h : AddsBigon D D' c r i j a b a' b' p q) {x : ℝ × ℝ}
    (hx : x ∈ D'.arcMeet i a b j a' b') : x.1 ∈ Ioo a b ∨ x.2 ∈ Ioo a' b' := by
  by_contra hcon
  rw [not_or] at hcon
  have h1 : ¬ (InArc i a b i x.1 ∨ InArc j a' b' i x.1) := by
    rintro (h1 | ⟨hij, k, hk⟩)
    · exact hcon.1 ((inArc_iff_of_mem_Icc h.lt_add_two_pi hx.1).1 h1)
    · exact h.not_sameParam hx.1 (Ioo_subset_Icc_self hk) ⟨hij, -k, by push_cast; ring⟩
  have h2 : ¬ (InArc i a b j x.2 ∨ InArc j a' b' j x.2) := by
    rintro (⟨hji, k, hk⟩ | h2)
    · exact h.not_sameParam (Ioo_subset_Icc_self hk) hx.2.1 ⟨hji.symm, k, by ring⟩
    · exact hcon.2 ((inArc_iff_of_mem_Icc h.lt_add_two_pi' hx.2.1).1 h2)
  have hmem : x ∈ D.arcMeet i a b j a' b' :=
    ⟨hx.1, hx.2.1, by rw [← (h.1.1 i x.1 h1).1, ← (h.1.1 j x.2 h2).1]; exact hx.2.2⟩
  rw [h.2.2.2.1] at hmem
  exact hmem

/-- A meeting point of the two new arcs of a second move lies in the open disc. -/
theorem apply_mem_ball (h : AddsBigon D D' c r i j a b a' b' p q) {x : ℝ × ℝ}
    (hx : x ∈ D'.arcMeet i a b j a' b') : D' i x.1 ∈ Metric.ball c r := by
  rcases h.mem_Ioo_or_mem_Ioo hx with h1 | h1
  · exact (h.1.2.2.2 i x.1).2 (Or.inl (inArc_of_mem h1))
  · rw [hx.2.2]
    exact (h.1.2.2.2 j x.2).2 (Or.inr (inArc_of_mem h1))

/-- The disc of a second move has positive radius. -/
theorem radius_pos (h : AddsBigon D D' c r i j a b a' b' p q) : 0 < r :=
  Metric.pos_of_mem_ball (h.apply_mem_ball h.fst_mem_arcMeet)

/-- A meeting point of the two new arcs of a second move is a crossing of the new diagram. -/
theorem apply_mem_crossings (h : AddsBigon D D' c r i j a b a' b' p q) {x : ℝ × ℝ}
    (hx : x ∈ D'.arcMeet i a b j a' b') : D' i x.1 ∈ D'.crossings :=
  D'.mem_crossings hx.2.2 (h.not_sameParam hx.1 hx.2.1)

/-- The old diagram of a second move has no crossing in the closed disc. -/
theorem notMem_crossings_of_mem_closedBall (h : AddsBigon D D' c r i j a b a' b' p q)
    {x : EuclideanSpace ℝ (Fin 2)} (hball : x ∈ Metric.closedBall c r) : x ∉ D.crossings := by
  intro hx
  rcases h.1.2.1.exists_mem_arcMeet hx hball with ⟨y, hy, -⟩ | ⟨y, hy, -⟩ | ⟨y, hy, -⟩
  · rw [h.2.1] at hy
    exact hy
  · rw [h.2.2.1] at hy
    exact hy
  · rw [h.2.2.2.1] at hy
    exact hy

/-- The two new crossings of a second move are different points. -/
theorem apply_ne (h : AddsBigon D D' c r i j a b a' b' p q) : D' i p.1 ≠ D' i q.1 := by
  intro e
  have hmem : (p.1, q.1) ∈ D'.arcSelfMeet i a b :=
    ⟨h.fst_mem_arcMeet.1, h.snd_mem_arcMeet.1, h.fst_lt, e⟩
  rw [h.2.2.2.2.1] at hmem
  exact hmem

/-- The lower arc passes the two new crossings of a second move at different parameters. -/
theorem snd_ne (h : AddsBigon D D' c r i j a b a' b' p q) : p.2 ≠ q.2 := by
  intro e
  exact h.apply_ne (by rw [h.fst_mem_arcMeet.2.2, h.snd_mem_arcMeet.2.2, e])

/-- The new crossings of a second move are not crossings of the old diagram. -/
theorem apply_notMem_crossings (h : AddsBigon D D' c r i j a b a' b' p q) {x : ℝ × ℝ}
    (hx : x ∈ D'.arcMeet i a b j a' b') : D' i x.1 ∉ D.crossings :=
  h.notMem_crossings_of_mem_closedBall (Metric.ball_subset_closedBall (h.apply_mem_ball hx))

/-- **A second move adds exactly two crossings**: the crossings of the new diagram are those of
the old one together with the two points where the upper arc passes over the lower arc. -/
theorem crossings_eq (h : AddsBigon D D' c r i j a b a' b' p q) :
    D'.crossings = insert (D' i p.1) (insert (D' i q.1) D.crossings) := by
  ext x
  by_cases hball : x ∈ Metric.ball c r
  · constructor
    · intro hx
      rcases h.1.2.2.exists_mem_arcMeet hx (Metric.ball_subset_closedBall hball) with
        ⟨y, hy, -⟩ | ⟨y, hy, -⟩ | ⟨y, hy, rfl⟩
      · rw [h.2.2.2.2.1] at hy
        exact absurd hy (notMem_empty _)
      · rw [h.2.2.2.2.2.1] at hy
        exact absurd hy (notMem_empty _)
      · rw [h.2.2.2.2.2.2.1] at hy
        rcases hy with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | hx)
      · exact h.apply_mem_crossings h.fst_mem_arcMeet
      · exact h.apply_mem_crossings h.snd_mem_arcMeet
      · exact absurd hx
          (h.notMem_crossings_of_mem_closedBall (Metric.ball_subset_closedBall hball))
  · rw [h.1.mem_crossings_iff hball]
    constructor
    · exact fun hx => Or.inr (Or.inr hx)
    · rintro (rfl | rfl | hx)
      · exact absurd (h.apply_mem_ball h.fst_mem_arcMeet) hball
      · exact absurd (h.apply_mem_ball h.snd_mem_arcMeet) hball
      · exact hx

/-- A second move raises the number of crossings by two. -/
theorem crossingNumber_eq (h : AddsBigon D D' c r i j a b a' b' p q) :
    D'.crossingNumber = D.crossingNumber + 2 := by
  unfold crossingNumber
  rw [h.crossings_eq, ncard_insert_of_notMem _ (D.finite_crossings.insert _),
    ncard_insert_of_notMem (h.apply_notMem_crossings h.snd_mem_arcMeet) D.finite_crossings]
  rintro (e | e)
  · exact h.apply_ne e
  · exact h.apply_notMem_crossings h.fst_mem_arcMeet e

/-- At the two new crossings of a second move the lower arc is not the overcrossing. -/
theorem not_isOver_snd (h : AddsBigon D D' c r i j a b a' b' p q) :
    ¬ D'.IsOver j p.2 ∧ ¬ D'.IsOver j q.2 :=
  ⟨(D'.isOver_xor h.fst_mem_arcMeet.2.2
      (h.not_sameParam h.fst_mem_arcMeet.1 h.fst_mem_arcMeet.2.1)).1 h.2.2.2.2.2.2.2.2.1,
    (D'.isOver_xor h.snd_mem_arcMeet.2.2
      (h.not_sameParam h.snd_mem_arcMeet.1 h.snd_mem_arcMeet.2.1)).1 h.2.2.2.2.2.2.2.2.2⟩

/-- A second move changes the writhe by the sum of the signs of the two new crossings. -/
theorem writhe_eq (h : AddsBigon D D' c r i j a b a' b' p q) :
    D'.writhe = D.writhe + (D'.localWrithe (D' i p.1) + D'.localWrithe (D' i q.1)) := by
  have hnot : D' i p.1 ∉ insert (D' i q.1) D.crossings := by
    rintro (e | e)
    · exact h.apply_ne e
    · exact h.apply_notMem_crossings h.fst_mem_arcMeet e
  unfold writhe
  rw [h.crossings_eq, finsum_mem_insert _ hnot (D.finite_crossings.insert _),
    finsum_mem_insert _ (h.apply_notMem_crossings h.snd_mem_arcMeet) D.finite_crossings,
    ← add_assoc, add_comm]
  congr 1
  exact finsum_mem_congr rfl fun x hx =>
    h.1.localWrithe_eq fun hball => h.notMem_crossings_of_mem_closedBall hball hx

end AddsBigon

/-! ### The third move -/

section Triangle

variable {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j k : Fin n}
  {a b a' b' a'' b'' : ℝ} {x y z x' y' z' : ℝ × ℝ}

namespace IsTriangle

/-- The crossing of the top and the middle arc of a triangle is a meeting point of these arcs. -/
theorem mem_top_middle (h : D.IsTriangle c r i j k a b a' b' a'' b'' x y z) :
    x ∈ D.arcMeet i a b j a' b' := by
  rw [h.2.2.2.2.1]
  exact mem_singleton _

/-- The crossing of the top and the bottom arc of a triangle is a meeting point of these arcs. -/
theorem mem_top_bottom (h : D.IsTriangle c r i j k a b a' b' a'' b'' x y z) :
    y ∈ D.arcMeet i a b k a'' b'' := by
  rw [h.2.2.2.2.2.1]
  exact mem_singleton _

/-- The crossing of the middle and the bottom arc of a triangle is a meeting point of these
arcs. -/
theorem mem_middle_bottom (h : D.IsTriangle c r i j k a b a' b' a'' b'' x y z) :
    z ∈ D.arcMeet j a' b' k a'' b'' := by
  rw [h.2.2.2.2.2.2.1]
  exact mem_singleton _

/-- A crossing in the closed disc of a triangle is one of the three crossings of the triangle. -/
theorem eq_of_mem_crossings (h : D.IsTriangle c r i j k a b a' b' a'' b'' x y z)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ D.crossings) (hball : p ∈ Metric.closedBall c r) :
    p = D i x.1 ∨ p = D i y.1 ∨ p = D j z.1 := by
  obtain ⟨l, l', u, v, hu, hv, hne, hCu, hCv⟩ := h.1.exists_of_mem_crossings hp hball
  have hself : ∀ {m : Fin n} {α β : ℝ}, D.arcSelfMeet m α β = ∅ → OnArc m α β l u →
      OnArc m α β l' v → False := by
    intro m α β h0 h1 h2
    obtain ⟨w, hw, -⟩ := D.exists_mem_arcSelfMeet_of_onArc h1 h2 hne hu hv
    rw [h0] at hw
    exact hw
  have hx : ∀ {l l' : Fin n} {u v : ℝ}, D l u = p → D l' v = p → OnArc i a b l u →
      OnArc j a' b' l' v → p = D i x.1 := by
    intro l l' u v hu hv h1 h2
    obtain ⟨w, hw, hwp⟩ := D.exists_mem_arcMeet_of_onArc h1 h2 hu hv
    rw [h.2.2.2.2.1, mem_singleton_iff] at hw
    rw [← hwp, hw]
  have hy : ∀ {l l' : Fin n} {u v : ℝ}, D l u = p → D l' v = p → OnArc i a b l u →
      OnArc k a'' b'' l' v → p = D i y.1 := by
    intro l l' u v hu hv h1 h2
    obtain ⟨w, hw, hwp⟩ := D.exists_mem_arcMeet_of_onArc h1 h2 hu hv
    rw [h.2.2.2.2.2.1, mem_singleton_iff] at hw
    rw [← hwp, hw]
  have hz : ∀ {l l' : Fin n} {u v : ℝ}, D l u = p → D l' v = p → OnArc j a' b' l u →
      OnArc k a'' b'' l' v → p = D j z.1 := by
    intro l l' u v hu hv h1 h2
    obtain ⟨w, hw, hwp⟩ := D.exists_mem_arcMeet_of_onArc h1 h2 hu hv
    rw [h.2.2.2.2.2.2.1, mem_singleton_iff] at hw
    rw [← hwp, hw]
  rcases hCu with hCu | hCu | hCu <;> rcases hCv with hCv | hCv | hCv
  · exact (hself h.2.1 hCu hCv).elim
  · exact Or.inl (hx hu hv hCu hCv)
  · exact Or.inr (Or.inl (hy hu hv hCu hCv))
  · exact Or.inl (hx hv hu hCv hCu)
  · exact (hself h.2.2.1 hCu hCv).elim
  · exact Or.inr (Or.inr (hz hu hv hCu hCv))
  · exact Or.inr (Or.inl (hy hv hu hCv hCu))
  · exact Or.inr (Or.inr (hz hv hu hCv hCu))
  · exact (hself h.2.2.2.1 hCu hCv).elim

end IsTriangle

namespace SlidesTriangle

/-- The two diagrams of a third move are different. -/
theorem ne (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') : D ≠ D' := by
  rintro rfl
  have hx : x = x' := singleton_injective (h.2.1.2.2.2.2.1.symm.trans h.2.2.1.2.2.2.2.1)
  have hy : y = y' := singleton_injective (h.2.1.2.2.2.2.2.1.symm.trans h.2.2.1.2.2.2.2.2.1)
  subst hx hy
  rcases h.2.2.2.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> exact lt_asymm e1 e2

/-- The two diagrams of a third move differ only inside the disc of the move. -/
theorem changedInDisc (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    ChangedInDisc D D' c r
      (fun l u => OnArc i a b l u ∨ OnArc j a' b' l u ∨ OnArc k a'' b'' l u)
      (fun l u => InArc i a b l u ∨ InArc j a' b' l u ∨ InArc k a'' b'' l u) :=
  ⟨fun l u hO => h.1 l u (fun e => hO (Or.inl e)) (fun e => hO (Or.inr (Or.inl e)))
    (fun e => hO (Or.inr (Or.inr e))), h.2.1.1, h.2.2.1.1⟩

/-- Along the top arc of a third move, the two crossings are passed at different parameters. -/
theorem top_ne (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    x.1 ≠ y.1 := by
  rcases h.2.2.2.1 with ⟨e, -⟩ | ⟨e, -⟩
  · exact e.ne
  · exact e.ne'

/-- Along the middle arc of a third move, the two crossings are passed at different
parameters. -/
theorem middle_ne (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    x.2 ≠ z.1 := by
  rcases h.2.2.2.2.1 with ⟨e, -⟩ | ⟨e, -⟩
  · exact e.ne
  · exact e.ne'

/-- Along the bottom arc of a third move, the two crossings are passed at different
parameters. -/
theorem bottom_ne (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    y.2 ≠ z.2 := by
  rcases h.2.2.2.2.2 with ⟨e, -⟩ | ⟨e, -⟩
  · exact e.ne
  · exact e.ne'

/-- Two different parameters of an arc without double points have different images. -/
theorem apply_ne_of_arcSelfMeet_eq_empty {E : PlaneDiagram n} {m : Fin n} {α β u v : ℝ}
    (h0 : E.arcSelfMeet m α β = ∅) (hu : u ∈ Icc α β) (hv : v ∈ Icc α β) (hne : u ≠ v) :
    E m u ≠ E m v := by
  intro e
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hmem : (u, v) ∈ E.arcSelfMeet m α β := ⟨hu, hv, hlt, e⟩
    rw [h0] at hmem
    exact hmem
  · have hmem : (v, u) ∈ E.arcSelfMeet m α β := ⟨hv, hu, hlt, e.symm⟩
    rw [h0] at hmem
    exact hmem

/-- The crossings of the top arc of a third move with the two other arcs are different points. -/
theorem apply_top_ne (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    D i x.1 ≠ D i y.1 :=
  apply_ne_of_arcSelfMeet_eq_empty h.2.1.2.1 h.2.1.mem_top_middle.1 h.2.1.mem_top_bottom.1
    h.top_ne

/-- The crossings of the middle arc of a third move with the two other arcs are different
points. -/
theorem apply_middle_ne (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    D i x.1 ≠ D j z.1 := by
  rw [h.2.1.mem_top_middle.2.2]
  exact apply_ne_of_arcSelfMeet_eq_empty h.2.1.2.2.1 h.2.1.mem_top_middle.2.1
    h.2.1.mem_middle_bottom.1 h.middle_ne

/-- The crossings of the bottom arc of a third move with the two other arcs are different
points. -/
theorem apply_bottom_ne (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    D i y.1 ≠ D j z.1 := by
  rw [h.2.1.mem_top_bottom.2.2, h.2.1.mem_middle_bottom.2.2]
  exact apply_ne_of_arcSelfMeet_eq_empty h.2.1.2.2.2.1 h.2.1.mem_top_bottom.2.1
    h.2.1.mem_middle_bottom.2.1 h.bottom_ne

/-- A meeting point of two arcs of the first diagram of a third move that is not in the open disc
is a meeting point of the same arcs of the second diagram. -/
theorem mem_arcMeet_of_notMem_ball
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') {l m : Fin n}
    {α β α' β' : ℝ} {w : ℝ × ℝ} (hw : w ∈ D.arcMeet l α β m α' β')
    (hball : D l w.1 ∉ Metric.ball c r) : w ∈ D'.arcMeet l α β m α' β' := by
  have h1 : D' l w.1 = D l w.1 :=
    (h.changedInDisc.1 l w.1 fun hO => hball ((h.2.1.1.2 l w.1).2 hO)).1
  have h2 : D' m w.2 = D m w.2 :=
    (h.changedInDisc.1 m w.2 fun hO => hball (hw.2.2 ▸ (h.2.1.1.2 m w.2).2 hO)).1
  exact ⟨hw.1, hw.2.1, by rw [h1, h2]; exact hw.2.2⟩

/-- The top arc of a third move is shorter than the circle. -/
theorem top_lt_add_two_pi (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    b < a + 2 * Real.pi :=
  lt_add_two_pi_of_arcSelfMeet_eq_empty h.2.1.2.1

/-- The middle arc of a third move is shorter than the circle. -/
theorem middle_lt_add_two_pi
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    b' < a' + 2 * Real.pi :=
  lt_add_two_pi_of_arcSelfMeet_eq_empty h.2.1.2.2.1

/-- The crossing of the top and the middle arc of a third move lies in the open disc. -/
theorem apply_top_middle_mem_ball
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    D i x.1 ∈ Metric.ball c r := by
  by_contra hball
  have hmem := h.mem_arcMeet_of_notMem_ball h.2.1.mem_top_middle hball
  rw [h.2.2.1.2.2.2.2.1, mem_singleton_iff] at hmem
  have hx := h.2.1.mem_top_middle.1
  have hy := h.2.1.mem_top_bottom.1
  have hy' := h.2.2.1.mem_top_bottom.1
  have hends : x.1 = a ∨ x.1 = b := by
    by_contra hcon
    rw [not_or] at hcon
    exact hball ((h.2.1.1.2 i x.1).2 (Or.inl (inArc_of_mem
      ⟨lt_of_le_of_ne hx.1 (Ne.symm hcon.1), lt_of_le_of_ne hx.2 hcon.2⟩)))
  rw [← hmem] at h
  rcases h.2.2.2.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hends with e | e <;>
    linarith [hx.1, hx.2, hy.1, hy.2, hy'.1, hy'.2]

/-- The crossing of the top and the bottom arc of a third move lies in the open disc. -/
theorem apply_top_bottom_mem_ball
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    D i y.1 ∈ Metric.ball c r := by
  by_contra hball
  have hmem := h.mem_arcMeet_of_notMem_ball h.2.1.mem_top_bottom hball
  rw [h.2.2.1.2.2.2.2.2.1, mem_singleton_iff] at hmem
  have hx := h.2.1.mem_top_middle.1
  have hy := h.2.1.mem_top_bottom.1
  have hx' := h.2.2.1.mem_top_middle.1
  have hends : y.1 = a ∨ y.1 = b := by
    by_contra hcon
    rw [not_or] at hcon
    exact hball ((h.2.1.1.2 i y.1).2 (Or.inl (inArc_of_mem
      ⟨lt_of_le_of_ne hy.1 (Ne.symm hcon.1), lt_of_le_of_ne hy.2 hcon.2⟩)))
  rw [← hmem] at h
  rcases h.2.2.2.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hends with e | e <;>
    linarith [hx.1, hx.2, hy.1, hy.2, hx'.1, hx'.2]

/-- The crossing of the middle and the bottom arc of a third move lies in the open disc. -/
theorem apply_middle_bottom_mem_ball
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    D j z.1 ∈ Metric.ball c r := by
  by_contra hball
  have hmem := h.mem_arcMeet_of_notMem_ball h.2.1.mem_middle_bottom hball
  rw [h.2.2.1.2.2.2.2.2.2.1, mem_singleton_iff] at hmem
  have hx := h.2.1.mem_top_middle.2.1
  have hz := h.2.1.mem_middle_bottom.1
  have hx' := h.2.2.1.mem_top_middle.2.1
  have hends : z.1 = a' ∨ z.1 = b' := by
    by_contra hcon
    rw [not_or] at hcon
    exact hball ((h.2.1.1.2 j z.1).2 (Or.inr (Or.inl (inArc_of_mem
      ⟨lt_of_le_of_ne hz.1 (Ne.symm hcon.1), lt_of_le_of_ne hz.2 hcon.2⟩))))
  rw [← hmem] at h
  rcases h.2.2.2.2.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases hends with e | e <;>
    linarith [hx.1, hx.2, hz.1, hz.2, hx'.1, hx'.2]

/-- The disc of a third move has positive radius. -/
theorem radius_pos (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') : 0 < r :=
  Metric.pos_of_mem_ball h.apply_top_middle_mem_ball

/-- At the crossing of the top and the middle arc of a third move, the two arcs pass through
different points of the circles. -/
theorem not_sameParam_top_middle
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    ¬ SameParam i j x.1 x.2 := by
  intro hs
  have hx := h.2.1.mem_top_middle
  obtain ⟨l, w, hlw, hne⟩ := D.isOver_crossing h.2.1.2.2.2.2.2.2.2.1
  have hC := (h.2.1.1.1 l w).1
    (hlw ▸ Metric.ball_subset_closedBall h.apply_top_middle_mem_ball)
  rcases hC with hC | hC | hC
  · obtain ⟨q, hq, -⟩ := D.exists_mem_arcSelfMeet_of_onArc (onArc_of_mem hx.1) hC hne rfl
      hlw.symm
    rw [h.2.1.2.1] at hq
    exact hq
  · obtain ⟨q, hq, -⟩ := D.exists_mem_arcSelfMeet_of_onArc (onArc_of_mem hx.2.1) hC
      (fun e => hne (hs.trans e)) hx.2.2.symm hlw.symm
    rw [h.2.1.2.2.1] at hq
    exact hq
  · obtain ⟨q, hq, hqp⟩ := D.exists_mem_arcMeet_of_onArc (onArc_of_mem hx.1) hC rfl hlw.symm
    rw [h.2.1.2.2.2.2.2.1, mem_singleton_iff] at hq
    exact h.apply_top_ne (by rw [← hqp, hq])

/-- At the crossing of the top and the bottom arc of a third move, the two arcs pass through
different points of the circles. -/
theorem not_sameParam_top_bottom
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    ¬ SameParam i k y.1 y.2 := by
  intro hs
  have hy := h.2.1.mem_top_bottom
  obtain ⟨l, w, hlw, hne⟩ := D.isOver_crossing h.2.1.2.2.2.2.2.2.2.2.1
  have hC := (h.2.1.1.1 l w).1
    (hlw ▸ Metric.ball_subset_closedBall h.apply_top_bottom_mem_ball)
  rcases hC with hC | hC | hC
  · obtain ⟨q, hq, -⟩ := D.exists_mem_arcSelfMeet_of_onArc (onArc_of_mem hy.1) hC hne rfl
      hlw.symm
    rw [h.2.1.2.1] at hq
    exact hq
  · obtain ⟨q, hq, hqp⟩ := D.exists_mem_arcMeet_of_onArc (onArc_of_mem hy.1) hC rfl hlw.symm
    rw [h.2.1.2.2.2.2.1, mem_singleton_iff] at hq
    exact h.apply_top_ne (by rw [← hqp, hq])
  · obtain ⟨q, hq, -⟩ := D.exists_mem_arcSelfMeet_of_onArc (onArc_of_mem hy.2.1) hC
      (fun e => hne (hs.trans e)) hy.2.2.symm hlw.symm
    rw [h.2.1.2.2.2.1] at hq
    exact hq

/-- At the crossing of the middle and the bottom arc of a third move, the two arcs pass through
different points of the circles. -/
theorem not_sameParam_middle_bottom
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    ¬ SameParam j k z.1 z.2 := by
  intro hs
  have hz := h.2.1.mem_middle_bottom
  obtain ⟨l, w, hlw, hne⟩ := D.isOver_crossing h.2.1.2.2.2.2.2.2.2.2.2
  have hC := (h.2.1.1.1 l w).1
    (hlw ▸ Metric.ball_subset_closedBall h.apply_middle_bottom_mem_ball)
  rcases hC with hC | hC | hC
  · obtain ⟨q, hq, hqp⟩ := D.exists_mem_arcMeet_of_onArc hC (onArc_of_mem hz.1) hlw.symm rfl
    rw [h.2.1.2.2.2.2.1, mem_singleton_iff] at hq
    exact h.apply_middle_ne (by rw [← hqp, hq])
  · obtain ⟨q, hq, -⟩ := D.exists_mem_arcSelfMeet_of_onArc (onArc_of_mem hz.1) hC hne rfl
      hlw.symm
    rw [h.2.1.2.2.1] at hq
    exact hq
  · obtain ⟨q, hq, -⟩ := D.exists_mem_arcSelfMeet_of_onArc (onArc_of_mem hz.2.1) hC
      (fun e => hne (hs.trans e)) hz.2.2.symm hlw.symm
    rw [h.2.1.2.2.2.1] at hq
    exact hq

/-- **The crossings in the disc of a third move** are the three crossings of the triangle. -/
theorem crossings_inter_closedBall
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    D.crossings ∩ Metric.closedBall c r = {D i x.1, D i y.1, D j z.1} := by
  ext p
  constructor
  · rintro ⟨hp, hball⟩
    exact h.2.1.eq_of_mem_crossings hp hball
  · rintro (rfl | rfl | rfl)
    · exact ⟨D.mem_crossings h.2.1.mem_top_middle.2.2 h.not_sameParam_top_middle,
        Metric.ball_subset_closedBall h.apply_top_middle_mem_ball⟩
    · exact ⟨D.mem_crossings h.2.1.mem_top_bottom.2.2 h.not_sameParam_top_bottom,
        Metric.ball_subset_closedBall h.apply_top_bottom_mem_ball⟩
    · exact ⟨D.mem_crossings h.2.1.mem_middle_bottom.2.2 h.not_sameParam_middle_bottom,
        Metric.ball_subset_closedBall h.apply_middle_bottom_mem_ball⟩

/-- The two diagrams of a third move have the same crossings outside the closed disc. -/
theorem crossings_diff_closedBall
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    D'.crossings \ Metric.closedBall c r = D.crossings \ Metric.closedBall c r := by
  ext p
  constructor
  · rintro ⟨hp, hball⟩
    exact ⟨(h.changedInDisc.mem_crossings_iff
      fun hb => hball (Metric.ball_subset_closedBall hb)).1 hp, hball⟩
  · rintro ⟨hp, hball⟩
    exact ⟨(h.changedInDisc.mem_crossings_iff
      fun hb => hball (Metric.ball_subset_closedBall hb)).2 hp, hball⟩

/-- The number of crossings of the first diagram of a third move: three more than the number of
crossings outside the closed disc. -/
theorem crossingNumber_eq_add_three
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    D.crossingNumber = (D.crossings \ Metric.closedBall c r).ncard + 3 := by
  have h3 : (D.crossings ∩ Metric.closedBall c r).ncard = 3 :=
    ncard_eq_three.2 ⟨_, _, _, h.apply_top_ne, h.apply_middle_ne, h.apply_bottom_ne,
      h.crossings_inter_closedBall⟩
  unfold crossingNumber
  rw [← ncard_inter_add_ncard_sdiff_eq_ncard D.crossings (Metric.closedBall c r) D.finite_crossings,
    h3, add_comm]

/-- **A third move keeps the number of crossings.** -/
theorem crossingNumber_eq (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    D'.crossingNumber = D.crossingNumber := by
  rw [h.crossingNumber_eq_add_three, h.reverse.crossingNumber_eq_add_three,
    h.crossings_diff_closedBall]

end SlidesTriangle

end Triangle

/-! ### An invariant: how often one curve passes over another, modulo two -/

section OverPoints

variable {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {l m : Fin n}

/-- The points of the plane which lie on the `l`-th and on the `m`-th curve of `D` and at which the
`l`-th curve is the overcrossing.  For two different curves these are the points at which the
`l`-th curve passes over the `m`-th one (`mem_overPoints_iff`).  For `l = m` they are not the points
at which the curve passes over itself, but all points at which it passes over some curve
(`overPoints_self`). -/
def overPoints (D : PlaneDiagram n) (l m : Fin n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ s t, D l s = p ∧ D m t = p ∧ D.IsOver l s}

/-- For `l = m` the set consists of all points at which the `l`-th curve passes over some curve,
itself or another one. -/
theorem overPoints_self (D : PlaneDiagram n) (l : Fin n) :
    D.overPoints l l = {p | ∃ s, D l s = p ∧ D.IsOver l s} :=
  Set.ext fun _ => ⟨fun ⟨s, _, hs, _, ho⟩ => ⟨s, hs, ho⟩, fun ⟨s, hs, ho⟩ => ⟨s, s, hs, hs, ho⟩⟩

/-- A point at which one curve passes over another curve is a crossing. -/
theorem overPoints_subset_crossings (D : PlaneDiagram n) (hlm : l ≠ m) :
    D.overPoints l m ⊆ D.crossings := by
  rintro p ⟨s, t, hs, ht, -⟩
  exact ⟨l, m, s, t, hs, ht, fun h => hlm h.1⟩

/-- One curve passes over another curve at finitely many points. -/
theorem finite_overPoints (D : PlaneDiagram n) (hlm : l ≠ m) : (D.overPoints l m).Finite :=
  D.finite_crossings.subset (D.overPoints_subset_crossings hlm)

/-- At a crossing where the `i`-th curve is the overcrossing and the `j`-th curve the
undercrossing, the `l`-th curve passes over the `m`-th curve exactly if `l = i` and `m = j`. -/
theorem mem_overPoints_iff (D : PlaneDiagram n) {i j : Fin n} {s t : ℝ} (h : D i s = D j t)
    (hne : ¬ SameParam i j s t) (ho : D.IsOver i s) (hlm : l ≠ m) :
    D i s ∈ D.overPoints l m ↔ l = i ∧ m = j := by
  constructor
  · rintro ⟨s', t', hs', ht', ho'⟩
    have hl : l = i := by
      rcases D.sameParam_or_sameParam h hs' hne with h1 | h1
      · exact h1.1
      · exact absurd ((D.over_iff_of_sameParam h1).1 ho') ((D.isOver_xor h hne).1 ho)
    refine ⟨hl, ?_⟩
    rcases D.sameParam_or_sameParam h ht' hne with h1 | h1
    · exact absurd (hl.trans h1.1.symm) hlm
    · exact h1.1
  · rintro ⟨rfl, rfl⟩
    exact ⟨s, t, rfl, h.symm, ho⟩

/-- Two diagrams of which one is carried onto the other by an isotopy of the plane, each component
onto the component with the same number, have equally many points at which the `l`-th curve passes
over the `m`-th curve; for `l = m`, at which it passes over some curve. -/
theorem NumberedIsotopic.ncard_overPoints (h : D.NumberedIsotopic D') (l m : Fin n) :
    (D'.overPoints l m).ncard = (D.overPoints l m).ncard := by
  obtain ⟨φ, hφ, ⟨-, -, ψ, -, -, hψ1⟩, hover⟩ := h
  have hD' : ∀ i t, D' i t = ψ 1 (D i (φ i t)) := fun i t => (congrFun hψ1 (i, t)).symm
  have himg : D'.overPoints l m = ψ 1 '' D.overPoints l m := by
    ext p
    constructor
    · rintro ⟨s, t, hs, ht, ho⟩
      refine ⟨D l (φ l s), ⟨φ l s, φ m t, rfl, ?_, (hover l s).1 ho⟩, ?_⟩
      · exact (ψ 1).injective (((hD' m t).symm.trans ht).trans (hs.symm.trans (hD' l s)))
      · rw [← hD', hs]
    · rintro ⟨q, ⟨s, t, hs, ht, ho⟩, rfl⟩
      obtain ⟨s', rfl⟩ := (hφ l).surjective s
      obtain ⟨t', rfl⟩ := (hφ m).surjective t
      exact ⟨s', t', by rw [hD', hs], by rw [hD', ht], (hover l s').2 ho⟩
  rw [himg]
  exact ncard_image_of_injective _ (ψ 1).injective

/-- Plane isotopic diagrams have equally many points at which one curve passes over another,
for corresponding curves: if the isotopy carries the `σ l`-th curve of `D` onto the `l`-th curve
of `D'` for every `l`, then `D'` has as many points at which its `l`-th curve passes over its
`m`-th curve as `D` has points at which its `σ l`-th curve passes over its `σ m`-th curve; for
`l = m`, at which these curves pass over some curve. -/
theorem PlaneIsotopic.exists_ncard_overPoints (h : D.PlaneIsotopic D') :
    ∃ σ : Equiv.Perm (Fin n), ∀ l m : Fin n,
      (D'.overPoints l m).ncard = (D.overPoints (σ l) (σ m)).ncard := by
  obtain ⟨σ, h⟩ := h
  exact ⟨σ, fun l m => h.ncard_overPoints l m⟩

/-- Two diagrams that differ only inside a disc have, outside the open disc, the same points at
which the `l`-th curve passes over the `m`-th curve; for `l = m`, over some curve. -/
theorem overPoints_diff_ball {O : Fin n → ℝ → Prop}
    (hoff : ∀ j u, ¬ O j u → D' j u = D j u ∧ (D'.IsOver j u ↔ D.IsOver j u))
    (hD : ∀ j u, D j u ∈ Metric.ball c r ↔ O j u)
    (hD' : ∀ j u, D' j u ∈ Metric.ball c r ↔ O j u) (l m : Fin n) :
    D'.overPoints l m \ Metric.ball c r = D.overPoints l m \ Metric.ball c r := by
  ext p
  constructor
  · rintro ⟨⟨s, t, hs, ht, ho⟩, hp⟩
    have hOs : ¬ O l s := fun hO => hp (by rw [← hs]; exact (hD' l s).2 hO)
    have hOt : ¬ O m t := fun hO => hp (by rw [← ht]; exact (hD' m t).2 hO)
    exact ⟨⟨s, t, (hoff l s hOs).1.symm.trans hs, (hoff m t hOt).1.symm.trans ht,
      (hoff l s hOs).2.1 ho⟩, hp⟩
  · rintro ⟨⟨s, t, hs, ht, ho⟩, hp⟩
    have hOs : ¬ O l s := fun hO => hp (by rw [← hs]; exact (hD l s).2 hO)
    have hOt : ¬ O m t := fun hO => hp (by rw [← ht]; exact (hD m t).2 hO)
    exact ⟨⟨s, t, (hoff l s hOs).1.trans hs, (hoff m t hOt).1.trans ht,
      (hoff l s hOs).2.2 ho⟩, hp⟩

/-- Two diagrams that differ only on one arc have the same points at which the `l`-th curve
passes over the `m`-th curve, if these are different curves: the crossings on the arc are
crossings of one curve with itself. -/
theorem ChangedInDisc.overPoints_eq {i : Fin n} {a b : ℝ}
    (h : ChangedInDisc D D' c r (OnArc i a b) (InArc i a b)) (hlm : l ≠ m) :
    D'.overPoints l m = D.overPoints l m := by
  have key : ∀ {E : PlaneDiagram n}, E.MeetsDisc c r (OnArc i a b) (InArc i a b) →
      E.overPoints l m \ Metric.ball c r = E.overPoints l m := by
    intro E hE
    refine sdiff_eq_left.2 (Set.disjoint_left.2 ?_)
    rintro p ⟨s, t, hs, ht, -⟩ hp
    exact hlm (((hE.2 l s).1 (by rw [hs]; exact hp)).1.trans
      ((hE.2 m t).1 (by rw [ht]; exact hp)).1.symm)
  rw [← key h.2.1, ← key h.2.2]
  exact overPoints_diff_ball h.1 h.2.1.2 h.2.2.2 l m

/-- A second move between an upper arc of the `i`-th curve and a lower arc of the `j`-th curve
adds two points at which the `i`-th curve passes over the `j`-th curve, if these are different
curves, and no other point at which a curve passes over another curve. -/
theorem AddsBigon.ncard_overPoints {i j : Fin n} {a b a' b' : ℝ} {p q : ℝ × ℝ}
    (h : AddsBigon D D' c r i j a b a' b' p q) (hlm : l ≠ m) :
    (D'.overPoints l m).ncard = (D.overPoints l m).ncard + if l = i ∧ m = j then 2 else 0 := by
  have hold : D.overPoints l m \ Metric.ball c r = D.overPoints l m := by
    refine sdiff_eq_left.2 (Set.disjoint_left.2 fun x hx hball => ?_)
    exact h.notMem_crossings_of_mem_closedBall (Metric.ball_subset_closedBall hball)
      (D.overPoints_subset_crossings hlm hx)
  have hdiff := overPoints_diff_ball h.1.1 h.1.2.1.2 h.1.2.2.2 l m
  rw [hold] at hdiff
  have hp := h.fst_mem_arcMeet
  have hq := h.snd_mem_arcMeet
  have hiffp := D'.mem_overPoints_iff hp.2.2 (h.not_sameParam hp.1 hp.2.1)
    h.2.2.2.2.2.2.2.2.1 hlm
  have hiffq := D'.mem_overPoints_iff hq.2.2 (h.not_sameParam hq.1 hq.2.1)
    h.2.2.2.2.2.2.2.2.2 hlm
  have hnew : D'.overPoints l m ∩ Metric.ball c r =
      if l = i ∧ m = j then {D' i p.1, D' i q.1} else ∅ := by
    ext x
    constructor
    · rintro ⟨hx, hball⟩
      have hcr := D'.overPoints_subset_crossings hlm hx
      rw [h.crossings_eq] at hcr
      rcases hcr with rfl | rfl | hcr
      · rw [if_pos (hiffp.1 hx)]
        exact mem_insert _ _
      · rw [if_pos (hiffq.1 hx)]
        exact mem_insert_of_mem _ (mem_singleton _)
      · exact absurd hcr
          (h.notMem_crossings_of_mem_closedBall (Metric.ball_subset_closedBall hball))
    · intro hx
      split_ifs at hx with hc
      · rcases hx with rfl | rfl
        · exact ⟨hiffp.2 hc, h.apply_mem_ball hp⟩
        · exact ⟨hiffq.2 hc, h.apply_mem_ball hq⟩
      · exact absurd hx (notMem_empty _)
  have hunion : D'.overPoints l m =
      D.overPoints l m ∪ (D'.overPoints l m ∩ Metric.ball c r) := by
    rw [← hdiff]
    exact (sdiff_union_inter _ _).symm
  rw [hunion, hnew]
  split_ifs with hc
  · rw [ncard_union_eq ?_ (D.finite_overPoints hlm) (toFinite _), ncard_pair h.apply_ne]
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    rcases hx' with rfl | rfl
    · exact h.apply_notMem_crossings hp (D.overPoints_subset_crossings hlm hx)
    · exact h.apply_notMem_crossings hq (D.overPoints_subset_crossings hlm hx)
  · rw [union_empty, add_zero]

/-- In the disc of a third move, the number of points at which the `l`-th curve passes over the
`m`-th curve is read off the three arcs: the top arc passes over the middle and the bottom arc,
and the middle arc over the bottom arc. -/
theorem SlidesTriangle.ncard_overPoints_inter_ball {i j k : Fin n}
    {a b a' b' a'' b'' : ℝ} {x y z x' y' z' : ℝ × ℝ}
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') (hlm : l ≠ m) :
    (D.overPoints l m ∩ Metric.ball c r).ncard =
      ({w : Fin 3 | ![l = i ∧ m = j, l = i ∧ m = k, l = j ∧ m = k] w}).ncard := by
  have hX := D.mem_overPoints_iff h.2.1.mem_top_middle.2.2 h.not_sameParam_top_middle
    h.2.1.2.2.2.2.2.2.2.1 hlm
  have hY := D.mem_overPoints_iff h.2.1.mem_top_bottom.2.2 h.not_sameParam_top_bottom
    h.2.1.2.2.2.2.2.2.2.2.1 hlm
  have hZ := D.mem_overPoints_iff h.2.1.mem_middle_bottom.2.2 h.not_sameParam_middle_bottom
    h.2.1.2.2.2.2.2.2.2.2.2 hlm
  have himg : D.overPoints l m ∩ Metric.ball c r = ![D i x.1, D i y.1, D j z.1] ''
      {w : Fin 3 | ![l = i ∧ m = j, l = i ∧ m = k, l = j ∧ m = k] w} := by
    ext p
    constructor
    · rintro ⟨hp, hball⟩
      rcases h.2.1.eq_of_mem_crossings (D.overPoints_subset_crossings hlm hp)
        (Metric.ball_subset_closedBall hball) with rfl | rfl | rfl
      · exact ⟨0, hX.1 hp, rfl⟩
      · exact ⟨1, hY.1 hp, rfl⟩
      · exact ⟨2, hZ.1 hp, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      fin_cases w
      · exact ⟨hX.2 hw, h.apply_top_middle_mem_ball⟩
      · exact ⟨hY.2 hw, h.apply_top_bottom_mem_ball⟩
      · exact ⟨hZ.2 hw, h.apply_middle_bottom_mem_ball⟩
  have hinj : Function.Injective ![D i x.1, D i y.1, D j z.1] := by
    intro u v huv
    fin_cases u <;> fin_cases v
    · rfl
    · exact absurd huv h.apply_top_ne
    · exact absurd huv h.apply_middle_ne
    · exact absurd huv.symm h.apply_top_ne
    · rfl
    · exact absurd huv h.apply_bottom_ne
    · exact absurd huv.symm h.apply_middle_ne
    · exact absurd huv.symm h.apply_bottom_ne
    · rfl
  rw [himg]
  exact ncard_image_of_injective _ hinj

/-- A third move does not change the number of points at which the `l`-th curve passes over the
`m`-th curve. -/
theorem SlidesTriangle.ncard_overPoints {i j k : Fin n}
    {a b a' b' a'' b'' : ℝ} {x y z x' y' z' : ℝ × ℝ}
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') (hlm : l ≠ m) :
    (D'.overPoints l m).ncard = (D.overPoints l m).ncard := by
  have hdiff := overPoints_diff_ball h.changedInDisc.1 h.2.1.1.2 h.2.2.1.1.2 l m
  rw [← ncard_inter_add_ncard_sdiff_eq_ncard (D'.overPoints l m) (Metric.ball c r)
      (D'.finite_overPoints hlm),
    ← ncard_inter_add_ncard_sdiff_eq_ncard (D.overPoints l m) (Metric.ball c r)
      (D.finite_overPoints hlm),
    hdiff, h.ncard_overPoints_inter_ball hlm, h.reverse.ncard_overPoints_inter_ball hlm]

end OverPoints

/-! ### Reversing the middle strand of a third move -/

section Reorient

/-- A point lies on the closed arc `[-b, -a]` exactly if its mirror image lies on the closed arc
`[a, b]`. -/
theorem onArc_neg {i j : Fin n} {a b u : ℝ} : OnArc i (-b) (-a) j u ↔ OnArc i a b j (-u) := by
  constructor
  · rintro ⟨h, k, hk⟩
    refine ⟨h, -k, ?_⟩
    have e : -u + ((-k : ℤ) : ℝ) * (2 * Real.pi) = -(u + k * (2 * Real.pi)) := by
      push_cast
      ring
    rw [e]
    exact ⟨by linarith [hk.2], by linarith [hk.1]⟩
  · rintro ⟨h, k, hk⟩
    refine ⟨h, -k, ?_⟩
    have e : u + ((-k : ℤ) : ℝ) * (2 * Real.pi) = -(-u + k * (2 * Real.pi)) := by
      push_cast
      ring
    rw [e]
    exact ⟨by linarith [hk.2], by linarith [hk.1]⟩

/-- A point lies on the open arc `(-b, -a)` exactly if its mirror image lies on the open arc
`(a, b)`. -/
theorem inArc_neg {i j : Fin n} {a b u : ℝ} : InArc i (-b) (-a) j u ↔ InArc i a b j (-u) := by
  constructor
  · rintro ⟨h, k, hk⟩
    refine ⟨h, -k, ?_⟩
    have e : -u + ((-k : ℤ) : ℝ) * (2 * Real.pi) = -(u + k * (2 * Real.pi)) := by
      push_cast
      ring
    rw [e]
    exact ⟨by linarith [hk.2], by linarith [hk.1]⟩
  · rintro ⟨h, k, hk⟩
    refine ⟨h, -k, ?_⟩
    have e : u + ((-k : ℤ) : ℝ) * (2 * Real.pi) = -(-u + k * (2 * Real.pi)) := by
      push_cast
      ring
    rw [e]
    exact ⟨by linarith [hk.2], by linarith [hk.1]⟩

variable {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j k : Fin n}
  {a b a' b' a'' b'' : ℝ} {x y z x' y' z' : ℝ × ℝ}

/-- The curve of the reversed strand. -/
theorem reorient_decide_apply_self (D : PlaneDiagram n) (j : Fin n) (u : ℝ) :
    D.reorient (fun l => decide (l = j)) j u = D j (-u) := by
  show D j (flipParam (decide (j = j)) u) = D j (-u)
  simp [flipParam]

/-- The curves of the other strands. -/
theorem reorient_decide_apply_of_ne (D : PlaneDiagram n) {j l : Fin n} (h : l ≠ j) (u : ℝ) :
    D.reorient (fun l => decide (l = j)) l u = D l u := by
  show D l (flipParam (decide (l = j)) u) = D l u
  simp [flipParam, h]

/-- The overcrossings of the reversed strand. -/
theorem reorient_decide_isOver_self (D : PlaneDiagram n) (j : Fin n) (u : ℝ) :
    (D.reorient fun l => decide (l = j)).IsOver j u ↔ D.IsOver j (-u) := by
  show D.IsOver j (flipParam (decide (j = j)) u) ↔ D.IsOver j (-u)
  simp [flipParam]

/-- The overcrossings of the other strands. -/
theorem reorient_decide_isOver_of_ne (D : PlaneDiagram n) {j l : Fin n} (h : l ≠ j) (u : ℝ) :
    (D.reorient fun l => decide (l = j)).IsOver l u ↔ D.IsOver l u := by
  show D.IsOver l (flipParam (decide (l = j)) u) ↔ D.IsOver l u
  simp [flipParam, h]

/-- **Reversing the middle strand of a triangle.**  If the direction of the middle strand is
reversed, the three arcs still form a triangle with the same top, middle and bottom arc; the arc
`[a', b']` of the middle strand becomes the arc `[-b', -a']`, and the parameters of its two
crossings change sign. -/
theorem IsTriangle.reorient_middle (hij : i ≠ j) (hjk : j ≠ k)
    (h : D.IsTriangle c r i j k a b a' b' a'' b'' x y z) :
    (D.reorient fun l => decide (l = j)).IsTriangle c r i j k a b (-b') (-a') a'' b''
      (x.1, -x.2) y (-z.1, z.2) := by
  obtain ⟨hM, h1, h2, h3, hx, hy, hz, ox, oy, oz⟩ := h
  have hkj : k ≠ j := fun e => hjk e.symm
  have hon : ∀ l u, (OnArc i a b l u ∨ OnArc j (-b') (-a') l u ∨ OnArc k a'' b'' l u) ↔
      (OnArc i a b l (flipParam (decide (l = j)) u) ∨
        OnArc j a' b' l (flipParam (decide (l = j)) u) ∨
        OnArc k a'' b'' l (flipParam (decide (l = j)) u)) := by
    intro l u
    by_cases hl : l = j
    · subst hl
      have e1 : ∀ v, ¬ OnArc i a b l v := fun v hv => hij hv.1.symm
      have e2 : ∀ v, ¬ OnArc k a'' b'' l v := fun v hv => hkj hv.1.symm
      simp [flipParam, e1, e2, onArc_neg]
    · have e1 : ∀ a₀ b₀ v, ¬ OnArc j a₀ b₀ l v := fun _ _ v hv => hl hv.1
      simp [flipParam, hl, e1]
  have hin : ∀ l u, (InArc i a b l u ∨ InArc j (-b') (-a') l u ∨ InArc k a'' b'' l u) ↔
      (InArc i a b l (flipParam (decide (l = j)) u) ∨
        InArc j a' b' l (flipParam (decide (l = j)) u) ∨
        InArc k a'' b'' l (flipParam (decide (l = j)) u)) := by
    intro l u
    by_cases hl : l = j
    · subst hl
      have e1 : ∀ v, ¬ InArc i a b l v := fun v hv => hij hv.1.symm
      have e2 : ∀ v, ¬ InArc k a'' b'' l v := fun v hv => hkj hv.1.symm
      simp [flipParam, e1, e2, inArc_neg]
    · have e1 : ∀ a₀ b₀ v, ¬ InArc j a₀ b₀ l v := fun _ _ v hv => hl hv.1
      simp [flipParam, hl, e1]
  refine ⟨⟨fun l u => ?_, fun l u => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hM.1 l (flipParam (decide (l = j)) u)).trans (hon l u).symm
  · exact (hM.2 l (flipParam (decide (l = j)) u)).trans (hin l u).symm
  · refine Set.eq_empty_of_forall_notMem fun p hp => ?_
    have hp' : p ∈ D.arcSelfMeet i a b := by
      refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_⟩
      have e := hp.2.2.2
      rwa [reorient_decide_apply_of_ne D hij, reorient_decide_apply_of_ne D hij] at e
    rw [h1] at hp'
    exact hp'
  · refine Set.eq_empty_of_forall_notMem fun p hp => ?_
    have hp' : (-p.2, -p.1) ∈ D.arcSelfMeet j a' b' := by
      refine ⟨⟨by linarith [hp.2.1.2], by linarith [hp.2.1.1]⟩,
        ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, by linarith [hp.2.2.1], ?_⟩
      have e := hp.2.2.2
      rw [reorient_decide_apply_self, reorient_decide_apply_self] at e
      exact e.symm
    rw [h2] at hp'
    exact hp'
  · refine Set.eq_empty_of_forall_notMem fun p hp => ?_
    have hp' : p ∈ D.arcSelfMeet k a'' b'' := by
      refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_⟩
      have e := hp.2.2.2
      rwa [reorient_decide_apply_of_ne D hkj, reorient_decide_apply_of_ne D hkj] at e
    rw [h3] at hp'
    exact hp'
  · ext p
    constructor
    · intro hp
      have hp' : (p.1, -p.2) ∈ D.arcMeet i a b j a' b' := by
        refine ⟨hp.1, ⟨by linarith [hp.2.1.2], by linarith [hp.2.1.1]⟩, ?_⟩
        have e := hp.2.2
        rwa [reorient_decide_apply_of_ne D hij, reorient_decide_apply_self] at e
      rw [hx] at hp'
      have e : (p.1, -p.2) = x := hp'
      rw [Set.mem_singleton_iff, ← e]
      simp
    · intro hp
      rw [Set.mem_singleton_iff] at hp
      subst hp
      have hx' : x ∈ D.arcMeet i a b j a' b' := by
        rw [hx]
        exact Set.mem_singleton _
      refine ⟨hx'.1, ⟨by linarith [hx'.2.1.2], by linarith [hx'.2.1.1]⟩, ?_⟩
      show (D.reorient fun l => decide (l = j)) i x.1 =
        (D.reorient fun l => decide (l = j)) j (-x.2)
      rw [reorient_decide_apply_of_ne D hij, reorient_decide_apply_self, neg_neg]
      exact hx'.2.2
  · ext p
    constructor
    · intro hp
      have hp' : p ∈ D.arcMeet i a b k a'' b'' := by
        refine ⟨hp.1, hp.2.1, ?_⟩
        have e := hp.2.2
        rwa [reorient_decide_apply_of_ne D hij, reorient_decide_apply_of_ne D hkj] at e
      rwa [hy] at hp'
    · intro hp
      have hp' : p ∈ D.arcMeet i a b k a'' b'' := by
        rw [hy]
        exact hp
      refine ⟨hp'.1, hp'.2.1, ?_⟩
      show (D.reorient fun l => decide (l = j)) i p.1 =
        (D.reorient fun l => decide (l = j)) k p.2
      rw [reorient_decide_apply_of_ne D hij, reorient_decide_apply_of_ne D hkj]
      exact hp'.2.2
  · ext p
    constructor
    · intro hp
      have hp' : (-p.1, p.2) ∈ D.arcMeet j a' b' k a'' b'' := by
        refine ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2.1, ?_⟩
        have e := hp.2.2
        rwa [reorient_decide_apply_self, reorient_decide_apply_of_ne D hkj] at e
      rw [hz] at hp'
      have e : (-p.1, p.2) = z := hp'
      rw [Set.mem_singleton_iff, ← e]
      simp
    · intro hp
      rw [Set.mem_singleton_iff] at hp
      subst hp
      have hz' : z ∈ D.arcMeet j a' b' k a'' b'' := by
        rw [hz]
        exact Set.mem_singleton _
      refine ⟨⟨by linarith [hz'.1.2], by linarith [hz'.1.1]⟩, hz'.2.1, ?_⟩
      show (D.reorient fun l => decide (l = j)) j (-z.1) =
        (D.reorient fun l => decide (l = j)) k z.2
      rw [reorient_decide_apply_self, reorient_decide_apply_of_ne D hkj, neg_neg]
      exact hz'.2.2
  · exact (reorient_decide_isOver_of_ne D hij _).2 ox
  · exact (reorient_decide_isOver_of_ne D hij _).2 oy
  · show (D.reorient fun l => decide (l = j)).IsOver j (-z.1)
    rw [reorient_decide_isOver_self, neg_neg]
    exact oz

/-- **Reversing the middle strand of a third move** gives a third move between the diagrams with
that strand reversed, in the same disc and with the same top, middle and bottom arc. -/
theorem SlidesTriangle.reorient_middle (hij : i ≠ j) (hjk : j ≠ k)
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    SlidesTriangle (D.reorient fun l => decide (l = j)) (D'.reorient fun l => decide (l = j))
      c r i j k a b (-b') (-a') a'' b'' (x.1, -x.2) y (-z.1, z.2) (x'.1, -x'.2) y'
      (-z'.1, z'.2) := by
  obtain ⟨h0, hT, hT', o1, o2, o3⟩ := h
  have hkj : k ≠ j := fun e => hjk e.symm
  refine ⟨fun l u hi hj hk => ?_, hT.reorient_middle hij hjk, hT'.reorient_middle hij hjk, o1,
    ?_, o3⟩
  · by_cases hl : l = j
    · subst hl
      have e := h0 l (-u) (fun hv => hij hv.1.symm) (fun hv => hj (inArc_neg.2 hv))
        (fun hv => hkj hv.1.symm)
      rw [reorient_decide_apply_self, reorient_decide_apply_self, reorient_decide_isOver_self,
        reorient_decide_isOver_self]
      exact e
    · have e := h0 l u hi (fun hv => hl hv.1) hk
      rw [reorient_decide_apply_of_ne D' hl, reorient_decide_apply_of_ne D hl,
        reorient_decide_isOver_of_ne D' hl, reorient_decide_isOver_of_ne D hl]
      exact e
  · rcases o2 with ⟨p, q⟩ | ⟨p, q⟩
    · exact Or.inr ⟨by show -z.1 < -x.2; linarith, by show -x'.2 < -z'.1; linarith⟩
    · exact Or.inl ⟨by show -x.2 < -z.1; linarith, by show -z'.1 < -x'.2; linarith⟩

/-- The velocity of the reversed strand. -/
theorem deriv_reorient_decide_self (D : PlaneDiagram n) (j : Fin n) (u : ℝ) :
    deriv ((D.reorient fun l => decide (l = j)) j) u = -deriv (D j) (-u) := by
  have e : ((D.reorient fun l => decide (l = j)) j : ℝ → EuclideanSpace ℝ (Fin 2)) =
      fun t => D j (-t) := funext (reorient_decide_apply_self D j)
  rw [e]
  exact deriv_comp_neg (D j) u

/-- The velocities of the other strands. -/
theorem deriv_reorient_decide_of_ne (D : PlaneDiagram n) {j l : Fin n} (h : l ≠ j) (u : ℝ) :
    deriv ((D.reorient fun l => decide (l = j)) l) u = deriv (D l) u := by
  have e : ((D.reorient fun l => decide (l = j)) l : ℝ → EuclideanSpace ℝ (Fin 2)) = D l :=
    funext (reorient_decide_apply_of_ne D h)
  rw [e]

/-- **Reversing the middle strand of an oriented third move** changes the signs of the two
crossings of the middle strand and keeps the sign of the crossing of the top and the bottom
strand: if in the first diagram the crossing of the top and the middle strand is negative exactly
if `tm` is true, that of the top and the bottom strand positive exactly if `tb` is true, and that
of the middle and the bottom strand negative exactly if `mb` is true, then the diagrams with the
middle strand reversed differ by a third move of the oriented form `(tm, tb, mb)`. -/
theorem SlidesTriangle.isForwardMove_reorient_middle (hij : i ≠ j) (hjk : j ≠ k)
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') {tm tb mb : Bool}
    (h1 : tm = true ↔ planeDet (deriv (D i) x.1) (deriv (D j) x.2) < 0)
    (h2 : tb = true ↔ 0 < planeDet (deriv (D i) y.1) (deriv (D k) y.2))
    (h3 : mb = true ↔ planeDet (deriv (D j) z.1) (deriv (D k) z.2) < 0) :
    IsForwardMove (.inr (.inr (tm, tb, mb))) (D.reorient fun l => decide (l = j))
      (D'.reorient fun l => decide (l = j)) := by
  have hkj : k ≠ j := fun e => hjk e.symm
  have hneg : ∀ u v : EuclideanSpace ℝ (Fin 2),
      planeDet u (-v) = -planeDet u v ∧ planeDet (-u) v = -planeDet u v := by
    intro u v
    constructor
    · show u 0 * (-v) 1 - u 1 * (-v) 0 = -(u 0 * v 1 - u 1 * v 0)
      simp only [PiLp.neg_apply]
      ring
    · show (-u) 0 * v 1 - (-u) 1 * v 0 = -(u 0 * v 1 - u 1 * v 0)
      simp only [PiLp.neg_apply]
      ring
  refine ⟨c, r, i, j, k, a, b, -b', -a', a'', b'', (x.1, -x.2), y, (-z.1, z.2), (x'.1, -x'.2),
    y', (-z'.1, z'.2), h.reorient_middle hij hjk, ?_, ?_, ?_⟩
  · show tm = true ↔ 0 < planeDet (deriv ((D.reorient fun l => decide (l = j)) i) x.1)
      (deriv ((D.reorient fun l => decide (l = j)) j) (-x.2))
    rw [deriv_reorient_decide_of_ne D hij, deriv_reorient_decide_self, neg_neg, (hneg _ _).1, h1]
    exact ⟨fun e => by linarith, fun e => by linarith⟩
  · show tb = true ↔ 0 < planeDet (deriv ((D.reorient fun l => decide (l = j)) i) y.1)
      (deriv ((D.reorient fun l => decide (l = j)) k) y.2)
    rw [deriv_reorient_decide_of_ne D hij, deriv_reorient_decide_of_ne D hkj]
    exact h2
  · show mb = true ↔ 0 < planeDet (deriv ((D.reorient fun l => decide (l = j)) j) (-z.1))
      (deriv ((D.reorient fun l => decide (l = j)) k) z.2)
    rw [deriv_reorient_decide_self, deriv_reorient_decide_of_ne D hkj, neg_neg, (hneg _ _).2, h3]
    exact ⟨fun e => by linarith, fun e => by linarith⟩

end Reorient

/-! ### A move depends only on what its disc contains -/

section Congr

variable {D D' E E' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
  {C O : Fin n → ℝ → Prop}

/-- The double points of an arc depend only on the curve along the arc. -/
theorem arcSelfMeet_congr {i : Fin n} {a b : ℝ} (h : ∀ u ∈ Icc a b, E i u = D i u) :
    E.arcSelfMeet i a b = D.arcSelfMeet i a b := by
  ext p
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by rw [← h p.1 h1, ← h p.2 h2, h4]⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by rw [h p.1 h1, h p.2 h2, h4]⟩

/-- The meeting points of two arcs depend only on the curves along the arcs. -/
theorem arcMeet_congr {i j : Fin n} {a b a' b' : ℝ} (h : ∀ u ∈ Icc a b, E i u = D i u)
    (h' : ∀ u ∈ Icc a' b', E j u = D j u) :
    E.arcMeet i a b j a' b' = D.arcMeet i a b j a' b' := by
  ext p
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rw [← h p.1 h1, ← h' p.2 h2, h3]⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, by rw [h p.1 h1, h' p.2 h2, h3]⟩

/-- A diagram that agrees with a given one on the closed arcs in which the given one meets a
disc, and that stays outside the closed disc elsewhere, meets the disc in the same arcs. -/
theorem MeetsDisc.congr (hD : D.MeetsDisc c r C O) (hE : ∀ k u, C k u → E k u = D k u)
    (hout : ∀ k u, ¬ C k u → E k u ∉ Metric.closedBall c r) : E.MeetsDisc c r C O := by
  refine ⟨fun k u => ⟨fun hu => by_contra fun hC => hout k u hC hu, fun hC => ?_⟩,
    fun k u => ⟨fun hu => ?_, fun hO => ?_⟩⟩
  · rw [hE k u hC]
    exact (hD.1 k u).2 hC
  · have hC : C k u := by_contra fun hC => hout k u hC (Metric.ball_subset_closedBall hu)
    rw [hE k u hC] at hu
    exact (hD.2 k u).1 hu
  · rw [hE k u (hD.closed_of_open hO)]
    exact (hD.2 k u).2 hO

/-- A diagram that agrees with a given one on the closed arcs in which the given one meets a
disc has the same tangent vectors at the points of the open arcs. -/
theorem MeetsDisc.deriv_congr (hD : D.MeetsDisc c r C O) (hE : ∀ k u, C k u → E k u = D k u)
    {k : Fin n} {u : ℝ} (hu : O k u) : deriv (E k) u = deriv (D k) u := by
  have hopen : IsOpen {v : ℝ | D k v ∈ Metric.ball c r} :=
    Metric.isOpen_ball.preimage (D.contDiff k).continuous
  have hmem : u ∈ {v : ℝ | D k v ∈ Metric.ball c r} := (hD.2 k u).2 hu
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [hopen.mem_nhds hmem] with v hv
  exact hE k v (hD.closed_of_open ((hD.2 k v).1 hv))

/-- A diagram that agrees with a given one, in its curves and its overcrossings, on the closed
arcs in which the given one meets a disc, and that stays outside the closed disc elsewhere, has
the same local writhe at every point of the open disc. -/
theorem MeetsDisc.localWrithe_congr (hD : D.MeetsDisc c r C O)
    (hE : ∀ k u, C k u → E k u = D k u ∧ (E.IsOver k u ↔ D.IsOver k u))
    (hout : ∀ k u, ¬ C k u → E k u ∉ Metric.closedBall c r)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Metric.ball c r) :
    E.localWrithe p = D.localWrithe p := by
  have key : ∀ j u, (E j u = p ↔ D j u = p) ∧
      (D j u = p → (E.IsOver j u ↔ D.IsOver j u) ∧ deriv (E j) u = deriv (D j) u) := by
    intro j u
    by_cases hC : C j u
    · refine ⟨by rw [(hE j u hC).1], fun e => ⟨(hE j u hC).2, ?_⟩⟩
      exact hD.deriv_congr (fun k v hv => (hE k v hv).1) ((hD.2 j u).1 (e ▸ hp))
    · have h1 : D j u ≠ p := fun e =>
        hC ((hD.1 j u).1 (e ▸ Metric.ball_subset_closedBall hp))
      have h2 : E j u ≠ p := fun e => hout j u hC (e ▸ Metric.ball_subset_closedBall hp)
      exact ⟨⟨fun e => absurd e h2, fun e => absurd e h1⟩, fun e => absurd e h1⟩
  have hcongr : ∀ i j s t,
      (E i s = p ∧ E j t = p ∧ E.IsOver i s ∧ ¬ E.IsOver j t ∧
          0 < planeDet (deriv (E i) s) (deriv (E j) t) ↔
        D i s = p ∧ D j t = p ∧ D.IsOver i s ∧ ¬ D.IsOver j t ∧
          0 < planeDet (deriv (D i) s) (deriv (D j) t)) ∧
      (E i s = p ∧ E j t = p ∧ E.IsOver i s ∧ ¬ E.IsOver j t ∧
          planeDet (deriv (E i) s) (deriv (E j) t) < 0 ↔
        D i s = p ∧ D j t = p ∧ D.IsOver i s ∧ ¬ D.IsOver j t ∧
          planeDet (deriv (D i) s) (deriv (D j) t) < 0) := by
    intro i j s t
    by_cases hs : D i s = p
    · by_cases ht : D j t = p
      · obtain ⟨h1, h2⟩ := (key i s).2 hs
        obtain ⟨h3, h4⟩ := (key j t).2 ht
        rw [(key i s).1, (key j t).1, h1, h3, h2, h4]
        exact ⟨Iff.rfl, Iff.rfl⟩
      · have ht' : ¬ E j t = p := fun e => ht ((key j t).1.1 e)
        exact ⟨⟨fun e => absurd e.2.1 ht', fun e => absurd e.2.1 ht⟩,
          ⟨fun e => absurd e.2.1 ht', fun e => absurd e.2.1 ht⟩⟩
    · have hs' : ¬ E i s = p := fun e => hs ((key i s).1.1 e)
      exact ⟨⟨fun e => absurd e.1 hs', fun e => absurd e.1 hs⟩,
        ⟨fun e => absurd e.1 hs', fun e => absurd e.1 hs⟩⟩
  unfold localWrithe
  classical
  refine if_congr ?_ rfl (if_congr ?_ rfl rfl)
  · exact exists_congr fun i => exists_congr fun j => exists_congr fun s => exists_congr fun t =>
      (hcongr i j s t).1
  · exact exists_congr fun i => exists_congr fun j => exists_congr fun s => exists_congr fun t =>
      (hcongr i j s t).2

/-- **A change inside a disc depends only on what the disc contains.**  Let `D` and `D'` differ
only inside a disc, and let `E` and `E'` be two diagrams that agree with `D` and with `D'`, in
their curves and their overcrossings, on the closed arcs which the disc contains, that stay
outside the closed disc elsewhere and that agree with each other there.  Then `E` and `E'` differ
only inside the disc, in the same arcs. -/
theorem ChangedInDisc.congr (h : ChangedInDisc D D' c r C O)
    (hE : ∀ k u, C k u → E k u = D k u ∧ (E.IsOver k u ↔ D.IsOver k u) ∧
      E' k u = D' k u ∧ (E'.IsOver k u ↔ D'.IsOver k u))
    (hout : ∀ k u, ¬ C k u →
      E k u ∉ Metric.closedBall c r ∧ E' k u = E k u ∧ (E'.IsOver k u ↔ E.IsOver k u)) :
    ChangedInDisc E E' c r C O := by
  refine ⟨fun k u hO => ?_, h.2.1.congr (fun k u hC => (hE k u hC).1) fun k u hC => (hout k u hC).1,
    h.2.2.congr (fun k u hC => (hE k u hC).2.2.1) fun k u hC => ?_⟩
  · by_cases hC : C k u
    · obtain ⟨h1, h2, h3, h4⟩ := hE k u hC
      obtain ⟨h5, h6⟩ := h.1 k u hO
      exact ⟨by rw [h3, h5, h1], by rw [h4, h6, h2]⟩
    · exact (hout k u hC).2
  · rw [(hout k u hC).2.1]
    exact (hout k u hC).1

/-- **A first move depends only on what its disc contains**: if `D'` is `D` with a kink added in
a disc, and `E`, `E'` agree with `D`, `D'` on the arc of the move, stay outside the closed disc
elsewhere and agree with each other there, then `E'` is `E` with a kink added in the same disc,
at the same parameters. -/
theorem AddsKink.congr {i : Fin n} {a b s t : ℝ} (h : D.AddsKink D' c r i a b s t)
    (hE : ∀ k u, OnArc i a b k u →
      E k u = D k u ∧ (E.IsOver k u ↔ D.IsOver k u) ∧
        E' k u = D' k u ∧ (E'.IsOver k u ↔ D'.IsOver k u))
    (hout : ∀ k u, ¬ OnArc i a b k u →
      E k u ∉ Metric.closedBall c r ∧ E' k u = E k u ∧ (E'.IsOver k u ↔ E.IsOver k u)) :
    E.AddsKink E' c r i a b s t := by
  refine ⟨h.1.congr hE hout, ?_, ?_⟩
  · rw [arcSelfMeet_congr fun u hu => (hE i u (onArc_of_mem hu)).1]
    exact h.2.1
  · rw [arcSelfMeet_congr fun u hu => (hE i u (onArc_of_mem hu)).2.2.1]
    exact h.2.2

/-- **A framed first move depends only on what its disc contains**: if `D'` is `D` with two curls
added in a disc, and `E`, `E'` agree with `D`, `D'` on the arc of the move, stay outside the
closed disc elsewhere and agree with each other there, then `E'` is `E` with two curls added in
the same disc, at the same parameters. -/
theorem AddsTwoCurls.congr {i : Fin n} {a b : ℝ} {p q : ℝ × ℝ}
    (h : D.AddsTwoCurls D' c r i a b p q)
    (hE : ∀ k u, OnArc i a b k u →
      E k u = D k u ∧ (E.IsOver k u ↔ D.IsOver k u) ∧
        E' k u = D' k u ∧ (E'.IsOver k u ↔ D'.IsOver k u))
    (hout : ∀ k u, ¬ OnArc i a b k u →
      E k u ∉ Metric.closedBall c r ∧ E' k u = E k u ∧ (E'.IsOver k u ↔ E.IsOver k u)) :
    E.AddsTwoCurls E' c r i a b p q := by
  have hch : ChangedInDisc E E' c r (OnArc i a b) (InArc i a b) := h.1.congr hE hout
  have hD : ∀ u ∈ Icc a b, E i u = D i u := fun u hu => (hE i u (onArc_of_mem hu)).1
  have hD' : ∀ u ∈ Icc a b, E' i u = D' i u := fun u hu => (hE i u (onArc_of_mem hu)).2.2.1
  have hder : ∀ u ∈ Ioo a b, deriv (E' i) u = deriv (D' i) u := fun u hu =>
    h.1.2.2.deriv_congr (fun k v hv => (hE k v hv).2.2.1) (inArc_of_mem hu)
  have hw : ∀ x ∈ Metric.ball c r, E'.localWrithe x = D'.localWrithe x := fun x hx =>
    h.1.2.2.localWrithe_congr (fun k v hv => ⟨(hE k v hv).2.2.1, (hE k v hv).2.2.2⟩)
      (fun k v hv => hch.2.2.1 k v |>.not.2 hv) hx
  have hp := h.1.mem_Ioo_of_mem_arcSelfMeet h.2.1 h.fst_mem_arcSelfMeet
  have hq := h.1.mem_Ioo_of_mem_arcSelfMeet h.2.1 h.snd_mem_arcSelfMeet
  refine ⟨hch, ?_, ?_, h.2.2.2.1, ?_, ?_⟩
  · rw [arcSelfMeet_congr hD]
    exact h.2.1
  · rw [arcSelfMeet_congr hD']
    exact h.2.2.1
  · rw [hder p.1 hp.1, hder p.2 hp.2, hder q.1 hq.1, hder q.2 hq.2]
    exact h.2.2.2.2.1
  · rw [hD' p.1 (Ioo_subset_Icc_self hp.1), hD' q.1 (Ioo_subset_Icc_self hq.1),
      hw _ h.apply_mem_ball.1, hw _ h.apply_mem_ball.2]
    exact h.2.2.2.2.2

/-- **A second move depends only on what its disc contains**: if `D'` is `D` with one strand
pushed over another in a disc, and `E`, `E'` agree with `D`, `D'` on the two arcs of the move,
stay outside the closed disc elsewhere and agree with each other there, then `E'` is `E` with one
strand pushed over the other in the same disc, at the same parameters. -/
theorem AddsBigon.congr {i j : Fin n} {a b a' b' : ℝ} {p q : ℝ × ℝ}
    (h : D.AddsBigon D' c r i j a b a' b' p q)
    (hE : ∀ k u, OnArc i a b k u ∨ OnArc j a' b' k u →
      E k u = D k u ∧ (E.IsOver k u ↔ D.IsOver k u) ∧
        E' k u = D' k u ∧ (E'.IsOver k u ↔ D'.IsOver k u))
    (hout : ∀ k u, ¬ (OnArc i a b k u ∨ OnArc j a' b' k u) →
      E k u ∉ Metric.closedBall c r ∧ E' k u = E k u ∧ (E'.IsOver k u ↔ E.IsOver k u)) :
    E.AddsBigon E' c r i j a b a' b' p q := by
  have hi : ∀ u ∈ Icc a b, E i u = D i u := fun u hu => (hE i u (Or.inl (onArc_of_mem hu))).1
  have hj : ∀ u ∈ Icc a' b', E j u = D j u := fun u hu =>
    (hE j u (Or.inr (onArc_of_mem hu))).1
  have hi' : ∀ u ∈ Icc a b, E' i u = D' i u := fun u hu =>
    (hE i u (Or.inl (onArc_of_mem hu))).2.2.1
  have hj' : ∀ u ∈ Icc a' b', E' j u = D' j u := fun u hu =>
    (hE j u (Or.inr (onArc_of_mem hu))).2.2.1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have hp : p.1 ∈ Icc a b := by
    have : p ∈ D'.arcMeet i a b j a' b' := by rw [h7]; exact mem_insert _ _
    exact this.1
  have hq : q.1 ∈ Icc a b := by
    have : q ∈ D'.arcMeet i a b j a' b' := by rw [h7]; exact mem_insert_of_mem _ (mem_singleton _)
    exact this.1
  refine ⟨h1.congr hE hout, ?_, ?_, ?_, ?_, ?_, ?_, h8, ?_, ?_⟩
  · rw [arcSelfMeet_congr hi]
    exact h2
  · rw [arcSelfMeet_congr hj]
    exact h3
  · rw [arcMeet_congr hi hj]
    exact h4
  · rw [arcSelfMeet_congr hi']
    exact h5
  · rw [arcSelfMeet_congr hj']
    exact h6
  · rw [arcMeet_congr hi' hj']
    exact h7
  · exact (hE i p.1 (Or.inl (onArc_of_mem hp))).2.2.2.2 h9
  · exact (hE i q.1 (Or.inl (onArc_of_mem hq))).2.2.2.2 h10

/-- A diagram that agrees with a given one, in its curves and its overcrossings, on the three
closed arcs of a triangle of the given one in a disc, and that stays outside the closed disc
elsewhere, meets the disc in the same triangle. -/
theorem IsTriangle.congr {i j k : Fin n} {a b a' b' a'' b'' : ℝ} {x y z : ℝ × ℝ}
    (h : D.IsTriangle c r i j k a b a' b' a'' b'' x y z)
    (hE : ∀ l u, OnArc i a b l u ∨ OnArc j a' b' l u ∨ OnArc k a'' b'' l u →
      E l u = D l u ∧ (E.IsOver l u ↔ D.IsOver l u))
    (hout : ∀ l u, ¬ (OnArc i a b l u ∨ OnArc j a' b' l u ∨ OnArc k a'' b'' l u) →
      E l u ∉ Metric.closedBall c r) :
    E.IsTriangle c r i j k a b a' b' a'' b'' x y z := by
  have hi : ∀ u ∈ Icc a b, E i u = D i u := fun u hu => (hE i u (Or.inl (onArc_of_mem hu))).1
  have hj : ∀ u ∈ Icc a' b', E j u = D j u := fun u hu =>
    (hE j u (Or.inr (Or.inl (onArc_of_mem hu)))).1
  have hk : ∀ u ∈ Icc a'' b'', E k u = D k u := fun u hu =>
    (hE k u (Or.inr (Or.inr (onArc_of_mem hu)))).1
  have hx := h.mem_top_middle
  have hy := h.mem_top_bottom
  have hz := h.mem_middle_bottom
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨h1.congr (fun l u hC => (hE l u hC).1) hout, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [arcSelfMeet_congr hi]
    exact h2
  · rw [arcSelfMeet_congr hj]
    exact h3
  · rw [arcSelfMeet_congr hk]
    exact h4
  · rw [arcMeet_congr hi hj]
    exact h5
  · rw [arcMeet_congr hi hk]
    exact h6
  · rw [arcMeet_congr hj hk]
    exact h7
  · exact (hE i x.1 (Or.inl (onArc_of_mem hx.1))).2.2 h8
  · exact (hE i y.1 (Or.inl (onArc_of_mem hy.1))).2.2 h9
  · exact (hE j z.1 (Or.inr (Or.inl (onArc_of_mem hz.1)))).2.2 h10

/-- **A third move depends only on what its disc contains**: if `D'` is `D` with a strand moved
across a crossing in a disc, and `E`, `E'` agree with `D`, `D'` on the three arcs of the move,
stay outside the closed disc elsewhere and agree with each other there, then `E'` is `E` with the
strand moved across the crossing in the same disc, at the same parameters. -/
theorem SlidesTriangle.congr {i j k : Fin n} {a b a' b' a'' b'' : ℝ} {x y z x' y' z' : ℝ × ℝ}
    (h : D.SlidesTriangle D' c r i j k a b a' b' a'' b'' x y z x' y' z')
    (hE : ∀ l u, OnArc i a b l u ∨ OnArc j a' b' l u ∨ OnArc k a'' b'' l u →
      E l u = D l u ∧ (E.IsOver l u ↔ D.IsOver l u) ∧
        E' l u = D' l u ∧ (E'.IsOver l u ↔ D'.IsOver l u))
    (hout : ∀ l u, ¬ (OnArc i a b l u ∨ OnArc j a' b' l u ∨ OnArc k a'' b'' l u) →
      E l u ∉ Metric.closedBall c r ∧ E' l u = E l u ∧ (E'.IsOver l u ↔ E.IsOver l u)) :
    E.SlidesTriangle E' c r i j k a b a' b' a'' b'' x y z x' y' z' := by
  have hch := h.changedInDisc.congr hE hout
  refine ⟨fun l u h1 h2 h3 => hch.1 l u fun hO => ?_,
    h.2.1.congr (fun l u hC => ⟨(hE l u hC).1, (hE l u hC).2.1⟩) fun l u hC => (hout l u hC).1,
    h.2.2.1.congr (fun l u hC => ⟨(hE l u hC).2.2.1, (hE l u hC).2.2.2⟩) fun l u hC => ?_,
    h.2.2.2⟩
  · rcases hO with hO | hO | hO
    · exact h1 hO
    · exact h2 hO
    · exact h3 hO
  · rw [(hout l u hC).2.1]
    exact (hout l u hC).1

end Congr

end PlaneDiagram

end Diagram
