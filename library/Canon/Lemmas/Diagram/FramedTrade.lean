/-
The trade of first Reidemeister moves for framed first moves: the algebra, and the bookkeeping
for kinks added to a plane diagram on a small window.
-/
import Canon.Lemmas.Diagram.EventDisc
import Canon.Lemmas.Diagram.DiscArcs
import Canon.Lemmas.Diagram.Kink
import Canon.Lemmas.Diagram.MoveCrossings

/-!
# Trading first moves for framed first moves

Two knot diagrams that are related by Reidemeister moves and have the same writhe are related by
framed first moves and second and third moves, as soon as a kink of every oriented form can be
added to every diagram in a way that is well defined up to the framed moves, that absorbs a first
move of the same turning sense and the other crossing sign into a framed first move, and that
cancels against the kink of the opposite turning sense.  This file contains the parts of the
argument that do not look at pictures.

The first part derives, from the description `Diagram.PlaneDiagram.IsKinkedAt` of a kink added
on a window of a circle alone, the facts about moves that the trade needs: a kink on a small
window about a point that is not a crossing is a first Reidemeister move in a small round disc,
and a kink added far from the disc of a framed first, a second or a third move does not disturb
the move.  The second part is the algebra: the kinks act on the classes of diagrams by the powers
of one permutation, the exponent being the writhe of the kink.

## Main results

* `Diagram.PlaneDiagram.exists_meetsDisc_of_notMem_crossings`: a small round disc about a point
  of a diagram that is not a crossing meets the diagram in a single short arc.
* `Diagram.PlaneDiagram.IsKinkedAt.addsKink`, `Diagram.PlaneDiagram.exists_pos_forall_addsKink`:
  a kink on a window is a first move.
* `Diagram.PlaneDiagram.AddsTwoCurls.of_isKinkedAt`, `Diagram.PlaneDiagram.AddsBigon.of_isKinkedAt`,
  `Diagram.PlaneDiagram.SlidesTriangle.of_isKinkedAt`: a kink far from the disc of a move does not
  disturb the move.
* `Diagram.PlaneDiagram.exists_curled_addsKink`,
  `Diagram.PlaneDiagram.exists_curled_isForwardMove`, `Diagram.PlaneDiagram.exists_curled_of_move`:
  the same for a relation between knot diagrams that contains kinks on small windows.
* `Diagram.PlaneDiagram.IsForwardMove.writhe_inl`: a first move of the oriented form
  `(ccw, firstOver)` changes the writhe by `kinkSign ccw firstOver`.
* `Diagram.PlaneDiagram.curled_wellDefined`: a relation that adds a kink is well defined on the
  classes of the framed moves if it is so on one diagram and along every generating step.
* `Diagram.PlaneDiagram.framedReidemeisterEquivalent_of_curled`: the trade.
-/

open Set

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-! ### Arcs of the circles -/

/-- The closed arc `[a, b]` of a circle, shorter than the circle, in terms of the cosine: a
parameter `u` lies on it exactly if `u` is at least as close to the middle of the arc, on the
circle, as the end points are. -/
theorem onArc_iff_cos {i j : Fin n} {a b u : ℝ} (hab : a ≤ b) (hab' : b < a + 2 * Real.pi) :
    OnArc i a b j u ↔ j = i ∧ Real.cos ((b - a) / 2) ≤ Real.cos (u - (a + b) / 2) := by
  have hpi := Real.pi_pos
  constructor
  · rintro ⟨rfl, k, hk⟩
    refine ⟨rfl, ?_⟩
    have hx : |u + k * (2 * Real.pi) - (a + b) / 2| ≤ (b - a) / 2 := by
      rw [abs_le]
      constructor <;> linarith [hk.1, hk.2]
    have e : Real.cos (u - (a + b) / 2) = Real.cos |u + k * (2 * Real.pi) - (a + b) / 2| := by
      rw [Real.cos_abs, show u + k * (2 * Real.pi) - (a + b) / 2
        = u - (a + b) / 2 + k * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]
    rw [e]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hx
  · rintro ⟨rfl, hcos⟩
    refine ⟨rfl, ?_⟩
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hmem := toIocMod_mem_Ioc h2pi (-Real.pi) (u - (a + b) / 2)
    have hdiv : toIocMod h2pi (-Real.pi) (u - (a + b) / 2)
        = u - (a + b) / 2 - toIocDiv h2pi (-Real.pi) (u - (a + b) / 2) • (2 * Real.pi) := rfl
    set m := toIocDiv h2pi (-Real.pi) (u - (a + b) / 2) with hm
    set x := toIocMod h2pi (-Real.pi) (u - (a + b) / 2) with hx
    have hx' : x = u - (a + b) / 2 + ((-m : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hdiv, zsmul_eq_mul]
      push_cast
      ring
    have hcx : Real.cos x = Real.cos (u - (a + b) / 2) := by
      rw [hx', Real.cos_add_int_mul_two_pi]
    have habs : |x| ≤ Real.pi := by
      rw [abs_le]
      constructor <;> linarith [hmem.1, hmem.2]
    have hle : |x| ≤ (b - a) / 2 := by
      by_contra hlt
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith : (0 : ℝ) ≤ (b - a) / 2) habs
        (not_le.1 hlt)
      rw [Real.cos_abs, hcx] at this
      linarith
    rw [abs_le] at hle
    refine ⟨-m, ?_⟩
    constructor <;> linarith [hle.1, hle.2]

/-- The parameters of a closed arc shorter than the circle form a closed set. -/
theorem isClosed_setOf_onArc (i j : Fin n) {a b : ℝ} (hab' : b < a + 2 * Real.pi) :
    IsClosed {u : ℝ | OnArc i a b j u} := by
  rcases le_or_gt a b with hab | hab
  · by_cases hj : j = i
    · have e : {u : ℝ | OnArc i a b j u}
          = {u : ℝ | Real.cos ((b - a) / 2) ≤ Real.cos (u - (a + b) / 2)} := by
        ext u
        simp only [mem_ofPred_eq, onArc_iff_cos hab hab', hj, true_and]
      rw [e]
      exact isClosed_le continuous_const (Real.continuous_cos.comp (continuous_id.sub
        continuous_const))
    · have e : {u : ℝ | OnArc i a b j u} = ∅ := by
        ext u
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h => hj h.1
      rw [e]
      exact isClosed_empty
  · have e : {u : ℝ | OnArc i a b j u} = ∅ := by
      ext u
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨-, k, hk⟩
      linarith [hk.1, hk.2]
    rw [e]
    exact isClosed_empty

/-- A smaller open arc is part of a larger one. -/
theorem InArc.mono {i j : Fin n} {a b a' b' u : ℝ} (h : InArc i a' b' j u) (ha : a ≤ a')
    (hb : b' ≤ b) : InArc i a b j u := by
  obtain ⟨rfl, k, hk⟩ := h
  exact ⟨rfl, k, lt_of_le_of_lt ha hk.1, lt_of_lt_of_le hk.2 hb⟩

/-- A closed arc strictly inside an open arc is part of it. -/
theorem OnArc.inArc {i j : Fin n} {a b a' b' u : ℝ} (h : OnArc i a' b' j u) (ha : a < a')
    (hb : b' < b) : InArc i a b j u := by
  obtain ⟨rfl, k, hk⟩ := h
  exact ⟨rfl, k, lt_of_lt_of_le ha hk.1, lt_of_le_of_lt hk.2 hb⟩

/-! ### A kink on a window -/

namespace IsKinkedAt

variable {D D' : PlaneDiagram n} {i : Fin n} {l w ρ s t : ℝ}

/-- The window of a kink is shorter than the circle. -/
theorem lt_add_two_pi (h : IsKinkedAt D D' i l w ρ s t) : l + w < l - w + 2 * Real.pi := by
  linarith [h.lt_pi]

/-- The parameters of the double point of a kink form a double point of the window. -/
theorem mem_arcSelfMeet (h : IsKinkedAt D D' i l w ρ s t) :
    (s, t) ∈ D'.arcSelfMeet i (l - w) (l + w) := by
  rw [h.selfMeet]
  exact mem_singleton _

/-- The first parameter of the double point of a kink lies in the window. -/
theorem fst_mem (h : IsKinkedAt D D' i l w ρ s t) : s ∈ Icc (l - w) (l + w) :=
  h.mem_arcSelfMeet.1

/-- The second parameter of the double point of a kink lies in the window. -/
theorem snd_mem (h : IsKinkedAt D D' i l w ρ s t) : t ∈ Icc (l - w) (l + w) :=
  h.mem_arcSelfMeet.2.1

/-- The two parameters of the double point of a kink are in order. -/
theorem lt (h : IsKinkedAt D D' i l w ρ s t) : s < t := h.mem_arcSelfMeet.2.2.1

/-- The two parameters of the double point of a kink have the same image. -/
theorem apply_eq (h : IsKinkedAt D D' i l w ρ s t) : D' i s = D' i t := h.mem_arcSelfMeet.2.2.2

/-- The two parameters of the double point of a kink are different points of the circle. -/
theorem not_sameParam (h : IsKinkedAt D D' i l w ρ s t) : ¬ SameParam i i s t := fun hs =>
  h.lt.ne (eq_of_sameParam_of_mem_Icc h.lt_add_two_pi h.fst_mem h.snd_mem hs)

/-- The radius of the disc of a kink is positive. -/
theorem radius_pos (h : IsKinkedAt D D' i l w ρ s t) : 0 < ρ := by
  have := (h.mem_ball l ⟨by linarith [h.pos], by linarith [h.pos]⟩).2
  rwa [Metric.mem_ball, dist_self] at this

/-- The new arc of a kink stays in the disc of the kink, at every point of the closed window on
the circle. -/
theorem apply_mem_ball (h : IsKinkedAt D D' i l w ρ s t) {j : Fin n} {u : ℝ}
    (hu : OnArc i (l - w) (l + w) j u) : D' j u ∈ Metric.ball (D i l) ρ := by
  obtain ⟨rfl, k, hk⟩ := hu
  rw [← (D'.periodic j).int_mul k u]
  exact (h.mem_ball _ hk).1

/-- The old arc of a kink stays in the disc of the kink, at every point of the closed window on
the circle. -/
theorem apply_mem_ball_old (h : IsKinkedAt D D' i l w ρ s t) {j : Fin n} {u : ℝ}
    (hu : OnArc i (l - w) (l + w) j u) : D j u ∈ Metric.ball (D i l) ρ := by
  obtain ⟨rfl, k, hk⟩ := hu
  rw [← (D.periodic j).int_mul k u]
  exact (h.mem_ball _ hk).2

/-- On the open window of a kink the only overcrossing is one of the two passages through the
double point. -/
theorem isOver_iff (h : IsKinkedAt D D' i l w ρ s t) {u : ℝ} (hu : u ∈ Ioo (l - w) (l + w)) :
    D'.IsOver i u ↔ (u = s ∧ D'.IsOver i s) ∨ (u = t ∧ ¬ D'.IsOver i s) := by
  have hxor := D'.isOver_xor h.apply_eq h.not_sameParam
  constructor
  · intro ho
    obtain ⟨j, v, hv, hne⟩ := D'.isOver_crossing ho
    have hin : InArc i (l - w) (l + w) j v := by
      by_contra hout
      exact h.disjoint u hu j v hout hv
    obtain ⟨v', hv', hsame⟩ := hin.exists_sameParam
    have hv'' : D' i v' = D' i u := by
      rw [hv]
      exact (D'.apply_eq_of_sameParam hsame).symm
    have hne' : u ≠ v' := by
      rintro rfl
      exact hne hsame.symm
    have hu' := Ioo_subset_Icc_self hu
    have hv3 := Ioo_subset_Icc_self hv'
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · have hmem : (u, v') ∈ D'.arcSelfMeet i (l - w) (l + w) := ⟨hu', hv3, hlt, hv''.symm⟩
      rw [h.selfMeet, mem_singleton_iff, Prod.mk.injEq] at hmem
      exact Or.inl ⟨hmem.1, hmem.1 ▸ ho⟩
    · have hmem : (v', u) ∈ D'.arcSelfMeet i (l - w) (l + w) := ⟨hv3, hu', hlt, hv''⟩
      rw [h.selfMeet, mem_singleton_iff, Prod.mk.injEq] at hmem
      refine Or.inr ⟨hmem.2, fun hs => ?_⟩
      exact hxor.1 hs (hmem.2 ▸ ho)
  · rintro (⟨rfl, ho⟩ | ⟨rfl, ho⟩)
    · exact ho
    · exact not_not.1 fun hu' => ho (hxor.2 hu')

end IsKinkedAt

/-! ### A kink inside a disc that contains a single arc -/

section OneArc

variable {D D' : PlaneDiagram n} {i : Fin n} {l w ρ s t : ℝ} {c : EuclideanSpace ℝ (Fin 2)}
  {r a b : ℝ}

/-- A kink added on a window strictly inside the arc of a disc that contains a single arc, with
its own disc inside that disc, changes the diagram only inside the disc. -/
theorem IsKinkedAt.changedInDisc (h : IsKinkedAt D D' i l w ρ s t)
    (hm : D.MeetsDisc c r (OnArc i a b) (InArc i a b)) (ha : a < l - w) (hb : l + w < b)
    (hball : Metric.ball (D i l) ρ ⊆ Metric.ball c r) :
    ChangedInDisc D D' c r (OnArc i a b) (InArc i a b) := by
  refine ⟨fun j u hu => h.eq_off j u fun hin => hu (hin.mono ha.le hb.le), hm, ?_, ?_⟩
  · intro j u
    by_cases hW : OnArc i (l - w) (l + w) j u
    · have h1 : D' j u ∈ Metric.ball c r := hball (h.apply_mem_ball hW)
      exact ⟨fun _ => (hW.inArc ha hb).onArc, fun _ => Metric.ball_subset_closedBall h1⟩
    · rw [(h.eq_off j u fun hin => hW hin.onArc).1]
      exact hm.1 j u
  · intro j u
    by_cases hW : OnArc i (l - w) (l + w) j u
    · have h1 : D' j u ∈ Metric.ball c r := hball (h.apply_mem_ball hW)
      exact ⟨fun _ => hW.inArc ha hb, fun _ => h1⟩
    · rw [(h.eq_off j u fun hin => hW hin.onArc).1]
      exact hm.2 j u

/-- The double points of an arc that contains the window of a kink: those of the old arc, which
are off the open window, and the double point of the kink. -/
theorem IsKinkedAt.arcSelfMeet_eq (h : IsKinkedAt D D' i l w ρ s t) (hab : b < a + 2 * Real.pi)
    (ha : a ≤ l - w) (hb : l + w ≤ b)
    (hold : ∀ q ∈ D.arcSelfMeet i a b, q.1 ∉ Ioo (l - w) (l + w) ∧ q.2 ∉ Ioo (l - w) (l + w)) :
    D'.arcSelfMeet i a b = insert (s, t) (D.arcSelfMeet i a b) := by
  have hin : ∀ u ∈ Icc a b, InArc i (l - w) (l + w) i u ↔ u ∈ Ioo (l - w) (l + w) :=
    fun u hu => inArc_iff_of_mem_Icc_of_subset hab ha hb hu
  have hsub : Icc (l - w) (l + w) ⊆ Icc a b := Icc_subset_Icc ha hb
  ext ⟨u, v⟩
  constructor
  · rintro ⟨hu, hv, huv, he⟩
    by_cases hu' : u ∈ Ioo (l - w) (l + w)
    · by_cases hv' : v ∈ Ioo (l - w) (l + w)
      · left
        have hmem : (u, v) ∈ D'.arcSelfMeet i (l - w) (l + w) :=
          ⟨Ioo_subset_Icc_self hu', Ioo_subset_Icc_self hv', huv, he⟩
        rw [h.selfMeet] at hmem
        exact hmem
      · exact absurd he (h.disjoint u hu' i v fun hin' => hv' ((hin v hv).1 hin'))
    · by_cases hv' : v ∈ Ioo (l - w) (l + w)
      · exact absurd he.symm (h.disjoint v hv' i u fun hin' => hu' ((hin u hu).1 hin'))
      · right
        have e1 := (h.eq_off i u fun hin' => hu' ((hin u hu).1 hin')).1
        have e2 := (h.eq_off i v fun hin' => hv' ((hin v hv).1 hin')).1
        exact ⟨hu, hv, huv, by rw [← e1, ← e2]; exact he⟩
  · rintro (hq | hq)
    · rw [Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      exact ⟨hsub h.fst_mem, hsub h.snd_mem, h.lt, h.apply_eq⟩
    · obtain ⟨hu', hv'⟩ := hold _ hq
      obtain ⟨hu, hv, huv, he⟩ := hq
      have e1 := (h.eq_off i u fun hin' => hu' ((hin u hu).1 hin')).1
      have e2 := (h.eq_off i v fun hin' => hv' ((hin v hv).1 hin')).1
      exact ⟨hu, hv, huv, by rw [e1, e2]; exact he⟩

/-- **A kink on a window is a first move**, in every round disc that meets the old diagram in a
single arc without double points containing the window in its interior, and that contains the
disc of the kink. -/
theorem IsKinkedAt.addsKink (h : IsKinkedAt D D' i l w ρ s t)
    (hm : D.MeetsDisc c r (OnArc i a b) (InArc i a b)) (h0 : D.arcSelfMeet i a b = ∅)
    (ha : a < l - w) (hb : l + w < b) (hball : Metric.ball (D i l) ρ ⊆ Metric.ball c r) :
    AddsKink D D' c r i a b s t := by
  refine ⟨h.changedInDisc hm ha hb hball, h0, ?_⟩
  rw [h.arcSelfMeet_eq (lt_add_two_pi_of_arcSelfMeet_eq_empty h0) ha.le hb.le
    (by rw [h0]; exact fun q hq => absurd hq (notMem_empty q)), h0]
  exact insert_empty_eq _

end OneArc

/-- A small round disc about a point of a diagram that is not a crossing meets the diagram in a
single short arc without double points: for every `η > 0` there are a radius `r > 0` and
parameters `a < l < b` within `η` of `l` such that the closed disc of radius `r` about `D i l`
contains exactly the arc `[a, b]` of the `i`-th circle, and this arc has no double point. -/
theorem exists_meetsDisc_of_notMem_crossings (D : PlaneDiagram n) (i : Fin n) (l : ℝ)
    (hl : D i l ∉ D.crossings) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, r < η ∧ ∃ a b, l - η < a ∧ a < l ∧ l < b ∧ b < l + η ∧
      D.MeetsDisc (D i l) r (OnArc i a b) (InArc i a b) ∧ D.arcSelfMeet i a b = ∅ := by
  have hpi := Real.two_le_pi
  -- near `l` the curve moves away from `D i l`
  obtain ⟨w₀, hw₀, hinner⟩ := exists_pos_forall_mul_inner_pos
    ((D.contDiff i).of_le (by exact_mod_cast le_top)) (D.deriv_ne_zero i l)
  set δ := min w₀ (min (η / 2) 1) with hδ
  have hδ0 : 0 < δ := lt_min hw₀ (lt_min (by linarith) one_pos)
  have hδw : δ ≤ w₀ := min_le_left _ _
  have hδη : δ ≤ η / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hcont : Continuous (D i) := (D.contDiff i).continuous
  have hdiff : ∀ τ, DifferentiableAt ℝ (D i) τ := fun τ =>
    ((D.contDiff i).differentiable (by simp)).differentiableAt
  -- far parameters stay away from `D i l`
  obtain ⟨R, hR, hnear⟩ := exists_pos_forall_mem_closedBall_near
    (fun j => (D.contDiff j).continuous) D.periodic (D i l) (fun _ : Unit => i) (fun _ => l)
    (fun j τ hτ => ⟨(), by
      by_contra hne
      exact hl (D.mem_crossings hτ.symm hne)⟩) hδ0
  -- the crossings stay away from `D i l`
  obtain ⟨ε, hε, hcross⟩ := Metric.isOpen_iff.1 D.finite_crossings.isClosed.isOpen_compl _ hl
  have hne : ∀ τ, |τ - l| ≤ δ → τ ≠ l → 0 < dist (D i τ) (D i l) := by
    intro τ hτ hτl
    rw [dist_pos]
    intro e
    have := hinner τ (hτ.trans hδw) hτl
    rw [e, sub_self, inner_zero_left, mul_zero] at this
    exact lt_irrefl _ this
  have h1 : 0 < dist (D i (l - δ)) (D i l) :=
    hne _ (by rw [show l - δ - l = -δ by ring, abs_neg, abs_of_pos hδ0]) (by linarith)
  have h2 : 0 < dist (D i (l + δ)) (D i l) :=
    hne _ (by rw [show l + δ - l = δ by ring, abs_of_pos hδ0]) (by linarith)
  set r := min (min (min R ε) (min (dist (D i (l - δ)) (D i l)) (dist (D i (l + δ)) (D i l))))
    η / 2 with hr
  set μ := min (min R ε) (min (dist (D i (l - δ)) (D i l)) (dist (D i (l + δ)) (D i l)))
    with hμ
  have hμ0 : 0 < μ := lt_min (lt_min hR hε) (lt_min h1 h2)
  have hrμ : r < μ := by
    have := min_le_left μ η
    have := lt_min hμ0 hη
    rw [hr]
    linarith
  have hrη : r < η := by
    have := min_le_right μ η
    have := lt_min hμ0 hη
    rw [hr]
    linarith
  have hr0 : 0 < r := by
    have := lt_min hμ0 hη
    rw [hr]
    positivity
  have hrR : r < R := hrμ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hrε : r < ε := hrμ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hr1 : r < dist (D i (l - δ)) (D i l) :=
    hrμ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr2 : r < dist (D i (l + δ)) (D i l) :=
    hrμ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- a smaller window on which the curve stays in the open disc
  obtain ⟨ρ', hρ', hρδ, hin⟩ : ∃ ρ' > 0, ρ' < δ ∧
      ∀ τ ∈ Icc (l - ρ') (l + ρ'), dist (D i τ) (D i l) < r := by
    have hev : ∀ᶠ τ in nhds l, dist (D i τ) (D i l) < r := by
      have hc : ContinuousAt (fun τ => dist (D i τ) (D i l)) l :=
        (hcont.dist continuous_const).continuousAt
      have h0 : dist (D i l) (D i l) < r := by rwa [dist_self]
      exact hc.eventually_lt continuousAt_const h0
    obtain ⟨θ, hθ, hθ'⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min θ δ / 2, by have := lt_min hθ hδ0; positivity, ?_, ?_⟩
    · linarith [min_le_right θ δ]
    · intro τ hτ
      apply hθ'
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hτ.1, hτ.2, min_le_left θ δ, lt_min hθ hδ0]
  have hanti : StrictAntiOn (fun τ => dist (D i τ) (D i l)) (Icc (l - δ) (l - ρ')) := by
    refine strictAntiOn_dist_of_inner_neg (fun τ _ => hdiff τ) fun τ hτ => ?_
    have hlt : τ - l < 0 := by linarith [hτ.2]
    have := hinner τ (by rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]) (by linarith)
    by_contra hnn
    exact absurd this (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hlt.le (not_lt.1 hnn)))
  have hmono : StrictMonoOn (fun τ => dist (D i τ) (D i l)) (Icc (l + ρ') (l + δ)) := by
    refine strictMonoOn_dist_of_inner_pos (fun τ _ => hdiff τ) fun τ hτ => ?_
    have hlt : 0 < τ - l := by linarith [hτ.1]
    have := hinner τ (by rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]) (by linarith)
    by_contra hnn
    exact absurd this (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hlt.le (not_lt.1 hnn)))
  obtain ⟨a, b, ha, hb, hbox1, hbox2⟩ := exists_Icc_dist_le_iff (γ := D i) (x₀ := D i l)
    (r := r) (m := l) (ρ := δ) (ρ' := ρ') hcont.continuousOn hρ'.le hρδ.le hanti hmono hin hr1 hr2
  have hsub : Icc a b ⊆ Icc (l - δ) (l + δ) :=
    Icc_subset_Icc ha.1.le hb.2.le
  have hab : b < a + 2 * Real.pi := by linarith [ha.1, hb.2]
  refine ⟨r, hr0, hrη, a, b, by linarith [ha.1], by linarith [ha.2], by linarith [hb.1],
    by linarith [hb.2], ?_, ?_⟩
  · refine D.meetsDisc_of_box (D i l) r i (l - δ) (l + δ) a b hsub
      (fun τ hτ => ⟨hbox1 τ hτ, hbox2 τ hτ⟩) fun j u hu => ?_
    by_contra hle
    have hmem : D j u ∈ Metric.closedBall (D i l) R :=
      Metric.mem_closedBall.2 ((not_lt.1 hle).trans hrR.le)
    obtain ⟨-, hij, k, hk⟩ := hnear j u hmem
    rw [abs_lt] at hk
    exact hu ⟨hij.symm, k, by linarith [hk.1], by linarith [hk.2]⟩
  · rw [eq_empty_iff_forall_notMem]
    rintro ⟨u, v⟩ ⟨hu, hv, huv, he⟩
    have hne' : ¬ SameParam i i u v := fun hsame =>
      huv.ne (eq_of_sameParam_of_mem_Icc hab hu hv hsame)
    have hcr : D i u ∈ D.crossings := D.mem_crossings he hne'
    have hd : dist (D i u) (D i l) ≤ r := (hbox1 u (hsub hu)).2 hu
    exact hcross (Metric.mem_ball.2 (hd.trans_lt hrε)) hcr

/-- **A small kink about a point that is not a crossing is a first move in a small disc.**  For
a point `D i l` of a diagram that is not a crossing and every `η > 0` there is a bound `ε > 0` such
that every kink added at `l` on a window of half length less than `ε`, in a disc of radius less
than `ε`, is a first Reidemeister move in a round disc about `D i l` of radius less than `η`, on
an arc within `η` of `l`. -/
theorem exists_pos_forall_addsKink (D : PlaneDiagram n) (i : Fin n) (l : ℝ)
    (hl : D i l ∉ D.crossings) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ (D' : PlaneDiagram n) (w ρ s t : ℝ), w < ε → ρ < ε →
      IsKinkedAt D D' i l w ρ s t →
      ∃ r a b, AddsKink D D' (D i l) r i a b s t ∧
        Metric.closedBall (D i l) r ⊆ Metric.ball (D i l) η ∧ l - η < a ∧ b < l + η := by
  obtain ⟨r, hr, hrη, a, b, ha', ha, hb, hb', hm, h0⟩ :=
    D.exists_meetsDisc_of_notMem_crossings i l hl hη
  refine ⟨min r (min (l - a) (b - l)), lt_min hr (lt_min (by linarith) (by linarith)), ?_⟩
  intro D' w ρ s t hw hρ h
  have hw1 : w < l - a := hw.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hw2 : w < b - l := hw.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨r, a, b, h.addsKink hm h0 (by linarith) (by linarith)
    (Metric.ball_subset_ball (hρ.le.trans (min_le_left _ _))),
    Metric.closedBall_subset_ball hrη, ha', hb'⟩

/-! ### A kink far from the disc of a move -/

section Far

variable {D D' Dk Dk' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
  {C O : Fin n → ℝ → Prop} {m : Fin n} {l w ρ s t s' t' : ℝ}

/-- **Two diagrams that differ inside a disc, with the same kink added outside the disc.**  Let
`D` and `D'` differ only inside a disc, and let `Dk` and `Dk'` be `D` and `D'` with a kink added
on the same window, in a disc disjoint from the disc of the change, the two new arcs over the
window being equal, with the same branch over.  Then `Dk` and `Dk'` agree with `D` and `D'` on
the arcs which the disc of the change contains, stay outside this disc elsewhere, and agree with
each other there: the hypotheses under which a move from `D` to `D'` in the disc is a move from
`Dk` to `Dk'`. -/
theorem ChangedInDisc.of_isKinkedAt (h : ChangedInDisc D D' c r C O)
    (hk : IsKinkedAt D Dk m l w ρ s t) (hk' : IsKinkedAt D' Dk' m l w ρ s' t')
    (hfar : ∀ x ∈ Metric.ball (D m l) ρ, x ∉ Metric.closedBall c r)
    (hagree : ∀ u ∈ Icc (l - w) (l + w), Dk' m u = Dk m u)
    (hover : Dk'.IsOver m s ↔ Dk.IsOver m s) :
    (∀ k u, C k u → Dk k u = D k u ∧ (Dk.IsOver k u ↔ D.IsOver k u) ∧
        Dk' k u = D' k u ∧ (Dk'.IsOver k u ↔ D'.IsOver k u)) ∧
      ∀ k u, ¬ C k u →
        Dk k u ∉ Metric.closedBall c r ∧ Dk' k u = Dk k u ∧ (Dk'.IsOver k u ↔ Dk.IsOver k u) := by
  -- the place of the kink is outside the disc
  have hl : ¬ C m l := fun hC =>
    hfar _ (Metric.mem_ball_self hk.radius_pos) ((h.2.1.1 m l).2 hC)
  have hcentre : D' m l = D m l := (h.1 m l fun hO => hl (h.2.1.closed_of_open hO)).1
  -- the two double points are the same
  have hst : (s, t) = (s', t') := by
    have hmem : (s, t) ∈ Dk'.arcSelfMeet m (l - w) (l + w) := by
      obtain ⟨h1, h2, h3, h4⟩ := hk.mem_arcSelfMeet
      exact ⟨h1, h2, h3, by rw [hagree s h1, hagree t h2]; exact h4⟩
    rw [hk'.selfMeet, mem_singleton_iff] at hmem
    exact hmem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst
  constructor
  · intro k u hC
    have h1 : ¬ OnArc m (l - w) (l + w) k u := fun hon =>
      hfar _ (hk.apply_mem_ball_old hon) ((h.2.1.1 k u).2 hC)
    have h2 : ¬ OnArc m (l - w) (l + w) k u := fun hon =>
      hfar _ (hcentre ▸ hk'.apply_mem_ball_old hon) ((h.2.2.1 k u).2 hC)
    have e1 := hk.eq_off k u fun hin => h1 hin.onArc
    have e2 := hk'.eq_off k u fun hin => h2 hin.onArc
    exact ⟨e1.1, e1.2, e2.1, e2.2⟩
  · intro k u hC
    have hO : ¬ O k u := fun hO => hC (h.2.1.closed_of_open hO)
    by_cases hW : InArc m (l - w) (l + w) k u
    · refine ⟨hfar _ (hk.apply_mem_ball hW.onArc), ?_, ?_⟩
      · obtain ⟨rfl, z, hz⟩ := hW
        rw [← (Dk'.periodic k).int_mul z u, ← (Dk.periodic k).int_mul z u]
        exact hagree _ (Ioo_subset_Icc_self hz)
      · obtain ⟨rfl, z, hz⟩ := hW
        have hsame : SameParam k k u (u + z * (2 * Real.pi)) := ⟨rfl, -z, by push_cast; ring⟩
        rw [Dk'.over_iff_of_sameParam hsame, Dk.over_iff_of_sameParam hsame, hk'.isOver_iff hz,
          hk.isOver_iff hz, hover]
    · have e1 := hk.eq_off k u hW
      have e2 := hk'.eq_off k u hW
      have e3 := h.1 k u hO
      refine ⟨?_, by rw [e2.1, e3.1, e1.1], by rw [e2.2, e3.2, e1.2]⟩
      rw [e1.1]
      exact fun hb => hC ((h.2.1.1 k u).1 hb)

/-- **A kink far from the disc of a framed first move does not disturb the move.** -/
theorem AddsTwoCurls.of_isKinkedAt {i : Fin n} {a b : ℝ} {p q : ℝ × ℝ}
    (h : AddsTwoCurls D D' c r i a b p q) (hk : IsKinkedAt D Dk m l w ρ s t)
    (hk' : IsKinkedAt D' Dk' m l w ρ s' t')
    (hfar : ∀ x ∈ Metric.ball (D m l) ρ, x ∉ Metric.closedBall c r)
    (hagree : ∀ u ∈ Icc (l - w) (l + w), Dk' m u = Dk m u)
    (hover : Dk'.IsOver m s ↔ Dk.IsOver m s) : AddsTwoCurls Dk Dk' c r i a b p q := by
  obtain ⟨hE, hout⟩ := h.1.of_isKinkedAt hk hk' hfar hagree hover
  exact h.congr hE hout

/-- **A kink far from the disc of a second move does not disturb the move.** -/
theorem AddsBigon.of_isKinkedAt {i j : Fin n} {a b a' b' : ℝ} {p q : ℝ × ℝ}
    (h : AddsBigon D D' c r i j a b a' b' p q) (hk : IsKinkedAt D Dk m l w ρ s t)
    (hk' : IsKinkedAt D' Dk' m l w ρ s' t')
    (hfar : ∀ x ∈ Metric.ball (D m l) ρ, x ∉ Metric.closedBall c r)
    (hagree : ∀ u ∈ Icc (l - w) (l + w), Dk' m u = Dk m u)
    (hover : Dk'.IsOver m s ↔ Dk.IsOver m s) : AddsBigon Dk Dk' c r i j a b a' b' p q := by
  obtain ⟨hE, hout⟩ := h.1.of_isKinkedAt hk hk' hfar hagree hover
  exact h.congr hE hout

/-- **A kink far from the disc of a third move does not disturb the move.** -/
theorem SlidesTriangle.of_isKinkedAt {i j k : Fin n} {a b a' b' a'' b'' : ℝ}
    {x y z x' y' z' : ℝ × ℝ}
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z')
    (hk : IsKinkedAt D Dk m l w ρ s t) (hk' : IsKinkedAt D' Dk' m l w ρ s' t')
    (hfar : ∀ x ∈ Metric.ball (D m l) ρ, x ∉ Metric.closedBall c r)
    (hagree : ∀ u ∈ Icc (l - w) (l + w), Dk' m u = Dk m u)
    (hover : Dk'.IsOver m s ↔ Dk.IsOver m s) :
    SlidesTriangle Dk Dk' c r i j k a b a' b' a'' b'' x y z x' y' z' := by
  obtain ⟨hE, hout⟩ := h.changedInDisc.of_isKinkedAt hk hk' hfar hagree hover
  exact h.congr hE hout

end Far

/-! ### Places for a kink -/

/-- On every interval of parameters of a circle there is one whose image is not a crossing. -/
theorem exists_mem_Ioo_notMem_crossings (D : PlaneDiagram n) (i : Fin n) {a b : ℝ}
    (hab : a < b) : ∃ l ∈ Ioo a b, D i l ∉ D.crossings := by
  by_contra hall
  have hall' : ∀ u ∈ Ioo a b, D i u ∈ D.crossings := fun u hu =>
    by_contra fun hcr => hall ⟨u, hu, hcr⟩
  have hconst : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, D i x = D i y := fun x hx y hy =>
    isPreconnected_Ioo.constant_of_mapsTo D.finite_crossings.isDiscrete
      (D.contDiff i).continuous.continuousOn hall' hx hy
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hev : D i =ᶠ[nhds ((a + b) / 2)] fun _ => D i ((a + b) / 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds hmid] with u hu
    exact hconst u hu _ hmid
  have hd : deriv (D i) ((a + b) / 2) = 0 := by
    rw [hev.deriv_eq]
    exact deriv_const _ _
  exact D.deriv_ne_zero i _ hd

/-- Just before an arc shorter than the circle there is a parameter that is not on the arc and
not in a given closed set that does not contain the first end point of the arc. -/
theorem exists_not_onArc_notMem {i : Fin n} {a b : ℝ} (hab : b < a + 2 * Real.pi) {T : Set ℝ}
    (hT : IsClosed T) (ha : a ∉ T) : ∃ u, ¬ OnArc i a b i u ∧ u ∉ T := by
  have hpi := Real.pi_pos
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hT.isOpen_compl a ha
  have hmin : 0 < min ε (a + 2 * Real.pi - b) := lt_min hε (by linarith)
  have h1 := min_le_left ε (a + 2 * Real.pi - b)
  have h2 := min_le_right ε (a + 2 * Real.pi - b)
  refine ⟨a - min ε (a + 2 * Real.pi - b) / 2, ?_, ?_⟩
  · rintro ⟨-, k, hk⟩
    rcases le_or_gt k 0 with hk0 | hk0
    · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
      have : (k : ℝ) * (2 * Real.pi) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk' (by positivity)
      linarith [hk.1]
    · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      have : 2 * Real.pi ≤ (k : ℝ) * (2 * Real.pi) := by nlinarith
      linarith [hk.2]
  · refine hsub ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith

section Outside

variable {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- Some point of the circle of a framed first move is mapped outside the closed disc. -/
theorem AddsTwoCurls.exists_notMem_closedBall {i : Fin n} {a b : ℝ} {p q : ℝ × ℝ}
    (h : AddsTwoCurls D D' c r i a b p q) : ∃ u, D i u ∉ Metric.closedBall c r := by
  obtain ⟨u, hu, -⟩ := exists_not_onArc_notMem (i := i) h.lt_add_two_pi isClosed_empty
    (notMem_empty a)
  exact ⟨u, fun hb => hu ((h.1.2.1.1 i u).1 hb)⟩

/-- Some point of the circle of the upper strand of a second move is mapped outside the closed
disc. -/
theorem AddsBigon.exists_notMem_closedBall {i j : Fin n} {a b a' b' : ℝ} {p q : ℝ × ℝ}
    (h : AddsBigon D D' c r i j a b a' b' p q) : ∃ u, D i u ∉ Metric.closedBall c r := by
  have hab : a ≤ b := (h.fst_mem_arcMeet.1.1).trans h.fst_mem_arcMeet.1.2
  have ha : a ∉ {u : ℝ | OnArc j a' b' i u} := by
    intro hon
    obtain ⟨v, hv, hsame⟩ := OnArc.exists_sameParam hon
    exact h.not_sameParam ⟨le_rfl, hab⟩ hv hsame
  obtain ⟨u, hu, hu'⟩ := exists_not_onArc_notMem (i := i) h.lt_add_two_pi
    (isClosed_setOf_onArc j i h.lt_add_two_pi') ha
  refine ⟨u, fun hb => ?_⟩
  rcases (h.1.2.1.1 i u).1 hb with hC | hC
  · exact hu hC
  · exact hu' hC

/-- Some point of the circle of the top strand of a third move is mapped outside the closed
disc. -/
theorem SlidesTriangle.exists_notMem_closedBall {i j k : Fin n} {a b a' b' a'' b'' : ℝ}
    {x y z x' y' z' : ℝ × ℝ}
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    ∃ u, D i u ∉ Metric.closedBall c r := by
  have hx := h.2.1.mem_top_middle
  have hy := h.2.1.mem_top_bottom
  have hab : a ≤ b := hx.1.1.trans hx.1.2
  have hbot : b'' < a'' + 2 * Real.pi := lt_add_two_pi_of_arcSelfMeet_eq_empty h.2.1.2.2.2.1
  have ha : a ∉ {u : ℝ | OnArc j a' b' i u} ∪ {u : ℝ | OnArc k a'' b'' i u} := by
    rintro (hon | hon)
    · obtain ⟨v, hv, hsame⟩ := OnArc.exists_sameParam hon
      have hmem : (a, v) ∈ D.arcMeet i a b j a' b' :=
        ⟨⟨le_rfl, hab⟩, hv, D.apply_eq_of_sameParam hsame⟩
      rw [h.2.1.2.2.2.2.1, mem_singleton_iff] at hmem
      exact h.not_sameParam_top_middle (hmem ▸ hsame)
    · obtain ⟨v, hv, hsame⟩ := OnArc.exists_sameParam hon
      have hmem : (a, v) ∈ D.arcMeet i a b k a'' b'' :=
        ⟨⟨le_rfl, hab⟩, hv, D.apply_eq_of_sameParam hsame⟩
      rw [h.2.1.2.2.2.2.2.1, mem_singleton_iff] at hmem
      exact h.not_sameParam_top_bottom (hmem ▸ hsame)
  obtain ⟨u, hu, hu'⟩ := exists_not_onArc_notMem (i := i) h.top_lt_add_two_pi
    ((isClosed_setOf_onArc j i h.middle_lt_add_two_pi).union (isClosed_setOf_onArc k i hbot)) ha
  refine ⟨u, fun hb => ?_⟩
  rcases (h.2.1.1.1 i u).1 hb with hC | hC | hC
  · exact hu hC
  · exact hu' (Or.inl hC)
  · exact hu' (Or.inr hC)

/-- **A place for a kink outside the disc of a change.**  If two diagrams differ only inside a
disc and some point of the `m`-th circle is mapped outside the closed disc, then there is a
parameter `l` of this circle whose image lies outside the closed disc and is a crossing of
neither diagram; near `l` the two diagrams agree. -/
theorem ChangedInDisc.exists_place {C O : Fin n → ℝ → Prop} (h : ChangedInDisc D D' c r C O)
    {m : Fin n} {u₀ : ℝ} (hu₀ : D m u₀ ∉ Metric.closedBall c r) :
    ∃ l, D m l ∉ Metric.closedBall c r ∧ D m l ∉ D.crossings ∧ D' m l ∉ D'.crossings ∧
      ∀ᶠ u in nhds l, D' m u = D m u := by
  have hopen : IsOpen {u : ℝ | D m u ∉ Metric.closedBall c r} :=
    (Metric.isClosed_closedBall.preimage (D.contDiff m).continuous).isOpen_compl
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hopen u₀ hu₀
  obtain ⟨l, hl, hcr⟩ := D.exists_mem_Ioo_notMem_crossings m (show u₀ - ε < u₀ + ε by linarith)
  have hlout : D m l ∉ Metric.closedBall c r := hsub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hl.1, hl.2])
  have hO : ∀ u, D m u ∉ Metric.closedBall c r → ¬ O m u := fun u hu hO =>
    hu (Metric.ball_subset_closedBall ((h.2.1.2 m u).2 hO))
  refine ⟨l, hlout, hcr, ?_, ?_⟩
  · rw [(h.1 m l (hO l hlout)).1,
      h.mem_crossings_iff fun hb => hlout (Metric.ball_subset_closedBall hb)]
    exact hcr
  · filter_upwards [hopen.mem_nhds hlout] with u hu
    exact (h.1 m u (hO u hu)).1

end Outside

/-! ### Kinks of knot diagrams up to the framed moves -/

section Knot

variable (C : Bool × Bool → PlaneDiagram 1 → PlaneDiagram 1 → Prop)

/-- A point of a knot diagram that is the image of a single point of the circle is not a
crossing. -/
theorem notMem_crossings_of_forall_eq {D : PlaneDiagram 1} {l : ℝ}
    (hl : ∀ t, D 0 t = D 0 l → ∃ k : ℤ, t - l = k * (2 * Real.pi)) : D 0 l ∉ D.crossings := by
  rintro ⟨i, j, s, t, hs, ht, hne⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  obtain ⟨k₁, hk₁⟩ := hl s hs
  obtain ⟨k₂, hk₂⟩ := hl t ht
  exact hne ⟨rfl, k₁ - k₂, by push_cast; linarith⟩

/-- **Kinks on windows give first moves in small discs.**  Suppose that a relation `C τ` between
knot diagrams contains, for every diagram `D`, every place `l` that is not a crossing and every
bound `ε`, a diagram that is `D` with a kink of the oriented form `τ` added at `l` on a window
and in a disc smaller than `ε`.  Then it contains, for every such place and every `ρ > 0`, a
diagram that differs from `D` by a first move of the form `τ` in a round disc inside the disc of
radius `ρ` about `D 0 l`, on an arc within `ρ` of `l`. -/
theorem exists_curled_addsKink
    (hK : ∀ (τ : Bool × Bool) (D : PlaneDiagram 1) (l : ℝ), D 0 l ∉ D.crossings → ∀ ε > 0,
      ∃ (D' : PlaneDiagram 1) (w ρ s t : ℝ), w < ε ∧ ρ < ε ∧ D.IsKinkedAt D' 0 l w ρ s t ∧
        (τ.1 = true ↔ planeDet (deriv (D' 0) s) (deriv (D' 0) t) < 0) ∧
        (τ.2 = true ↔ D'.IsOver 0 s) ∧ C τ D D')
    (τ : Bool × Bool) (D : PlaneDiagram 1) (l : ℝ)
    (hl : ∀ t, D 0 t = D 0 l → ∃ k : ℤ, t - l = k * (2 * Real.pi)) (ρ : ℝ) (hρ : ρ > 0) :
    ∃ (D' : PlaneDiagram 1) (c : EuclideanSpace ℝ (Fin 2)) (r a b s t : ℝ), C τ D D' ∧
      D.AddsKink D' c r 0 a b s t ∧
      (τ.1 = true ↔ planeDet (deriv (D' 0) s) (deriv (D' 0) t) < 0) ∧
      (τ.2 = true ↔ D'.IsOver 0 s) ∧
      Metric.closedBall c r ⊆ Metric.ball (D 0 l) ρ ∧ l - ρ < a ∧ b < l + ρ := by
  have hcr := notMem_crossings_of_forall_eq hl
  obtain ⟨ε, hε, hadd⟩ := D.exists_pos_forall_addsKink 0 l hcr hρ
  obtain ⟨D', w, ρ', s, t, hw, hρ', hk, hccw, hfo, hC⟩ := hK τ D l hcr ε hε
  obtain ⟨r, a, b, hak, hball, ha, hb⟩ := hadd D' w ρ' s t hw hρ' hk
  exact ⟨D', D 0 l, r, a, b, s, t, hC, hak, hccw, hfo, hball, ha, hb⟩

/-- **Every knot diagram has a kinked diagram that differs from it by a first move of the same
oriented form**, if the relation `C τ` contains first moves of the form `τ` in small discs about
every place that is not a crossing. -/
theorem exists_curled_isForwardMove
    (hK1 : ∀ (τ : Bool × Bool) (D : PlaneDiagram 1) (l : ℝ),
      (∀ t, D 0 t = D 0 l → ∃ k : ℤ, t - l = k * (2 * Real.pi)) → ∀ ρ > 0,
      ∃ (D' : PlaneDiagram 1) (c : EuclideanSpace ℝ (Fin 2)) (r a b s t : ℝ), C τ D D' ∧
        D.AddsKink D' c r 0 a b s t ∧
        (τ.1 = true ↔ planeDet (deriv (D' 0) s) (deriv (D' 0) t) < 0) ∧
        (τ.2 = true ↔ D'.IsOver 0 s) ∧
        Metric.closedBall c r ⊆ Metric.ball (D 0 l) ρ ∧ l - ρ < a ∧ b < l + ρ)
    (τ : Bool × Bool) (D : PlaneDiagram 1) :
    ∃ D', C τ D D' ∧ D.IsForwardMove (.inl τ) D' := by
  obtain ⟨l, -, hcr⟩ := D.exists_mem_Ioo_notMem_crossings 0 (zero_lt_one' ℝ)
  have hl : ∀ t, D 0 t = D 0 l → ∃ k : ℤ, t - l = k * (2 * Real.pi) := by
    intro t ht
    by_contra hne
    exact hcr (ht ▸ D.mem_crossings ht fun hsame => hne hsame.2)
  obtain ⟨D', c, r, a, b, s, t, hC, hak, hccw, hfo, -, -, -⟩ := hK1 τ D l hl 1 one_pos
  obtain ⟨ccw, fo⟩ := τ
  exact ⟨D', hC, c, r, 0, a, b, s, t, hak, hccw, hfo⟩

/-- **The kinked diagrams of two knot diagrams that differ by a framed first, a second or a third
move are related by the framed moves.**  Suppose that a relation `C τ` between knot diagrams
contains, for any two diagrams `D`, `E` that agree near a place `l` which is a crossing of
neither, and every bound `ε`, a pair of diagrams `D'`, `E'` that are `D` and `E` with a kink added
at `l` on a common window, in a disc smaller than `ε`, the two new arcs over the window being
equal with the same branch over.  Then for every move from `D` to `E` of the three kinds there
are diagrams related to `D` and to `E` by `C τ` that differ by the same move: the kink is added
outside the disc of the move. -/
theorem exists_curled_of_move
    (hL : ∀ (τ : Bool × Bool) (D E : PlaneDiagram 1) (l : ℝ), D 0 l ∉ D.crossings →
      E 0 l ∉ E.crossings → (∀ᶠ u in nhds l, E 0 u = D 0 u) → ∀ ε > 0,
      ∃ (D' E' : PlaneDiagram 1) (w ρ s t s' t' : ℝ), ρ < ε ∧ D.IsKinkedAt D' 0 l w ρ s t ∧
        E.IsKinkedAt E' 0 l w ρ s' t' ∧ (∀ u ∈ Icc (l - w) (l + w), E' 0 u = D' 0 u) ∧
        (E'.IsOver 0 s ↔ D'.IsOver 0 s) ∧ C τ D D' ∧ C τ E E')
    (τ : Bool × Bool) {D E : PlaneDiagram 1} (h : D.IsFOmega1 E ∨ D.IsOmega2 E ∨ D.IsOmega3 E) :
    ∃ D' E', C τ D D' ∧ C τ E E' ∧ D'.FramedReidemeisterEquivalent E' := by
  -- kinks outside the disc of a change
  have core : ∀ (X Y : PlaneDiagram 1) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
      (P O : Fin 1 → ℝ → Prop), ChangedInDisc X Y c r P O →
      (∃ u, X 0 u ∉ Metric.closedBall c r) →
      ∃ (Xk Yk : PlaneDiagram 1) (l w ρ s t s' t' : ℝ), X.IsKinkedAt Xk 0 l w ρ s t ∧
        Y.IsKinkedAt Yk 0 l w ρ s' t' ∧
        (∀ x ∈ Metric.ball (X 0 l) ρ, x ∉ Metric.closedBall c r) ∧
        (∀ u ∈ Icc (l - w) (l + w), Yk 0 u = Xk 0 u) ∧ (Yk.IsOver 0 s ↔ Xk.IsOver 0 s) ∧
        C τ X Xk ∧ C τ Y Yk := by
    rintro X Y c r P O hch ⟨u₀, hu₀⟩
    obtain ⟨l, hlout, hcr, hcr', hev⟩ := hch.exists_place hu₀
    have hε : 0 < dist (X 0 l) c - r := by
      rw [Metric.mem_closedBall, not_le] at hlout
      linarith
    obtain ⟨Xk, Yk, w, ρ, s, t, s', t', hρ, hk, hk', hag, hov, hC, hC'⟩ :=
      hL τ X Y l hcr hcr' hev _ hε
    refine ⟨Xk, Yk, l, w, ρ, s, t, s', t', hk, hk', ?_, hag, hov, hC, hC'⟩
    intro x hx hxc
    rw [Metric.mem_ball] at hx
    rw [Metric.mem_closedBall] at hxc
    have := dist_triangle (X 0 l) x c
    rw [dist_comm (X 0 l) x] at this
    linarith
  have hrel : ∀ {X Y : PlaneDiagram 1},
      (X.PlaneIsotopic Y ∨ X.IsFOmega1 Y ∨ X.IsOmega2 Y ∨ X.IsOmega3 Y) →
      X.FramedReidemeisterEquivalent Y := fun hXY => Relation.EqvGen.rel _ _ hXY
  rcases h with (⟨c, r, i, a, b, p, q, hm⟩ | ⟨c, r, i, a, b, p, q, hm⟩) |
    (⟨c, r, i, j, a, b, a', b', p, q, hm⟩ | ⟨c, r, i, j, a, b, a', b', p, q, hm⟩) |
    ⟨c, r, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', hm⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨Dk, Ek, l, w, ρ, s, t, s', t', hk, hk', hfar, hag, hov, hC, hC'⟩ :=
      core D E c r _ _ hm.1 hm.exists_notMem_closedBall
    exact ⟨Dk, Ek, hC, hC', hrel (Or.inr (Or.inl (Or.inl
      ⟨c, r, 0, a, b, p, q, hm.of_isKinkedAt hk hk' hfar hag hov⟩)))⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨Ek, Dk, l, w, ρ, s, t, s', t', hk, hk', hfar, hag, hov, hC, hC'⟩ :=
      core E D c r _ _ hm.1 hm.exists_notMem_closedBall
    exact ⟨Dk, Ek, hC', hC, hrel (Or.inr (Or.inl (Or.inr
      ⟨c, r, 0, a, b, p, q, hm.of_isKinkedAt hk hk' hfar hag hov⟩)))⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨Dk, Ek, l, w, ρ, s, t, s', t', hk, hk', hfar, hag, hov, hC, hC'⟩ :=
      core D E c r _ _ hm.1 hm.exists_notMem_closedBall
    exact ⟨Dk, Ek, hC, hC', hrel (Or.inr (Or.inr (Or.inl (Or.inl
      ⟨c, r, 0, j, a, b, a', b', p, q, hm.of_isKinkedAt hk hk' hfar hag hov⟩))))⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨Ek, Dk, l, w, ρ, s, t, s', t', hk, hk', hfar, hag, hov, hC, hC'⟩ :=
      core E D c r _ _ hm.1 hm.exists_notMem_closedBall
    exact ⟨Dk, Ek, hC', hC, hrel (Or.inr (Or.inr (Or.inl (Or.inr
      ⟨c, r, 0, j, a, b, a', b', p, q, hm.of_isKinkedAt hk hk' hfar hag hov⟩))))⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨Dk, Ek, l, w, ρ, s, t, s', t', hk, hk', hfar, hag, hov, hC, hC'⟩ :=
      core D E c r _ _ hm.changedInDisc hm.exists_notMem_closedBall
    exact ⟨Dk, Ek, hC, hC', hrel (Or.inr (Or.inr (Or.inr
      ⟨c, r, 0, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z',
        hm.of_isKinkedAt hk hk' hfar hag hov⟩)))⟩

end Knot

/-! ### The algebra of the trade -/

/-- The sign of the crossing of a kink of the oriented form `(ccw, firstOver)`: it is `1` when
the loop turns counterclockwise and its second passage is the overcrossing, or the loop turns
clockwise and its first passage is the overcrossing, and `-1` otherwise. -/
def kinkSign (ccw firstOver : Bool) : ℤ := if firstOver = !ccw then 1 else -1

/-- Changing which passage of a kink is the overcrossing changes the sign of its crossing. -/
theorem kinkSign_not_right (ccw firstOver : Bool) :
    kinkSign ccw (!firstOver) = -kinkSign ccw firstOver := by
  cases ccw <;> cases firstOver <;> simp [kinkSign]

/-- A first move of the oriented form `(ccw, firstOver)` changes the writhe by the sign of its
kink. -/
theorem IsForwardMove.writhe_inl {ccw firstOver : Bool} {D D' : PlaneDiagram n}
    (h : D.IsForwardMove (.inl (ccw, firstOver)) D') :
    D'.writhe = D.writhe + kinkSign ccw firstOver := by
  obtain ⟨c, r, i, a, b, s, t, hk, hccw, hfo⟩ := h
  have hne : ¬ SameParam i i s t := fun hsame =>
    hk.lt.ne (eq_of_sameParam_of_mem_Icc hk.lt_add_two_pi (Ioo_subset_Icc_self hk.mem_Ioo.1)
      (Ioo_subset_Icc_self hk.mem_Ioo.2) hsame)
  have hd := D'.planeDet_deriv_ne_zero hk.apply_eq hne
  rw [hk.writhe_eq, hk.localWrithe_apply]
  congr 1
  have hpos : 0 < planeDet (deriv (D' i) s) (deriv (D' i) t) ↔ ccw = false := by
    constructor
    · intro h0
      by_contra hc
      have hc' : ccw = true := by simpa using hc
      exact absurd (hccw.1 hc') (not_lt.2 h0.le)
    · intro hc
      have h0 : ¬ planeDet (deriv (D' i) s) (deriv (D' i) t) < 0 := fun h0 => by
        have h1 := hccw.2 h0
        rw [hc] at h1
        exact Bool.false_ne_true h1
      exact lt_of_le_of_ne (not_lt.1 h0) (Ne.symm hd)
  have hO : D'.IsOver i s ↔ firstOver = true := hfo.symm
  simp only [hO, hpos]
  cases ccw <;> cases firstOver <;> simp [kinkSign]

section Trade

variable (C : Bool × Bool → PlaneDiagram 1 → PlaneDiagram 1 → Prop)

/-- A relation `C τ` between knot diagrams (`C τ D D'`: the diagram `D'` is `D` with a kink of
the form `τ` added) is well defined on the classes of the framed moves, as soon as every diagram
is related to some diagram, any two diagrams related to one diagram are equivalent, and for every
generating step from `D` to `E` some diagram related to `D` is equivalent to some diagram related
to `E`. -/
theorem curled_wellDefined (hex : ∀ τ D, ∃ D', C τ D D')
    (hslide : ∀ τ D D' D'', C τ D D' → C τ D D'' → D'.FramedReidemeisterEquivalent D'')
    (hgen : ∀ τ D E, (D.PlaneIsotopic E ∨ D.IsFOmega1 E ∨ D.IsOmega2 E ∨ D.IsOmega3 E) →
      ∃ D' E', C τ D D' ∧ C τ E E' ∧ D'.FramedReidemeisterEquivalent E')
    (τ : Bool × Bool) {D E D' E' : PlaneDiagram 1} (hD : C τ D D') (hE : C τ E E')
    (h : D.FramedReidemeisterEquivalent E) : D'.FramedReidemeisterEquivalent E' := by
  have key : ∀ D E : PlaneDiagram 1, D.FramedReidemeisterEquivalent E →
      ∀ D' E', C τ D D' → C τ E E' → D'.FramedReidemeisterEquivalent E' := by
    intro D E h
    unfold FramedReidemeisterEquivalent at h
    induction h with
    | rel D E hDE =>
      intro D' E' hD hE
      obtain ⟨D₀, E₀, hD₀, hE₀, h₀⟩ := hgen τ D E hDE
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ (hslide τ D D' D₀ hD hD₀) h₀)
        (hslide τ E E₀ E' hE₀ hE)
    | refl D => exact fun D' E' hD hE => hslide τ D D' E' hD hE
    | symm D E _ ih => exact fun D' E' hD hE => Relation.EqvGen.symm _ _ (ih E' D' hE hD)
    | trans D E F _ _ ih₁ ih₂ =>
      intro D' F' hD hF
      obtain ⟨E', hE⟩ := hex τ E
      exact Relation.EqvGen.trans _ _ _ (ih₁ D' E' hD hE) (ih₂ E' F' hE hF)
  exact key D E h D' E' hD hE

/-- **The trade of first moves for framed first moves.**  Let `C τ` be a relation between knot
diagrams (`C τ D D'`: the diagram `D'` is `D` with a kink of the oriented form `τ` added) such
that

* it is well defined on the classes of the framed moves;
* every diagram has a related diagram that differs from it by a first move of the form `τ`;
* if `D'` is `D` after a first move of the form `(ccw, firstOver)`, then some diagram related to
  `D'` by `C (ccw, !firstOver)` is equivalent to `D` (the two kinks make a framed first move);
* two kinks of opposite turning senses and the same first passage cancel, on some diagram of
  the class of every diagram.

If moreover the second and third moves keep the writhe, then two diagrams that are related by
oriented Reidemeister moves and have the same writhe are related by framed first moves and second
and third moves. -/
theorem framedReidemeisterEquivalent_of_curled
    (hwell : ∀ τ D E D' E', C τ D D' → C τ E E' → D.FramedReidemeisterEquivalent E →
      D'.FramedReidemeisterEquivalent E')
    (hkink : ∀ τ (D : PlaneDiagram 1), ∃ D', C τ D D' ∧ D.IsForwardMove (.inl τ) D')
    (hfirst : ∀ ccw firstOver (D D' : PlaneDiagram 1),
      D.IsForwardMove (.inl (ccw, firstOver)) D' →
      ∃ D'', C (ccw, !firstOver) D' D'' ∧ D.FramedReidemeisterEquivalent D'')
    (hcancel : ∀ ccw firstOver (D : PlaneDiagram 1), ∃ D₀ D₁ D₂,
      D.FramedReidemeisterEquivalent D₀ ∧ C (ccw, firstOver) D₀ D₁ ∧
        C (!ccw, firstOver) D₁ D₂ ∧ D₂.FramedReidemeisterEquivalent D₀)
    (hw2 : ∀ D D' : PlaneDiagram 1, D.IsOmega2 D' → D'.writhe = D.writhe)
    (hw3 : ∀ D D' : PlaneDiagram 1, D.IsOmega3 D' → D'.writhe = D.writhe)
    {D D' : PlaneDiagram 1} (h : D.OrientedReidemeisterEquivalent D')
    (hw : D.writhe = D'.writhe) : D.FramedReidemeisterEquivalent D' := by
  classical
  let S : Setoid (PlaneDiagram 1) :=
    ⟨FramedReidemeisterEquivalent, Relation.EqvGen.is_equivalence _⟩
  -- the action of a kink on the classes
  let s : Bool × Bool → Quotient S → Quotient S := fun τ =>
    Quotient.lift (fun D => Quotient.mk S (hkink τ D).choose) (fun D E hDE =>
      Quotient.sound (hwell τ D E _ _ (hkink τ D).choose_spec.1 (hkink τ E).choose_spec.1 hDE))
  have hs : ∀ τ D D', C τ D D' → s τ (Quotient.mk S D) = Quotient.mk S D' := fun τ D D' hC =>
    Quotient.sound (hwell τ D D _ _ (hkink τ D).choose_spec.1 hC (Relation.EqvGen.refl D))
  have h1 : ∀ ccw fo q, s (!ccw, fo) (s (ccw, fo) q) = q := by
    intro ccw fo q
    induction q using Quotient.inductionOn with
    | _ D =>
      obtain ⟨D₀, D₁, D₂, h0, h1, h2, h3⟩ := hcancel ccw fo D
      have e0 : Quotient.mk S D = Quotient.mk S D₀ := Quotient.sound h0
      rw [e0, hs _ _ _ h1, hs _ _ _ h2]
      exact Quotient.sound h3
  have h2 : ∀ ccw fo q, s (ccw, !fo) (s (ccw, fo) q) = q := by
    intro ccw fo q
    induction q using Quotient.inductionOn with
    | _ D =>
      obtain ⟨D', hC, hm⟩ := hkink (ccw, fo) D
      obtain ⟨D'', hC', he⟩ := hfirst ccw fo D D' hm
      rw [hs _ _ _ hC, hs _ _ _ hC']
      exact (Quotient.sound he).symm
  -- the kinks act by the powers of one permutation
  let σ : Equiv.Perm (Quotient S) :=
    ⟨s (true, true), s (false, true), fun q => h1 true true q, fun q => h1 false true q⟩
  have hσ : ∀ ccw fo q, s (ccw, fo) q = (σ ^ (-kinkSign ccw fo)) q := by
    intro ccw fo q
    have e1 : ∀ q, s (true, true) q = σ q := fun q => rfl
    have e2 : ∀ q, s (false, true) q = σ⁻¹ q := fun q => rfl
    have e3 : ∀ q, s (true, false) q = σ⁻¹ q := by
      intro q
      have := h2 true true (σ⁻¹ q)
      rwa [e1, show σ (σ⁻¹ q) = q from σ.apply_symm_apply q] at this
    have e4 : ∀ q, s (false, false) q = σ q := by
      intro q
      have := h2 false true (σ q)
      rwa [e2, show σ⁻¹ (σ q) = q from σ.symm_apply_apply q] at this
    cases ccw <;> cases fo
    · rw [e4]; simp [kinkSign]
    · rw [e2]; simp [kinkSign]
    · rw [e3]; simp [kinkSign]
    · rw [e1]; simp [kinkSign]
  -- the invariant of the oriented moves, applied forwards
  have step : ∀ (τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool) (D D' : PlaneDiagram 1),
      D.IsForwardMove τ D' →
      (σ ^ D.writhe) (Quotient.mk S D) = (σ ^ D'.writhe) (Quotient.mk S D') := by
    intro τ D D' hτ
    rcases τ with ⟨ccw, fo⟩ | ⟨par, fp⟩ | ⟨tm, tb, mb⟩
    · obtain ⟨D'', hC, he⟩ := hfirst ccw fo D D' hτ
      have e : Quotient.mk S D = (σ ^ kinkSign ccw fo) (Quotient.mk S D') := by
        rw [Quotient.sound he, ← hs _ _ _ hC, hσ, kinkSign_not_right, neg_neg]
      rw [hτ.writhe_inl, e, zpow_add, Equiv.Perm.mul_apply]
    · obtain ⟨c, r, i, j, a, b, a', b', p, q, hb, -, -⟩ := hτ
      have hm : D.IsOmega2 D' := Or.inl ⟨c, r, i, j, a, b, a', b', p, q, hb⟩
      rw [hw2 D D' hm]
      exact congrArg _ (Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inl hm)))))
    · obtain ⟨c, r, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', ht, -, -, -⟩ := hτ
      have hm : D.IsOmega3 D' :=
        ⟨c, r, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', ht⟩
      rw [hw3 D D' hm]
      exact congrArg _ (Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr hm)))))
  -- the invariant of the oriented moves
  have key : ∀ D D' : PlaneDiagram 1, D.OrientedReidemeisterEquivalent D' →
      (σ ^ D.writhe) (Quotient.mk S D) = (σ ^ D'.writhe) (Quotient.mk S D') := by
    intro D D' h
    unfold OrientedReidemeisterEquivalent at h
    induction h with
    | rel D D' hDD' =>
      rcases hDD' with hiso | ⟨τ, hτ | hτ⟩
      · rw [hiso.writhe_eq]
        exact congrArg _ (Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl hiso)))
      · exact step τ D D' hτ
      · exact (step τ D' D hτ).symm
    | refl D => rfl
    | symm D D' _ ih => exact ih.symm
    | trans D D' D'' _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have e := key D D' h
  rw [hw] at e
  exact Quotient.exact ((σ ^ D'.writhe).injective e)

end Trade

end PlaneDiagram

end Diagram
