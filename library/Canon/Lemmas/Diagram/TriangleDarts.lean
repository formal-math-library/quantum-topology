/-
The darts of two codes placed on the two diagrams of a third Reidemeister move.
-/
import Canon.Lemmas.Diagram.PresentsTriangle

/-!
# The darts of a third move on plane diagrams

Let codes be placed on the two diagrams of a third move.  The darts correspond one to one: a dart
goes to the dart at the crossing of the same two branches on the same branch in the same
direction.  This respects the rotation and the layers.

A single arc of the move is described by `Diagram.PlaneDiagram.IsSlidArc`: in the first diagram it
meets crossings at the parameters `p` and `q`, in the second, in the opposite order, at `p'` and
`q'`, and it has no other crossing.  A curve that leaves the disc from `p` away from `q` does so
from `q'` after the move, with no crossing on the way.

## Main results

* `Diagram.PD.IsMarking.pullback`: a marking on a diagram with renumbered components.
* `Diagram.PlaneDiagram.SlidesTriangle.isSlidArc_top` and its two companions.
* `Diagram.PlaneDiagram.SlidesTriangle.notMem_crossings_of_slid`: the way out after the move.
* `Diagram.PD.IsMarking.exists_slid_darts`: the correspondence of the darts.
-/

open Set

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- The stretch `[α, β]` of the `l`-th curve lies in a disc, is left by the curve at both ends,
and has exactly the crossings at `p`, `q` in the first diagram and at `p'`, `q'`, in the opposite
order, in the second. -/
structure IsSlidArc (D D' : PlaneDiagram n) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (l : Fin n)
    (α β p q p' q' : ℝ) : Prop where
  /-- The four parameters are inside the stretch. -/
  mem : (p ∈ Ioo α β ∧ q ∈ Ioo α β) ∧ p' ∈ Ioo α β ∧ q' ∈ Ioo α β
  /-- The order is reversed. -/
  order : p < q ∧ q' < p' ∨ q < p ∧ p' < q'
  /-- The stretch is in the disc. -/
  mem_closedBall : ∀ v ∈ Icc α β, D l v ∈ Metric.closedBall c r
  /-- The curve is outside the disc just after the stretch. -/
  exists_gt : ∀ v, β < v → ∃ t ∈ Ioo β v, D l t ∉ Metric.closedBall c r
  /-- The curve is outside the disc just before the stretch. -/
  exists_lt : ∀ v, v < α → ∃ t ∈ Ioo v α, D l t ∉ Metric.closedBall c r
  /-- The parameters are those of crossings. -/
  mem_crossings : (D l p ∈ D.crossings ∧ D l q ∈ D.crossings) ∧
    D' l p' ∈ D'.crossings ∧ D' l q' ∈ D'.crossings
  /-- The first diagram has no other crossing on the stretch. -/
  notMem_crossings : ∀ v ∈ Icc α β, v ≠ p → v ≠ q → D l v ∉ D.crossings
  /-- The second diagram has no other crossing on the stretch. -/
  notMem_crossings' : ∀ v ∈ Icc α β, v ≠ p' → v ≠ q' → D' l v ∉ D'.crossings

namespace IsSlidArc

variable {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {l : Fin n}
  {α β p q p' q' : ℝ} (h : IsSlidArc D D' c r l α β p q p' q')
include h

/-- The two crossings may be exchanged. -/
theorem symm : IsSlidArc D D' c r l α β q p q' p' :=
  ⟨⟨h.mem.1.symm, h.mem.2.symm⟩, h.order.symm, h.mem_closedBall, h.exists_gt, h.exists_lt,
    ⟨h.mem_crossings.1.symm, h.mem_crossings.2.symm⟩,
    fun v hv h₁ h₂ => h.notMem_crossings v hv h₂ h₁,
    fun v hv h₁ h₂ => h.notMem_crossings' v hv h₂ h₁⟩

theorem ne : p ≠ q := by
  rcases h.order with ⟨e, -⟩ | ⟨e, -⟩
  exacts [e.ne, e.ne']

theorem ne' : p' ≠ q' := by
  rcases h.order with ⟨-, e⟩ | ⟨-, e⟩
  exacts [e.ne', e.ne]

theorem lt_iff : p < q ↔ q' < p' := by
  rcases h.order with ⟨e, e'⟩ | ⟨e, e'⟩
  exacts [iff_of_true e e', iff_of_false (lt_asymm e) (lt_asymm e')]

/-- Between the two crossings the second diagram has none. -/
theorem notMem_crossings'_between {v : ℝ} (hv : p' < v ∧ v < q' ∨ q' < v ∧ v < p') :
    D' l v ∉ D'.crossings := by
  have hp := h.mem.2.1
  have hq := h.mem.2.2
  rcases hv with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact h.notMem_crossings' v ⟨hp.1.le.trans h₁.le, h₂.le.trans hq.2.le⟩ h₁.ne' h₂.ne
  · exact h.notMem_crossings' v ⟨by linarith [hq.1], h₂.le.trans hp.2.le⟩ h₂.ne h₁.ne'

/-- From a crossing, away from the other one, the curve leaves the disc without a crossing. -/
theorem exists_exit {σ : ℝ} (hσ : q < p ∧ σ = 1 ∨ p < q ∧ σ = -1) :
    ∃ θ > 0, (∀ τ ∈ Ioc 0 θ, D l (p + σ * τ) ∉ D.crossings) ∧
      D l (p + σ * θ) ∉ Metric.closedBall c r := by
  obtain ⟨⟨hp, hq⟩, -⟩ := h.mem
  have hαβ : α ≤ β := (hp.1.trans hp.2).le
  rcases hσ with ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩
  · obtain ⟨ε, hε, hfree⟩ := Metric.isOpen_iff.1
      ((D.finite_crossings.isClosed.preimage (D.contDiff l).continuous).isOpen_compl) β
      (h.notMem_crossings β (right_mem_Icc.2 hαβ) hp.2.ne' hq.2.ne')
    obtain ⟨t, ht, hoff⟩ := h.exists_gt (β + ε) (lt_add_of_pos_right _ hε)
    refine ⟨t - p, sub_pos.2 (hp.2.trans_le ht.1.le), fun τ hτ => ?_, by
      rwa [one_mul, add_sub_cancel]⟩
    rw [one_mul]
    rcases le_or_gt (p + τ) β with hv | hv
    · exact h.notMem_crossings _ ⟨by linarith [hp.1, hτ.1], hv⟩ ((lt_add_of_pos_right _ hτ.1).ne')
        ((lt_add_of_lt_of_nonneg hlt hτ.1.le).ne')
    · refine hfree ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hτ.2, ht.2]
  · obtain ⟨ε, hε, hfree⟩ := Metric.isOpen_iff.1
      ((D.finite_crossings.isClosed.preimage (D.contDiff l).continuous).isOpen_compl) α
      (h.notMem_crossings α (left_mem_Icc.2 hαβ) hp.1.ne hq.1.ne)
    obtain ⟨t, ht, hoff⟩ := h.exists_lt (α - ε) (sub_lt_self _ hε)
    refine ⟨p - t, sub_pos.2 (ht.2.le.trans_lt hp.1), fun τ hτ => ?_, by
      rwa [neg_one_mul, ← sub_eq_add_neg, sub_sub_cancel]⟩
    rw [neg_one_mul, ← sub_eq_add_neg]
    rcases le_or_gt α (p - τ) with hv | hv
    · exact h.notMem_crossings _ ⟨hv, sub_le_iff_le_add.2 (le_add_of_le_of_nonneg hp.2.le hτ.1.le)⟩
        (by linarith [hτ.1])
        ((sub_lt_iff_lt_add.2 (lt_add_of_lt_of_nonneg hlt hτ.1.le)).ne)
    · refine hfree ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hτ.2, ht.1]

end IsSlidArc

namespace SlidesTriangle

variable {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j k : Fin n}
  {a b a' b' a'' b'' : ℝ} {x y z x' y' z' : ℝ × ℝ}
  (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z')
include h

omit h in
private theorem isClosed_setOf_onArc (i : Fin n) (a b : ℝ) (l : Fin n) :
    IsClosed {u | OnArc i a b l u} := by
  by_cases hl : l = i
  · simpa [OnArc, hl] using isClosed_setOf_exists_add_mem_Icc a b
  · simp [OnArc, hl]

omit h in
private theorem exists_notMem_beside {D : PlaneDiagram n} {l : Fin n} {α β : ℝ}
    (hαβ : β < α + 2 * Real.pi) {C : Set ℝ} (hC : IsClosed C)
    (hball : ∀ u, D l u ∈ Metric.closedBall c r →
      (∃ q : ℤ, u + q * (2 * Real.pi) ∈ Icc α β) ∨ u ∈ C) :
    (β ∉ C → ∀ v, β < v → ∃ t ∈ Ioo β v, D l t ∉ Metric.closedBall c r) ∧
      (α ∉ C → ∀ v, v < α → ∃ t ∈ Ioo v α, D l t ∉ Metric.closedBall c r) := by
  refine ⟨fun hβ v hv => ?_, fun hα v hv => ?_⟩
  · obtain ⟨u, hu, hfree, hoff⟩ := exists_gt_forall_notMem hαβ (hC.union isClosed_singleton)
      (β := β) (G := C ∪ {v}) (fun e => e.elim hβ fun e => hv.ne e)
    refine ⟨u, ⟨hu, not_le.1 fun hle => hfree v ⟨hv, hle⟩ (Or.inr rfl)⟩, fun hb => ?_⟩
    exact (hball u hb).elim hoff fun hc => hfree u ⟨hu, le_rfl⟩ (Or.inl hc)
  · obtain ⟨u, hu, hfree, hoff⟩ := exists_lt_forall_notMem hαβ (hC.union isClosed_singleton)
      (α := α) (G := C ∪ {v}) (fun e => e.elim hα fun e => hv.ne' e)
    refine ⟨u, ⟨not_le.1 fun hle => hfree v ⟨hle, hv⟩ (Or.inr rfl), hu⟩, fun hb => ?_⟩
    exact (hball u hb).elim hoff fun hc => hfree u ⟨le_rfl, hu⟩ (Or.inl hc)

/-- The top arc. -/
theorem isSlidArc_top : IsSlidArc D D' c r i a b x.1 y.1 x'.1 y'.1 := by
  have ht := h.2.1
  have ht' := h.reverse.2.1
  have hle : a ≤ b := ht.mem_top_middle.1.1.trans ht.mem_top_middle.1.2
  obtain ⟨hi, -, -⟩ := h.not_onArc
  obtain ⟨hgt, hlt⟩ := exists_notMem_beside (D := D) (l := i) (c := c) (r := r) h.top_lt_add_two_pi
    ((isClosed_setOf_onArc j a' b' i).union (isClosed_setOf_onArc k a'' b'' i))
    fun u hu => ((ht.1.1 i u).1 hu).imp (fun e => e.2) id
  exact
    { mem := ⟨h.mem_Ioo.1, h.reverse.mem_Ioo.1⟩
      order := h.2.2.2.1
      mem_closedBall := fun v hv => (ht.1.1 i v).2 (Or.inl (onArc_of_mem hv))
      exists_gt := hgt fun e => e.elim (hi b (right_mem_Icc.2 hle)).1 (hi b (right_mem_Icc.2 hle)).2
      exists_lt := hlt fun e => e.elim (hi a (left_mem_Icc.2 hle)).1 (hi a (left_mem_Icc.2 hle)).2
      mem_crossings := ⟨⟨D.mem_crossings ht.mem_top_middle.2.2 h.not_sameParam_top_middle,
          D.mem_crossings ht.mem_top_bottom.2.2 h.not_sameParam_top_bottom⟩,
        D'.mem_crossings ht'.mem_top_middle.2.2 h.reverse.not_sameParam_top_middle,
        D'.mem_crossings ht'.mem_top_bottom.2.2 h.reverse.not_sameParam_top_bottom⟩
      notMem_crossings := fun v hv => h.notMem_crossings_top hv
      notMem_crossings' := fun v hv => h.reverse.notMem_crossings_top hv }

/-- The middle arc. -/
theorem isSlidArc_middle : IsSlidArc D D' c r j a' b' x.2 z.1 x'.2 z'.1 := by
  have ht := h.2.1
  have ht' := h.reverse.2.1
  have hle : a' ≤ b' := ht.mem_top_middle.2.1.1.trans ht.mem_top_middle.2.1.2
  obtain ⟨-, hj, -⟩ := h.not_onArc
  obtain ⟨hgt, hlt⟩ := exists_notMem_beside (D := D) (l := j) (c := c) (r := r)
    h.middle_lt_add_two_pi
    ((isClosed_setOf_onArc i a b j).union (isClosed_setOf_onArc k a'' b'' j))
    fun u hu => ((ht.1.1 j u).1 hu).elim (fun e => Or.inr (Or.inl e))
      fun e => e.imp (fun e => e.2) Or.inr
  exact
    { mem := ⟨h.mem_Ioo.2.1, h.reverse.mem_Ioo.2.1⟩
      order := h.2.2.2.2.1
      mem_closedBall := fun v hv => (ht.1.1 j v).2 (Or.inr (Or.inl (onArc_of_mem hv)))
      exists_gt := hgt fun e => e.elim (hj b' (right_mem_Icc.2 hle)).1
        (hj b' (right_mem_Icc.2 hle)).2
      exists_lt := hlt fun e => e.elim (hj a' (left_mem_Icc.2 hle)).1 (hj a' (left_mem_Icc.2 hle)).2
      mem_crossings := ⟨⟨ht.mem_top_middle.2.2 ▸
            D.mem_crossings ht.mem_top_middle.2.2 h.not_sameParam_top_middle,
          D.mem_crossings ht.mem_middle_bottom.2.2 h.not_sameParam_middle_bottom⟩,
        ht'.mem_top_middle.2.2 ▸
          D'.mem_crossings ht'.mem_top_middle.2.2 h.reverse.not_sameParam_top_middle,
        D'.mem_crossings ht'.mem_middle_bottom.2.2 h.reverse.not_sameParam_middle_bottom⟩
      notMem_crossings := fun v hv => h.notMem_crossings_middle hv
      notMem_crossings' := fun v hv => h.reverse.notMem_crossings_middle hv }

/-- The bottom arc. -/
theorem isSlidArc_bottom : IsSlidArc D D' c r k a'' b'' y.2 z.2 y'.2 z'.2 := by
  have ht := h.2.1
  have ht' := h.reverse.2.1
  have hle : a'' ≤ b'' := ht.mem_top_bottom.2.1.1.trans ht.mem_top_bottom.2.1.2
  obtain ⟨-, -, hk⟩ := h.not_onArc
  obtain ⟨hgt, hlt⟩ := exists_notMem_beside (D := D) (l := k) (c := c) (r := r)
    (lt_add_two_pi_of_arcSelfMeet_eq_empty ht.2.2.2.1)
    ((isClosed_setOf_onArc i a b k).union (isClosed_setOf_onArc j a' b' k))
    fun u hu => ((ht.1.1 k u).1 hu).elim (fun e => Or.inr (Or.inl e))
      fun e => e.elim (fun e => Or.inr (Or.inr e)) fun e => Or.inl e.2
  exact
    { mem := ⟨h.mem_Ioo.2.2, h.reverse.mem_Ioo.2.2⟩
      order := h.2.2.2.2.2
      mem_closedBall := fun v hv => (ht.1.1 k v).2 (Or.inr (Or.inr (onArc_of_mem hv)))
      exists_gt := hgt fun e => e.elim (hk b'' (right_mem_Icc.2 hle)).1
        (hk b'' (right_mem_Icc.2 hle)).2
      exists_lt := hlt fun e => e.elim (hk a'' (left_mem_Icc.2 hle)).1
        (hk a'' (left_mem_Icc.2 hle)).2
      mem_crossings := ⟨⟨ht.mem_top_bottom.2.2 ▸
            D.mem_crossings ht.mem_top_bottom.2.2 h.not_sameParam_top_bottom,
          ht.mem_middle_bottom.2.2 ▸
            D.mem_crossings ht.mem_middle_bottom.2.2 h.not_sameParam_middle_bottom⟩,
        ht'.mem_top_bottom.2.2 ▸
          D'.mem_crossings ht'.mem_top_bottom.2.2 h.reverse.not_sameParam_top_bottom,
        ht'.mem_middle_bottom.2.2 ▸
          D'.mem_crossings ht'.mem_middle_bottom.2.2 h.reverse.not_sameParam_middle_bottom⟩
      notMem_crossings := fun v hv => h.notMem_crossings_bottom hv
      notMem_crossings' := fun v hv => h.reverse.notMem_crossings_bottom hv }

/-- **A way out without crossings goes through the disc only before it first leaves it**: every
arc in the disc has a crossing inside. -/
theorem mem_closedBall_of_between {l : Fin n} {p θ τ σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hfree : ∀ t ∈ Ioo 0 θ, D l (p + σ * t) ∉ D.crossings)
    (hout : D l (p + σ * θ) ∉ Metric.closedBall c r) (hτ : τ ∈ Icc 0 θ)
    (hin : D l (p + σ * τ) ∈ Metric.closedBall c r) {t : ℝ} (ht : t ∈ Icc 0 τ) :
    D l (p + σ * t) ∈ Metric.closedBall c r := by
  have hper := fun (m : ℤ) (u : ℝ) => (D.periodic l).int_mul m u
  obtain ⟨m, A, B, w, hv, hw, hsub, hcr⟩ : ∃ (m : ℤ) (A B w : ℝ),
      p + σ * τ + m * (2 * Real.pi) ∈ Icc A B ∧ w ∈ Ioo A B ∧
        (∀ u ∈ Icc A B, D l u ∈ Metric.closedBall c r) ∧ D l w ∈ D.crossings := by
    rcases (h.2.1.1.1 l _).1 hin with ⟨rfl, m, hm⟩ | ⟨rfl, m, hm⟩ | ⟨rfl, m, hm⟩
    · exact ⟨m, a, b, x.1, hm, h.mem_Ioo.1.1, h.isSlidArc_top.mem_closedBall,
        h.isSlidArc_top.mem_crossings.1.1⟩
    · exact ⟨m, a', b', x.2, hm, h.mem_Ioo.2.1.1, h.isSlidArc_middle.mem_closedBall,
        h.isSlidArc_middle.mem_crossings.1.1⟩
    · exact ⟨m, a'', b'', y.2, hm, h.mem_Ioo.2.2.1, h.isSlidArc_bottom.mem_closedBall,
        h.isSlidArc_bottom.mem_crossings.1.1⟩
  set M := (m : ℝ) * (2 * Real.pi)
  have hu : ¬ p + σ * θ + M ∈ Icc A B := fun e => hout (hper m (p + σ * θ) ▸ hsub _ e)
  by_cases hp : p + M ∈ Icc A B
  · refine hper m (p + σ * t) ▸ hsub _ ?_
    rcases hσ with rfl | rfl <;>
      constructor <;> linarith [hv.1, hv.2, hp.1, hp.2, ht.1, ht.2]
  · exfalso
    refine hfree (σ * (w - M - p)) ?_ ?_
    · rw [mem_Icc, not_and_or, not_le, not_le] at hp hu
      rcases hσ with rfl | rfl <;> rcases hp with hp | hp <;> rcases hu with hu | hu <;>
        constructor <;> linarith [hv.1, hv.2, hw.1, hw.2, hτ.1, hτ.2]
    · have e : p + σ * (σ * (w - M - p)) + M = w := by rcases hσ with rfl | rfl <;> ring
      rw [← hper m (p + σ * (σ * (w - M - p))), e]
      exact hcr

/-- Outside the disc the two diagrams have their crossings at the same parameters. -/
theorem mem_crossings_iff_of_notMem {l : Fin n} {v : ℝ}
    (hv : D l v ∉ Metric.closedBall c r) : D' l v ∈ D'.crossings ↔ D l v ∈ D.crossings := by
  have hb : D l v ∉ Metric.ball c r := fun e => hv (Metric.ball_subset_closedBall e)
  rw [(h.changedInDisc.1 l v fun hO => hb ((h.2.1.1.2 l v).2 hO)).1]
  exact h.changedInDisc.mem_crossings_iff hb

/-- **The way out after the move.**  A way out of the disc from a crossing `p`, away from the
other one and without a crossing, is after the move a way out from `q'`. -/
theorem notMem_crossings_of_slid {l : Fin n} {α β p q p' q' θ σ : ℝ}
    (hA : IsSlidArc D D' c r l α β p q p' q') (hσ : q < p ∧ σ = 1 ∨ p < q ∧ σ = -1) (hθ : 0 < θ)
    (hfree : ∀ t ∈ Ioc 0 θ, D l (p + σ * t) ∉ D.crossings)
    (hout : D l (p + σ * θ) ∉ Metric.closedBall c r) :
    0 < σ * (p + σ * θ - q') ∧
      ∀ t ∈ Ioc 0 (σ * (p + σ * θ - q')), D' l (q' + σ * t) ∉ D'.crossings := by
  obtain ⟨⟨hp, hq⟩, hp', hq'⟩ := hA.mem
  have hlt := hA.lt_iff
  -- beyond the stretch nothing of the way is in the disc
  have beyond : ∀ τ ∈ Ioc 0 θ, (σ = 1 ∧ β < p + σ * τ ∨ σ = -1 ∧ p + σ * τ < α) →
      D l (p + σ * τ) ∉ Metric.closedBall c r := by
    intro τ hτ hbey hin
    have key := fun t ht => h.mem_closedBall_of_between (t := t)
      (hσ.elim (fun e => .inl e.2) fun e => .inr e.2)
      (fun u hu => hfree u ⟨hu.1, hu.2.le⟩) hout ⟨hτ.1.le, hτ.2⟩ hin ht
    rcases hbey with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
    · obtain ⟨t, ht, hoff⟩ := hA.exists_gt _ hb
      refine hoff ?_
      have := key (t - p) ⟨sub_nonneg.2 (hp.2.le.trans ht.1.le), by linarith [ht.2]⟩
      rwa [one_mul, add_sub_cancel] at this
    · obtain ⟨t, ht, hoff⟩ := hA.exists_lt _ hb
      refine hoff ?_
      have := key (p - t) ⟨by linarith [hp.1, ht.2], by linarith [ht.1]⟩
      rwa [neg_one_mul, ← sub_eq_add_neg, sub_sub_cancel] at this
  rcases hσ with ⟨hqp, rfl⟩ | ⟨hpq, rfl⟩
  · have hβ : β < p + θ := by
      by_contra hle
      exact hout (hA.mem_closedBall _
          ⟨le_add_of_le_of_nonneg hp.1.le (mul_nonneg zero_le_one hθ.le), by linarith⟩)
    refine ⟨by linarith [hq'.2], fun t ht => ?_⟩
    rw [one_mul] at ht ⊢
    have hp'q' : p' < q' := by
      rcases hA.order with ⟨e, -⟩ | ⟨-, e⟩
      exacts [absurd e (lt_asymm hqp), e]
    rcases le_or_gt (q' + t) β with hv | hv
    · exact hA.notMem_crossings' _ ⟨le_add_of_le_of_nonneg hq'.1.le ht.1.le, hv⟩
        ((lt_add_of_lt_of_nonneg hp'q' ht.1.le).ne')
        (by linarith [ht.1])
    · have hτ : q' + t - p ∈ Ioc 0 θ := ⟨sub_pos.2 (hp.2.trans_le hv.le), by linarith [ht.2]⟩
      have e : p + 1 * (q' + t - p) = q' + t := by ring
      have h₁ := beyond _ hτ (.inl ⟨rfl, by rwa [e]⟩)
      have h₂ := hfree _ hτ
      rw [e] at h₁ h₂
      rwa [h.mem_crossings_iff_of_notMem h₁]
  · have hα : p - θ < α := by
      by_contra hle
      refine hout (hA.mem_closedBall _ ⟨?_, ?_⟩) <;> linarith [hp.2]
    refine ⟨by linarith [hq'.1], fun t ht => ?_⟩
    rw [neg_one_mul] at ht ⊢
    rw [← sub_eq_add_neg]
    have hq'p' : q' < p' := hlt.1 hpq
    rcases le_or_gt α (q' - t) with hv | hv
    · exact hA.notMem_crossings' _ ⟨hv, sub_le_iff_le_add.2
        (le_add_of_le_of_nonneg hq'.2.le ht.1.le)⟩
        ((sub_lt_iff_lt_add.2 (lt_add_of_lt_of_nonneg hq'p' ht.1.le)).ne)
        ((sub_lt_self _ ht.1).ne)
    · have hτ : p - (q' - t) ∈ Ioc 0 θ := ⟨sub_pos.2 (hv.le.trans_lt hp.1), by linarith [ht.2]⟩
      have e : p + -1 * (p - (q' - t)) = q' - t := by ring
      have h₁ := beyond _ hτ (.inr ⟨rfl, by rwa [e]⟩)
      have h₂ := hfree _ hτ
      rw [e] at h₁ h₂
      rwa [h.mem_crossings_iff_of_notMem h₁]

end SlidesTriangle

end PlaneDiagram

namespace PD

open PlaneDiagram

variable {n : ℕ} {P P' : PD} {o : P.Orientation} {o' : P'.Orientation} {D D' : PlaneDiagram n}
  {comp : P.Dart → Fin n} {par : P.Dart → ℝ} {comp' : P'.Dart → Fin n} {par' : P'.Dart → ℝ}

/-- A code placed on a plane diagram is placed on the same diagram with its components numbered
otherwise. -/
theorem IsMarking.pullback {k : ℕ} {D₁ : PlaneDiagram k} (h : P.IsMarking o D comp par)
    (e : Fin k ≃ Fin n) (hD : ∀ i t, D₁ i t = D (e i) t)
    (hover : ∀ i t, D₁.IsOver i t ↔ D.IsOver (e i) t) :
    P.IsMarking o D₁ (fun d => e.symm (comp d)) par := by
  have hfun : ∀ d, D₁ (e.symm (comp d)) = D (comp d) := fun d =>
    funext fun t => by rw [hD, e.apply_symm_apply]
  have hcr : D₁.crossings = D.crossings := Set.ext fun p => by
    constructor
    · rintro ⟨i, j, s, t, h₁, h₂, hne⟩
      exact ⟨e i, e j, s, t, by rw [← hD]; exact h₁, by rw [← hD]; exact h₂,
        fun hs => hne ⟨e.injective hs.1, hs.2⟩⟩
    · rintro ⟨i, j, s, t, h₁, h₂, hne⟩
      exact ⟨e.symm i, e.symm j, s, t, by rw [hD, e.apply_symm_apply]; exact h₁,
        by rw [hD, e.apply_symm_apply]; exact h₂, fun hs => hne ⟨e.symm.injective hs.1, hs.2⟩⟩
  refine ⟨fun d => ⟨congrArg e.symm (h.comp_opp d), h.par_opp d⟩, fun c => ⟨?_, fun hs => ?_⟩,
    fun c => ?_, fun c => ?_, ?_, fun d hd => ?_, ?_⟩
  · rw [hfun, hfun]; exact h.apply_eq c
  · exact h.not_sameParam c ⟨e.symm.injective hs.1, hs.2⟩
  · rw [hover, e.apply_symm_apply]; exact h.oddOver_iff c
  · rw [hfun, hfun]; exact h.out_eq_iff c
  · rw [hcr]
    exact h.bijOn.congr fun c _ => (congrFun (hfun (c, 0)) _).symm
  · obtain ⟨δ, hδ, hs, hfree⟩ := h.2.2.2.2.2.1 d hd
    exact ⟨δ, hδ, ⟨congrArg e.symm hs.1, hs.2⟩, fun θ hθ => by
      rw [hfun, hcr]; exact hfree θ hθ⟩
  · rw [h.loops_eq]
    exact (Nat.card_congr (e.subtypeEquiv fun i => by simp only [hD, hcr])).symm

/-- Darts at one parameter point that are directed alike are equal. -/
theorem IsMarking.eq_of_sameParam_of_out_eq (h : P.IsMarking o D comp par) {d e : P.Dart}
    (hs : SameParam (comp d) (comp e) (par d) (par e)) (ho : o.out e = o.out d) : e = d :=
  (h.eq_or_eq_opp hs).resolve_right fun he => by
    rw [he, o.out_opp] at ho
    cases hd : o.out d <;> simp [hd] at ho

/-- Darts at one crossing point, in one layer and directed alike, are equal. -/
theorem IsMarking.eq_of_apply_eq_of_out_eq (h : P.IsMarking o D comp par) {d e : P.Dart}
    (hp : D (comp e) (par e) = D (comp d) (par d)) (ho : o.out e = o.out d)
    (hv : P.isOver e = P.isOver d) : e = d := by
  refine h.eq_of_sameParam_of_out_eq ?_ ho
  by_contra hne
  rcases h.eq_rot_or_eq_rot hp.symm hne with rfl | rfl
  · have := P.isOver_rot d.1 d.2
    exact Bool.not_ne_self _ (this.symm.trans hv)
  · have := P.isOver_rot e.1 e.2
    exact Bool.not_ne_self _ (this.symm.trans hv.symm)

variable {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j k : Fin n} {a b a' b' a'' b'' : ℝ}
  {x y z x' y' z' : ℝ × ℝ}

/-- **The darts of a code follow a third move to those of the code of the second diagram.**  A dart
at a branch through a corner of the triangle goes to a dart at the same branch through the same
corner, a dart off the disc to one at the same parameter, in the same direction and layer; this
is a bijection that respects the rotation. -/
theorem IsMarking.exists_slid_darts (hm : P.IsMarking o D comp par)
    (hk : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z')
    (hm' : P'.IsMarking o' D' comp' par') :
    ∃ μ : P.Dart ≃ P'.Dart, (∀ d, μ (P.rot d) = P'.rot (μ d)) ∧
      (∀ d, o'.out (μ d) = o.out d) ∧ (∀ d, P'.isOver (μ d) = P.isOver d) ∧
      (∀ d, comp' (μ d) = comp d) ∧
      (∀ d, D (comp d) (par d) ∉ Metric.closedBall c r →
        SameParam (comp' (μ d)) (comp d) (par' (μ d)) (par d)) ∧
      (∀ d, SameParam (comp d) i (par d) x.1 → SameParam (comp' (μ d)) i (par' (μ d)) x'.1) ∧
      (∀ d, SameParam (comp d) j (par d) x.2 → SameParam (comp' (μ d)) j (par' (μ d)) x'.2) ∧
      (∀ d, SameParam (comp d) i (par d) y.1 → SameParam (comp' (μ d)) i (par' (μ d)) y'.1) ∧
      (∀ d, SameParam (comp d) k (par d) y.2 → SameParam (comp' (μ d)) k (par' (μ d)) y'.2) ∧
      (∀ d, SameParam (comp d) j (par d) z.1 → SameParam (comp' (μ d)) j (par' (μ d)) z'.1) ∧
      ∀ d, SameParam (comp d) k (par d) z.2 → SameParam (comp' (μ d)) k (par' (μ d)) z'.2 := by
  obtain ⟨par'', -, eX1, eX2, eY1, eY2, eZ1, eZ2, eO⟩ := hm.exists_slid_par hk
  have hT2 := hk.planeDet_pos_iff
  have hx := hk.2.1.mem_top_middle
  have hy := hk.2.1.mem_top_bottom
  have hz := hk.2.1.mem_middle_bottom
  have hx' := hk.2.2.1.mem_top_middle
  have hy' := hk.2.2.1.mem_top_bottom
  have hz' := hk.2.2.1.mem_middle_bottom
  have new : ∀ (d : P.Dart) {l : Fin n} {u u' : ℝ}, SameParam (comp d) l (par d) u →
      par'' d = par d + (u' - u) → SameParam (comp d) l (par'' d) u' := by
    rintro d l u u' ⟨hl, m, hm'⟩ h
    exact ⟨hl, m, by rw [h]; linarith⟩
  -- what happens at a crossing, seen from one of its darts
  let Good (d : P.Dart) : Prop :=
    (D' (comp d) (par'' d) = D' (comp (P.rot d)) (par'' (P.rot d)) ∧
      ¬ SameParam (comp d) (comp (P.rot d)) (par'' d) (par'' (P.rot d))) ∧
    (0 < planeDet (deriv (D (comp d)) (par d)) (deriv (D (comp (P.rot d))) (par (P.rot d))) ↔
      0 < planeDet (deriv (D' (comp d)) (par'' d))
        (deriv (D' (comp (P.rot d))) (par'' (P.rot d)))) ∧
    (D'.IsOver (comp d) (par'' d) ↔ D.IsOver (comp d) (par d))
  have corner : ∀ {d : P.Dart} {l₁ l₂ : Fin n} {u₁ u₂ u₁' u₂' : ℝ}, D l₁ u₁ = D l₂ u₂ →
      ¬ SameParam l₁ l₂ u₁ u₂ → D' l₁ u₁' = D' l₂ u₂' → ¬ SameParam l₁ l₂ u₁' u₂' →
      D.IsOver l₁ u₁ → D'.IsOver l₁ u₁' →
      (0 < planeDet (deriv (D l₁) u₁) (deriv (D l₂) u₂) ↔
        0 < planeDet (deriv (D' l₁) u₁') (deriv (D' l₂) u₂')) →
      (∀ e, SameParam (comp e) l₁ (par e) u₁ → par'' e = par e + (u₁' - u₁)) →
      (∀ e, SameParam (comp e) l₂ (par e) u₂ → par'' e = par e + (u₂' - u₂)) →
      D (comp d) (par d) = D l₁ u₁ → Good d := by
    intro d l₁ l₂ u₁ u₂ u₁' u₂' heq hne heq' hne' hov hov' hdet h₁ h₂ hd
    have hd' : D (comp (P.rot d)) (par (P.rot d)) = D l₁ u₁ :=
      (hm.apply_eq_of_fst_eq (d := P.rot d) (e := d) rfl).trans hd
    have hnd := hm.not_sameParam_rot d
    rcases D.sameParam_or_sameParam heq hd hne with hs | hs
    · obtain hr := (D.sameParam_or_sameParam heq hd' hne).resolve_left
        fun e => hnd (hs.trans e.symm)
      have n₁ := new d hs (h₁ _ hs)
      have n₂ := new _ hr (h₂ _ hr)
      refine ⟨⟨(D'.apply_eq_of_sameParam n₁).trans (heq'.trans (D'.apply_eq_of_sameParam n₂).symm),
        fun e => hne' ((n₁.symm.trans e).trans n₂)⟩, ?_, ?_⟩
      · rwa [D.deriv_eq_of_sameParam hs, D.deriv_eq_of_sameParam hr,
          D'.deriv_eq_of_sameParam n₁, D'.deriv_eq_of_sameParam n₂]
      · rw [D'.over_iff_of_sameParam n₁, D.over_iff_of_sameParam hs]
        exact iff_of_true hov' hov
    · obtain hr := (D.sameParam_or_sameParam heq hd' hne).resolve_right
        fun e => hnd (hs.trans e.symm)
      have n₂ := new d hs (h₂ _ hs)
      have n₁ := new _ hr (h₁ _ hr)
      refine ⟨⟨(D'.apply_eq_of_sameParam n₂).trans
        (heq'.symm.trans (D'.apply_eq_of_sameParam n₁).symm),
        fun e => hne' ((n₂.symm.trans e).trans n₁).symm⟩, ?_, ?_⟩
      · rw [D.deriv_eq_of_sameParam hs, D.deriv_eq_of_sameParam hr,
          D'.deriv_eq_of_sameParam n₂, D'.deriv_eq_of_sameParam n₁,
          planeDet_swap (deriv (D l₁) u₁), planeDet_swap (deriv (D' l₁) u₁')]
        exact neg_pos_iff_of_pos_iff (D.planeDet_deriv_ne_zero heq hne)
          (D'.planeDet_deriv_ne_zero heq' hne') hdet
      · rw [D'.over_iff_of_sameParam n₂, D.over_iff_of_sameParam hs]
        exact iff_of_false ((D'.isOver_xor heq' hne').1 hov') ((D.isOver_xor heq hne).1 hov)
  have good : ∀ d, Good d := by
    intro d
    by_cases hd : D (comp d) (par d) ∈ Metric.closedBall c r
    · rcases hk.2.1.eq_of_mem_crossings (hm.mem_crossings d) hd with e | e | e
      · exact corner hx.2.2 hk.not_sameParam_top_middle hx'.2.2
          hk.reverse.not_sameParam_top_middle hk.2.1.2.2.2.2.2.2.2.1
          hk.2.2.1.2.2.2.2.2.2.2.1 hT2.1 eX1 eX2 e
      · exact corner hy.2.2 hk.not_sameParam_top_bottom hy'.2.2
          hk.reverse.not_sameParam_top_bottom hk.2.1.2.2.2.2.2.2.2.2.1
          hk.2.2.1.2.2.2.2.2.2.2.2.1 hT2.2.1 eY1 eY2 e
      · exact corner hz.2.2 hk.not_sameParam_middle_bottom hz'.2.2
          hk.reverse.not_sameParam_middle_bottom hk.2.1.2.2.2.2.2.2.2.2.2
          hk.2.2.1.2.2.2.2.2.2.2.2.2 hT2.2.2 eZ1 eZ2 e
    · have agree : ∀ e : P.Dart, D (comp e) (par e) ∉ Metric.closedBall c r →
          D' (comp e) (par e) = D (comp e) (par e) ∧
            (D'.IsOver (comp e) (par e) ↔ D.IsOver (comp e) (par e)) ∧
            deriv (D' (comp e)) (par e) = deriv (D (comp e)) (par e) := fun e he => by
        have h1 := hk.changedInDisc.1 (comp e) (par e)
          fun hO => he (Metric.ball_subset_closedBall ((hk.2.1.1.2 _ _).2 hO))
        exact ⟨h1.1, h1.2, hk.changedInDisc.deriv_eq fun hC => he ((hk.2.1.1.1 _ _).2 hC)⟩
      have hd' : D (comp (P.rot d)) (par (P.rot d)) ∉ Metric.closedBall c r := by
        rwa [hm.apply_eq_of_fst_eq (d := P.rot d) (e := d) rfl]
      obtain ⟨a₀, o₀, d₀⟩ := agree d hd
      obtain ⟨a₁, -, d₁⟩ := agree _ hd'
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [eO d hd]
      · rw [eO _ hd', a₀, a₁]
        exact (hm.apply_eq_of_fst_eq (d := P.rot d) (e := d) rfl).symm
      · rw [eO _ hd']
        exact hm.not_sameParam_rot d
      · rw [eO _ hd', d₀, d₁]
      · exact o₀
  choose μ hμ hμo using fun d => hm'.exists_dart
    (D'.mem_crossings (good d).1.1 (good d).1.2) (o.out d)
  have hrot : ∀ d, μ (P.rot d) = P'.rot (μ d) := by
    intro d
    obtain ⟨⟨hp, hne⟩, hdet, -⟩ := good d
    have hne' : ¬ SameParam (comp' (μ d)) (comp' (μ (P.rot d))) (par' (μ d))
        (par' (μ (P.rot d))) := fun e => hne (((hμ d).symm.trans e).trans (hμ _))
    have hp' : D' (comp' (μ d)) (par' (μ d)) =
        D' (comp' (μ (P.rot d))) (par' (μ (P.rot d))) := by
      rw [D'.apply_eq_of_sameParam (hμ d), D'.apply_eq_of_sameParam (hμ _)]
      exact hp
    rcases hm'.eq_rot_or_eq_rot hp' hne' with e | e
    · exact e
    · exfalso
      have h1 := hm'.out_eq_rot_iff (μ (P.rot d))
      rw [← e, hμo, hμo, D'.deriv_eq_of_sameParam (hμ _), D'.deriv_eq_of_sameParam (hμ d),
        planeDet_swap (deriv (D' (comp d)) (par'' d))] at h1
      have h2 := (hm.out_eq_rot_iff d).trans hdet
      rw [eq_comm, h2] at h1
      set Z := planeDet (deriv (D' (comp d)) (par'' d))
        (deriv (D' (comp (P.rot d))) (par'' (P.rot d)))
      have hZ : Z ≠ 0 := D'.planeDet_deriv_ne_zero hp hne
      rcases lt_or_gt_of_ne hZ with hlt | hgt
      · exact (h1.2 (neg_pos.2 hlt)).not_ge hlt.le
      · exact (h1.1 hgt).not_ge (neg_nonpos.2 hgt.le)
  have hov : ∀ d, P'.isOver (μ d) = P.isOver d := fun d => Bool.eq_iff_iff.2 <| by
    rw [hm'.isOver_iff, D'.over_iff_of_sameParam (hμ d), hm.isOver_iff]
    exact (good d).2.2
  have hsurj : Function.Surjective μ := by
    intro d'
    have key : ∀ {d : P.Dart} {l : Fin n} {u' : ℝ}, SameParam (comp' d') l (par' d') u' →
        SameParam (comp d) l (par'' d) u' → o.out d = o'.out d' → μ d = d' := fun hs hd ho =>
      hm'.eq_of_sameParam_of_out_eq (hs.trans (hd.symm.trans (hμ _).symm)) ((hμo _).trans ho)
    have hc := hm'.mem_crossings d'
    by_cases hin : D' (comp' d') (par' d') ∈ Metric.closedBall c r
    · have back : ∀ {l : Fin n} {u u' : ℝ}, D l u ∈ D.crossings →
          (∀ e, SameParam (comp e) l (par e) u → par'' e = par e + (u' - u)) →
          SameParam (comp' d') l (par' d') u' → ∃ d, μ d = d' := fun hu he hs => by
        obtain ⟨d, hd, hdo⟩ := hm.exists_dart hu (o'.out d')
        exact ⟨d, key hs (new d hd (he d hd)) hdo⟩
      obtain ⟨⟨cX, cY⟩, -⟩ := hk.isSlidArc_top.mem_crossings
      obtain ⟨⟨cX', cZ⟩, -⟩ := hk.isSlidArc_middle.mem_crossings
      obtain ⟨⟨cY', cZ'⟩, -⟩ := hk.isSlidArc_bottom.mem_crossings
      rcases hk.2.2.1.eq_of_mem_crossings hc hin with e | e | e
      · rcases D'.sameParam_or_sameParam hx'.2.2 e hk.reverse.not_sameParam_top_middle with hs | hs
        exacts [back cX eX1 hs, back cX' eX2 hs]
      · rcases D'.sameParam_or_sameParam hy'.2.2 e hk.reverse.not_sameParam_top_bottom with hs | hs
        exacts [back cY eY1 hs, back cY' eY2 hs]
      · rcases D'.sameParam_or_sameParam hz'.2.2 e hk.reverse.not_sameParam_middle_bottom with
          hs | hs
        exacts [back cZ eZ1 hs, back cZ' eZ2 hs]
    · have h₁ : D (comp' d') (par' d') = D' (comp' d') (par' d') := (hk.reverse.changedInDisc.1 _ _
        fun hO => hin (Metric.ball_subset_closedBall ((hk.2.2.1.1.2 _ _).2 hO))).1
      obtain ⟨d, hd, hdo⟩ := hm.exists_dart
        ((hk.mem_crossings_iff_of_notMem (h₁ ▸ hin)).1 hc) (o'.out d')
      refine ⟨d, key (SameParam.refl _ _) ?_ hdo⟩
      rw [eO d (by rwa [D.apply_eq_of_sameParam hd, h₁])]
      exact hd
  have hcard : Fintype.card P.Dart = Fintype.card P'.Dart := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [hm.numCrossings_eq, hm'.numCrossings_eq, hk.crossingNumber_eq]
  refine ⟨Equiv.ofBijective μ
      ((Fintype.bijective_iff_surjective_and_card μ).2 ⟨hsurj, hcard⟩),
    hrot, hμo, hov, fun d => (hμ d).1, fun d hd => ?_, fun d hs => ?_, fun d hs => ?_,
    fun d hs => ?_, fun d hs => ?_, fun d hs => ?_, fun d hs => ?_⟩ <;>
    refine (hμ d).trans ?_
  · rw [eO d hd]; exact SameParam.refl _ _
  exacts [new d hs (eX1 d hs), new d hs (eX2 d hs), new d hs (eY1 d hs), new d hs (eY2 d hs),
    new d hs (eZ1 d hs), new d hs (eZ2 d hs)]

end PD

end Diagram
