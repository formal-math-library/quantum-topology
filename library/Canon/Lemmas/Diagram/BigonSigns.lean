/-
The two crossings of a second Reidemeister move on plane diagrams have opposite signs.
-/
import Canon.Lemmas.Diagram.FlowPotential
import Canon.Lemmas.Diagram.MoveCrossings

/-!
# The signs of the two crossings of a second move

If a plane diagram is obtained from another by pushing one strand over another inside a disc
(`Diagram.PlaneDiagram.AddsBigon`), then the lower strand crosses the upper strand from right to
left at one of the two new crossings and from left to right at the other.  Hence the two new
crossings have opposite signs, and the second Reidemeister move keeps the writhe.

The definition of the move only says that the two arcs in the disc meet in exactly two points;
that they cross there in opposite senses is a fact about the plane.  It is proved through the
potential of the flow that runs once around the two arcs between the crossings
(`Diagram.PlaneDiagram.planeDet_pos_iff_neg_of_bigon`); the Jordan curve theorem is not used.

## Main results

* `Diagram.PlaneDiagram.AddsBigon.planeDet_pos_iff_neg`: the two senses are opposite.
* `Diagram.PlaneDiagram.AddsBigon.localWrithe_add_localWrithe`: the local writhes of the two new
  crossings add up to zero.
* `Diagram.PlaneDiagram.AddsBigon.writhe_eq_writhe`, `Diagram.PlaneDiagram.IsOmega2.writhe_eq`:
  the second move keeps the writhe.
-/

namespace Diagram

namespace PlaneDiagram

open Set

variable {n : ℕ}

/-- The parameters that a multiple of `2π` translates into a closed interval form a closed set:
a closed arc of a circle is closed. -/
theorem isClosed_setOf_exists_add_mem_Icc (a b : ℝ) :
    IsClosed {u : ℝ | ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Icc a b} := by
  have himg : IsClosed ((fun v : ℝ => (v : Real.Angle)) '' Icc a b) :=
    (isCompact_Icc.image Real.Angle.continuous_coe).isClosed
  have heq : {u : ℝ | ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Icc a b} =
      (fun u : ℝ => (u : Real.Angle)) ⁻¹' ((fun v : ℝ => (v : Real.Angle)) '' Icc a b) := by
    ext u
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨u + k * (2 * Real.pi), hk, ?_⟩
      exact Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨k, by ring⟩
    · rintro ⟨v, hv, hvu⟩
      obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hvu
      refine ⟨k, ?_⟩
      have : u + k * (2 * Real.pi) = v := by linarith
      rw [this]
      exact hv
  rw [heq]
  exact himg.preimage Real.Angle.continuous_coe

/-- Just beyond the end of an arc shorter than the circle there are parameters off the arc and
off a given closed set that misses the end of the arc. -/
theorem exists_gt_forall_notMem {α β : ℝ} (hαβ : β < α + 2 * Real.pi) {G : Set ℝ}
    (hG : IsClosed G) (hβ : β ∉ G) :
    ∃ u, β < u ∧ (∀ v ∈ Ioc β u, v ∉ G) ∧ ¬ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Icc α β := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hG.isOpen_compl β hβ
  have hpi := Real.pi_pos
  refine ⟨β + min δ (α + 2 * Real.pi - β) / 2, ?_, fun v hv => ?_, ?_⟩
  · have : 0 < min δ (α + 2 * Real.pi - β) := lt_min hδ (by linarith)
    linarith
  · refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 := min_le_left δ (α + 2 * Real.pi - β)
    constructor
    · linarith [hv.1]
    · linarith [hv.2]
  · rintro ⟨k, hk⟩
    have h0 : 0 < min δ (α + 2 * Real.pi - β) := lt_min hδ (by linarith)
    have h1 := min_le_right δ (α + 2 * Real.pi - β)
    rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
      have := hk.1
      nlinarith
    · subst hk0
      have := hk.2
      simp only [Int.cast_zero, zero_mul, add_zero] at this
      linarith
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      have := hk.2
      nlinarith

/-- Just before the beginning of an arc shorter than the circle there are parameters off the arc
and off a given closed set that misses the beginning of the arc. -/
theorem exists_lt_forall_notMem {α β : ℝ} (hαβ : β < α + 2 * Real.pi) {G : Set ℝ}
    (hG : IsClosed G) (hα : α ∉ G) :
    ∃ u, u < α ∧ (∀ v ∈ Ico u α, v ∉ G) ∧ ¬ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Icc α β := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hG.isOpen_compl α hα
  have hpi := Real.pi_pos
  refine ⟨α - min δ (α + 2 * Real.pi - β) / 2, ?_, fun v hv => ?_, ?_⟩
  · have : 0 < min δ (α + 2 * Real.pi - β) := lt_min hδ (by linarith)
    linarith
  · refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 := min_le_left δ (α + 2 * Real.pi - β)
    constructor
    · linarith [hv.1]
    · linarith [hv.2]
  · rintro ⟨k, hk⟩
    have h0 : 0 < min δ (α + 2 * Real.pi - β) := lt_min hδ (by linarith)
    have h1 := min_le_right δ (α + 2 * Real.pi - β)
    rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
      have := hk.1
      nlinarith
    · subst hk0
      have := hk.1
      simp only [Int.cast_zero, zero_mul, add_zero] at this
      linarith
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      have := hk.2
      nlinarith

namespace AddsBigon

variable {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j : Fin n}
  {a b a' b' : ℝ} {p q : ℝ × ℝ}

/-- Both arcs of a second move pass the new crossings in their interior. -/
theorem mem_Ioo (h : AddsBigon D D' c r i j a b a' b' p q) {x : ℝ × ℝ}
    (hx : x ∈ D'.arcMeet i a b j a' b') : x.1 ∈ Ioo a b ∧ x.2 ∈ Ioo a' b' := by
  have hball := h.apply_mem_ball hx
  constructor
  · rcases (h.1.2.2.2 i x.1).1 hball with h1 | ⟨hij, k, hk⟩
    · exact (inArc_iff_of_mem_Icc h.lt_add_two_pi hx.1).1 h1
    · exact absurd ⟨hij, -k, by push_cast; ring⟩
        (h.not_sameParam hx.1 (Ioo_subset_Icc_self hk))
  · rw [hx.2.2] at hball
    rcases (h.1.2.2.2 j x.2).1 hball with ⟨hji, k, hk⟩ | h1
    · exact absurd ⟨hji.symm, k, by ring⟩
        (h.not_sameParam (Ioo_subset_Icc_self hk) hx.2.1)
    · exact (inArc_iff_of_mem_Icc h.lt_add_two_pi' hx.2.1).1 h1

/-- On the lower arc of a second move the new diagram has no crossing but the two new ones. -/
theorem notMem_crossings_snd (h : AddsBigon D D' c r i j a b a' b' p q) {u : ℝ}
    (hu : u ∈ Icc a' b') (hup : u ≠ p.2) (huq : u ≠ q.2) : D' j u ∉ D'.crossings := by
  have key : ∀ x ∈ D'.arcMeet i a b j a' b', u ≠ x.2 → D' j u ≠ D' i x.1 := by
    intro x hx hux e
    rw [hx.2.2] at e
    rcases lt_or_gt_of_ne hux with hlt | hlt
    · have hmem : (u, x.2) ∈ D'.arcSelfMeet j a' b' := ⟨hu, hx.2.1, hlt, e⟩
      rw [h.2.2.2.2.2.1] at hmem
      exact hmem
    · have hmem : (x.2, u) ∈ D'.arcSelfMeet j a' b' := ⟨hx.2.1, hu, hlt, e.symm⟩
      rw [h.2.2.2.2.2.1] at hmem
      exact hmem
  intro hcr
  rw [h.crossings_eq] at hcr
  rcases hcr with e | e | hcr
  · exact key p h.fst_mem_arcMeet hup e
  · exact key q h.snd_mem_arcMeet huq e
  · exact h.notMem_crossings_of_mem_closedBall ((h.1.2.2.1 j u).2 (Or.inr (onArc_of_mem hu))) hcr

/-- On the upper arc of a second move the new diagram has no crossing but the two new ones. -/
theorem notMem_crossings_fst (h : AddsBigon D D' c r i j a b a' b' p q) {u : ℝ}
    (hu : u ∈ Icc a b) (hup : u ≠ p.1) (huq : u ≠ q.1) : D' i u ∉ D'.crossings := by
  have key : ∀ x ∈ D'.arcMeet i a b j a' b', u ≠ x.1 → D' i u ≠ D' i x.1 := by
    intro x hx hux e
    rcases lt_or_gt_of_ne hux with hlt | hlt
    · have hmem : (u, x.1) ∈ D'.arcSelfMeet i a b := ⟨hu, hx.1, hlt, e⟩
      rw [h.2.2.2.2.1] at hmem
      exact hmem
    · have hmem : (x.1, u) ∈ D'.arcSelfMeet i a b := ⟨hx.1, hu, hlt, e.symm⟩
      rw [h.2.2.2.2.1] at hmem
      exact hmem
  intro hcr
  rw [h.crossings_eq] at hcr
  rcases hcr with e | e | hcr
  · exact key p h.fst_mem_arcMeet hup e
  · exact key q h.snd_mem_arcMeet huq e
  · exact h.notMem_crossings_of_mem_closedBall ((h.1.2.2.1 i u).2 (Or.inl (onArc_of_mem hu))) hcr

/-- **At the two new crossings of a second move the lower arc crosses the upper arc in opposite
senses**: its tangent points to the left of the tangent of the upper arc at one of them and to
the right at the other. -/
theorem planeDet_pos_iff_neg (h : AddsBigon D D' c r i j a b a' b' p q) :
    0 < planeDet (deriv (D' i) p.1) (deriv (D' j) p.2) ↔
      planeDet (deriv (D' i) q.1) (deriv (D' j) q.2) < 0 := by
  have hp := h.fst_mem_arcMeet
  have hq := h.snd_mem_arcMeet
  have hpI := h.mem_Ioo hp
  have hqI := h.mem_Ioo hq
  have hne2 := h.snd_ne
  have hmaxlt : max p.2 q.2 < b' := max_lt hpI.2.2 hqI.2.2
  have hltmin : a' < min p.2 q.2 := lt_min hpI.2.1 hqI.2.1
  have hab' : a' ≤ b' := hp.2.1.1.trans hp.2.1.2
  -- the parameters of the lower curve at crossings or on the upper arc form a closed set
  set G : Set ℝ := {v | D' j v ∈ D'.crossings} ∪
    {v | j = i ∧ ∃ k : ℤ, v + k * (2 * Real.pi) ∈ Icc a b} with hGdef
  have hG : IsClosed G := by
    refine IsClosed.union (D'.finite_crossings.isClosed.preimage (D'.contDiff j).continuous) ?_
    by_cases hji : j = i
    · simpa [hji] using isClosed_setOf_exists_add_mem_Icc a b
    · simp [hji]
  have hend : ∀ v ∈ Icc a' b', v ≠ p.2 → v ≠ q.2 → v ∉ G := by
    rintro v hv hvp hvq (hcr | ⟨hji, k, hk⟩)
    · exact h.notMem_crossings_snd hv hvp hvq hcr
    · exact h.not_sameParam hk hv ⟨hji.symm, k, by ring⟩
  have hout : ∀ u, u ∉ G → (¬ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Icc a' b') →
      D' j u ∉ Metric.closedBall c r := by
    intro u huG hu hball
    rcases (h.1.2.2.1 j u).1 hball with ⟨hji, hk⟩ | ⟨-, hk⟩
    · exact huG (Or.inr ⟨hji, hk⟩)
    · exact hu hk
  refine planeDet_pos_iff_neg_of_bigon (c := c) (R := r) hp.2.2 hq.2.2 (h.not_sameParam hp.1 hp.2.1)
    (h.not_sameParam hq.1 hq.2.1) h.apply_ne h.fst_lt (fun u hu => ?_) (fun u hu => ?_)
    (fun u hu => ?_) (fun u hu => ?_) ?_ ?_
  · exact (h.1.2.2.1 i u).2 (Or.inl (onArc_of_mem ⟨hp.1.1.trans hu.1, hu.2.trans hq.1.2⟩))
  · exact h.notMem_crossings_fst ⟨hp.1.1.trans hu.1.le, hu.2.le.trans hq.1.2⟩ hu.1.ne' hu.2.ne
  · refine (h.1.2.2.1 j u).2 (Or.inr (onArc_of_mem ?_))
    rw [mem_uIcc] at hu
    rcases hu with hu | hu
    · exact ⟨hp.2.1.1.trans hu.1, hu.2.trans hq.2.1.2⟩
    · exact ⟨hq.2.1.1.trans hu.1, hu.2.trans hp.2.1.2⟩
  · refine h.notMem_crossings_snd ⟨hltmin.le.trans hu.1.le, hu.2.le.trans hmaxlt.le⟩ ?_ ?_
    · intro e
      rcases lt_or_gt_of_ne hne2 with h2 | h2
      · rw [min_eq_left h2.le] at hu
        exact hu.1.ne' e
      · rw [max_eq_left h2.le] at hu
        exact hu.2.ne e
    · intro e
      rcases lt_or_gt_of_ne hne2 with h2 | h2
      · rw [max_eq_right h2.le] at hu
        exact hu.2.ne e
      · rw [min_eq_right h2.le] at hu
        exact hu.1.ne' e
  · obtain ⟨u, hbu, hfree, hoff⟩ := exists_gt_forall_notMem h.lt_add_two_pi' hG
      (hend b' (right_mem_Icc.2 hab') hpI.2.2.ne' hqI.2.2.ne')
    refine ⟨u, hmaxlt.trans hbu, hout u (hfree u ⟨hbu, le_rfl⟩) hoff, fun v hv hcr => ?_⟩
    rcases le_or_gt v b' with hvb | hvb
    · exact hend v ⟨hltmin.le.trans ((min_le_max).trans hv.1.le), hvb⟩
        (fun e => by have := le_max_left p.2 q.2; linarith [hv.1])
        (fun e => by have := le_max_right p.2 q.2; linarith [hv.1]) (Or.inl hcr)
    · exact hfree v ⟨hvb, hv.2⟩ (Or.inl hcr)
  · obtain ⟨u, hua, hfree, hoff⟩ := exists_lt_forall_notMem h.lt_add_two_pi' hG
      (hend a' (left_mem_Icc.2 hab') hpI.2.1.ne hqI.2.1.ne)
    refine ⟨u, hua.trans hltmin, hout u (hfree u ⟨le_rfl, hua⟩) hoff, fun v hv hcr => ?_⟩
    rcases lt_or_ge v a' with hva | hva
    · exact hfree v ⟨hv.1, hva⟩ (Or.inl hcr)
    · exact hend v ⟨hva, (hv.2.le.trans min_le_max).trans hmaxlt.le⟩
        (fun e => by have := min_le_left p.2 q.2; linarith [hv.2])
        (fun e => by have := min_le_right p.2 q.2; linarith [hv.2]) (Or.inl hcr)

/-- **The two new crossings of a second move have opposite signs.** -/
theorem localWrithe_add_localWrithe (h : AddsBigon D D' c r i j a b a' b' p q) :
    D'.localWrithe (D' i p.1) + D'.localWrithe (D' i q.1) = 0 := by
  have hp := h.fst_mem_arcMeet
  have hq := h.snd_mem_arcMeet
  have hnp := h.not_sameParam hp.1 hp.2.1
  have hnq := h.not_sameParam hq.1 hq.2.1
  have hdq := D'.planeDet_deriv_ne_zero hq.2.2 hnq
  rw [D'.localWrithe_of_over hp.2.2 hnp h.2.2.2.2.2.2.2.2.1,
    D'.localWrithe_of_over hq.2.2 hnq h.2.2.2.2.2.2.2.2.2]
  by_cases hpos : 0 < planeDet (deriv (D' i) p.1) (deriv (D' j) p.2)
  · rw [if_pos hpos, if_neg (by linarith [h.planeDet_pos_iff_neg.1 hpos])]
    norm_num
  · have hq' : 0 < planeDet (deriv (D' i) q.1) (deriv (D' j) q.2) :=
      lt_of_le_of_ne (not_lt.1 fun hneg => hpos (h.planeDet_pos_iff_neg.2 hneg)) (Ne.symm hdq)
    rw [if_neg hpos, if_pos hq']
    norm_num

/-- **A second move keeps the writhe.** -/
theorem writhe_eq_writhe (h : AddsBigon D D' c r i j a b a' b' p q) : D'.writhe = D.writhe := by
  rw [h.writhe_eq, h.localWrithe_add_localWrithe, add_zero]

end AddsBigon

/-- **The second Reidemeister move keeps the writhe.** -/
theorem IsOmega2.writhe_eq {D D' : PlaneDiagram n} (h : D.IsOmega2 D') : D'.writhe = D.writhe := by
  rcases h with ⟨c, r, i, j, a, b, a', b', p, q, h⟩ | ⟨c, r, i, j, a, b, a', b', p, q, h⟩
  · exact h.writhe_eq_writhe
  · exact h.writhe_eq_writhe.symm

end PlaneDiagram

end Diagram
