/-
The curves of two glued bordered diagrams.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Arcs
import Canon.Lemmas.BorderedFloer.Gluing.Velocity
import Canon.Lemmas.FloerAnalysis.Stab.ModelDiagram

/-!
# The curves of the glued surface

The circles of both diagrams lie in the pieces and the glued arcs follow the arcs there.  So the
lower family, the α-circles of both with the glued arcs, and the upper family, the β-circles of
both, consist of pairwise disjoint embedded circles, meet only outside the charts at the
punctures and cross there transversely.

## Main definitions

* `BorderedFloer.Gluing.upperCircle`, `BorderedFloer.Gluing.lowerCircle`: the two families.

## Main results

* `BorderedFloer.Gluing.upperCircle_spec`, `BorderedFloer.Gluing.lowerCircle_spec`: embedded and
  disjoint.
* `BorderedFloer.Gluing.crosses`: transversality.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric BoundaryCoordinates HeegaardFloer

noncomputable section

namespace BorderedFloer.Gluing

section

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- A point off the chart at the puncture is outside every disc in it. -/
theorem notMem_disc {x : H.Surface} (hx : x ∉ H.endChart.source) {A : Set ℂ}
    (hA : A ⊆ ball 0 1) : x ∉ H.endChart.symm '' A := by
  rintro ⟨z, hz, rfl⟩
  exact hx (H.endChart.map_target (mem_endChart_target H (mem_ball_zero_iff.1 (hA hz))))

theorem beta_notMem (j : Fin H.genus) (s : Circle) : H.beta j s ∉ H.endChart.source := fun h =>
  disjoint_left.1 (H.circle_spec.1 j).2 (mem_range_self s) h

theorem alpha_notMem (i : Fin H.alphaCount) (s : Circle) : H.alpha i s ∉ H.endChart.source :=
  fun h => disjoint_left.1 (H.circle_spec.2.1 i).2 (mem_range_self s) h

/-- The point of a ray at the radius `1/2` is on its arc, outside the open disc of that radius. -/
theorem rayPoint_half_mem (q : Fin (4 * k)) : rayPoint H q (1 / 2) ∈
    range (H.arc (Z.matching q)) \ H.endChart.symm '' ball 0 (1 / 2) := by
  refine ⟨(rayPoint_spec H q ⟨by norm_num, by norm_num⟩).2.2.2, ?_⟩
  rintro ⟨w, hw, he⟩
  have he' : H.endChart (rayPoint H q (1 / 2)) = w := by
    rw [← he, H.endChart.right_inv (mem_endChart_target H
      ((mem_ball_zero_iff.1 hw).trans (by norm_num)))]
  rw [(rayPoint_spec H q ⟨by norm_num, by norm_num⟩).2.2.1] at he'
  rw [mem_ball_zero_iff, ← he'] at hw
  simp [Complex.norm_exp_ofReal_mul_I] at hw

/-- The puncture is in every disc about it. -/
theorem puncture_mem {ρ : ℝ} (hρ : 0 < ρ) : H.puncture ∈ H.endChart.symm '' ball 0 ρ :=
  ⟨0, mem_ball_self hρ, by
    rw [← H.endChart_spec.2.1, H.endChart.left_inv H.endChart_spec.1]⟩

end

variable {k : ℕ} {W : PointedMatchedCircle k} (H₁ : AnalyticBorderedDiagram W.reverse)
  (H₂ : AnalyticBorderedDiagram W)

/-- Points of the pieces off the charts at the punctures are different. -/
theorem left_ne_right {x : H₁.Surface} (hx : x ∉ H₁.endChart.source) {y : H₂.Surface}
    (hy : y ∈ (right H₁ H₂).source) : left H₁ H₂ x ≠ right H₁ H₂ y := by
  intro h
  obtain ⟨z, -, hz, rfl, -⟩ := (left_eq_right_iff H₁ H₂
    (mem_piece H₁ H₂ (notMem_disc H₁ hx (ball_subset_ball (by norm_num)))) hy).1 h
  exact hx (H₁.endChart.map_target (mem_endChart_target H₁ hz))

/-- A point of the second piece off the chart at the puncture is not in the first piece. -/
theorem right_ne_left {y : H₂.Surface} (hy : y ∉ H₂.endChart.source) {x : H₁.Surface}
    (hx : x ∈ (left H₁ H₂).source) : left H₁ H₂ x ≠ right H₁ H₂ y := by
  intro h
  obtain ⟨z, hz, hz1, -, rfl⟩ := (left_eq_right_iff H₁ H₂ hx
    (mem_piece' H₁ H₂ (notMem_disc H₂ hy (ball_subset_ball (by norm_num))))).1 h
  refine hy (H₂.endChart.map_target (mem_endChart_target H₂ ?_))
  rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, div_lt_one (by linarith)]
  linarith

/-- A glued arc: parts of the arcs of its pair outside the discs of radius `1/2`, and the open
neck between them. -/
theorem mem_gluedArc_iff (i : Fin (2 * k)) (p : GluedSurface H₁ H₂) :
    p ∈ gluedArc H₁ H₂ i ↔
      (∃ x ∈ range (H₁.arc i) \ H₁.endChart.symm '' ball 0 (1 / 2), left H₁ H₂ x = p) ∨
      (∃ y ∈ range (H₂.arc i) \ H₂.endChart.symm '' ball 0 (1 / 2), right H₁ H₂ y = p) ∨
      ∃ q, W.reverse.matching q = i ∧ ∃ r ∈ Ioo (1 / 8 : ℝ) (1 / 2),
        neckPoint H₁ H₂ q r = p := by
  constructor
  · rintro ((h | h) | ⟨q, hq, r, hr, rfl⟩)
    · exact .inl h
    · exact .inr (.inl h)
    rcases hr.2.eq_or_lt with rfl | h2
    · exact .inl ⟨_, hq ▸ rayPoint_half_mem H₁ q, (neckPoint_eq_left H₁ H₂ q (by norm_num)).symm⟩
    rcases hr.1.eq_or_lt with rfl | h1
    · refine .inr (.inl ⟨_, (show W.matching q.rev = i from hq) ▸ rayPoint_half_mem H₂ q.rev, ?_⟩)
      rw [neckPoint_eq_right H₁ H₂ q ⟨by norm_num, by norm_num⟩]
      norm_num
    · exact .inr (.inr ⟨q, hq, r, ⟨h1, h2⟩, rfl⟩)
  · rintro (h | h | ⟨q, hq, r, hr, rfl⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr ⟨q, hq, r, Ioo_subset_Icc_self hr, rfl⟩

/-- Outside the disc of radius `1/2` of the first diagram a glued arc is its arc. -/
theorem mem_arc_of_left {i : Fin (2 * k)} {x : H₁.Surface}
    (hx : x ∉ H₁.endChart.symm '' ball 0 (1 / 2)) (h : left H₁ H₂ x ∈ gluedArc H₁ H₂ i) :
    x ∈ range (H₁.arc i) := by
  rcases (mem_gluedArc_iff H₁ H₂ i _).1 h with ⟨x', hx', he⟩ | ⟨y, hy, he⟩ | ⟨q, -, r, hr, he⟩
  · exact (left H₁ H₂).injOn (mem_piece H₁ H₂ hx'.2) (mem_piece H₁ H₂ hx) he ▸ hx'.1
  · obtain ⟨z, -, hz, rfl, rfl⟩ := (left_eq_right_iff H₁ H₂ (mem_piece H₁ H₂ hx)
      (mem_piece' H₁ H₂ hy.2)).1 he.symm
    refine absurd ⟨_, mem_ball_zero_iff.2 ?_, rfl⟩ hy.2
    have hz2 : 1 / 2 ≤ ‖z‖ := not_lt.1 fun h' => hx ⟨z, mem_ball_zero_iff.2 h', rfl⟩
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, div_lt_iff₀ (by linarith)]
    linarith
  · have hn := norm_neck H₁ H₂ q (show 0 < r by linarith [hr.1])
    have := (left H₁ H₂).injOn (neckPoint_spec H₁ H₂ q ⟨by linarith [hr.1], by linarith [hr.2]⟩).1
      (mem_piece H₁ H₂ hx) he
    exact absurd ⟨_, mem_ball_zero_iff.2 (hn.trans_lt hr.2), this⟩ hx

/-- Outside the disc of radius `1/2` of the second diagram a glued arc is its arc. -/
theorem mem_arc_of_right {i : Fin (2 * k)} {y : H₂.Surface}
    (hy : y ∉ H₂.endChart.symm '' ball 0 (1 / 2)) (h : right H₁ H₂ y ∈ gluedArc H₁ H₂ i) :
    y ∈ range (H₂.arc i) := by
  rcases (mem_gluedArc_iff H₁ H₂ i _).1 h with ⟨x, hx, he⟩ | ⟨y', hy', he⟩ | ⟨q, -, r, hr, he⟩
  · obtain ⟨z, hz1, hz, rfl, rfl⟩ := (left_eq_right_iff H₁ H₂ (mem_piece H₁ H₂ hx.2)
      (mem_piece' H₁ H₂ hy)).1 he
    refine absurd ⟨_, mem_ball_zero_iff.2 ?_, rfl⟩ hy
    have hz2 : 1 / 2 ≤ ‖z‖ := not_lt.1 fun h' => hx.2 ⟨z, mem_ball_zero_iff.2 h', rfl⟩
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, div_lt_iff₀ (by linarith)]
    linarith
  · exact (right H₁ H₂).injOn (mem_piece' H₁ H₂ hy'.2) (mem_piece' H₁ H₂ hy) he ▸ hy'.1
  · exact absurd he.symm
      (disjoint_parts H₁ H₂ (rayPoint_half_mem H₁ q).2 hy q hr).2.2

/-- Different glued arcs are disjoint. -/
theorem pairwise_disjoint_gluedArc :
    Pairwise fun i i' => Disjoint (gluedArc H₁ H₂ i) (gluedArc H₁ H₂ i') := by
  intro i i' hii
  refine disjoint_left.2 fun p hp hp' => ?_
  rcases (mem_gluedArc_iff H₁ H₂ i p).1 hp with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨q, hq, r, hr, rfl⟩
  · have h := (H₁.arc_spec.2 i i' hii).le ⟨hx.1, mem_arc_of_left H₁ H₂ hx.2 hp'⟩
    exact hx.2 ((mem_singleton_iff.1 h).symm ▸ puncture_mem H₁ (by norm_num))
  · have h := (H₂.arc_spec.2 i i' hii).le ⟨hy.1, mem_arc_of_right H₁ H₂ hy.2 hp'⟩
    exact hy.2 ((mem_singleton_iff.1 h).symm ▸ puncture_mem H₂ (by norm_num))
  · rcases (mem_gluedArc_iff H₁ H₂ i' _).1 hp' with
      ⟨x, hx, he⟩ | ⟨y, hy, he⟩ | ⟨q', hq', r', hr', he⟩
    · have hn := norm_neck H₁ H₂ q (show 0 < r by linarith [hr.1])
      have := (left H₁ H₂).injOn (mem_piece H₁ H₂ hx.2)
        (neckPoint_spec H₁ H₂ q ⟨by linarith [hr.1], by linarith [hr.2]⟩).1 he
      exact hx.2 ⟨_, mem_ball_zero_iff.2 (hn.trans_lt hr.2), this.symm⟩
    · have hp₂ : right H₁ H₂ y ∈ gluedArc H₁ H₂ i := he.symm ▸ hp
      have h := (H₂.arc_spec.2 i' i (Ne.symm hii)).le ⟨hy.1, mem_arc_of_right H₁ H₂ hy.2 hp₂⟩
      exact hy.2 ((mem_singleton_iff.1 h).symm ▸ puncture_mem H₂ (by norm_num))
    · obtain ⟨rfl, -⟩ := neckPoint_injective H₁ H₂ (q := q') (q' := q)
        ⟨by linarith [hr'.1], by linarith [hr'.2]⟩ ⟨by linarith [hr.1], by linarith [hr.2]⟩ he
      exact hii (hq.symm.trans hq')

/-- Circles off the chart of the first diagram are smoothly embedded in the glued surface. -/
theorem isSmoothEmbedding_left {c : Circle → H₁.Surface}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (h : ∀ s, c s ∉ H₁.endChart.source) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (left H₁ H₂ ∘ c) := by
  have hs : ∀ s, c s ∈ (left H₁ H₂).source := fun s =>
    mem_piece H₁ H₂ (notMem_disc H₁ (h s) (ball_subset_ball (by norm_num)))
  refine FloerAnalysis.Stab.isSmoothEmbedding_comp_piece (left H₁ H₂)
    ConformalSewing.contMDiffOn_toLeft_symm hs hc.isEmbedding.injective
    (hc.comp_circleExp (by simp)).1 fun s => ?_
  obtain ⟨a, ha, hm⟩ := exists_mul_velocity_comp (left H₁ H₂)
    (ConformalSewing.contMDiffOn_toLeft_symm.mdifferentiableOn (by simp))
    (ConformalSewing.contMDiffOn_toLeft.mdifferentiableOn (by simp)) (hs s)
  rw [hm c s rfl (hc.contMDiff s)]
  exact mul_ne_zero ha (DomainFiniteness.velocity_ne_zero hc s)

/-- Circles off the chart of the second diagram are smoothly embedded in the glued surface. -/
theorem isSmoothEmbedding_right {c : Circle → H₂.Surface}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (h : ∀ s, c s ∉ H₂.endChart.source) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (right H₁ H₂ ∘ c) := by
  have hs : ∀ s, c s ∈ (right H₁ H₂).source := fun s =>
    mem_piece' H₁ H₂ (notMem_disc H₂ (h s) (ball_subset_ball (by norm_num)))
  refine FloerAnalysis.Stab.isSmoothEmbedding_comp_piece (right H₁ H₂)
    ConformalSewing.contMDiffOn_toRight_symm hs hc.isEmbedding.injective
    (hc.comp_circleExp (by simp)).1 fun s => ?_
  obtain ⟨a, ha, hm⟩ := exists_mul_velocity_comp (right H₁ H₂)
    (ConformalSewing.contMDiffOn_toRight_symm.mdifferentiableOn (by simp))
    (ConformalSewing.contMDiffOn_toRight.mdifferentiableOn (by simp)) (hs s)
  rw [hm c s rfl (hc.contMDiff s)]
  exact mul_ne_zero ha (DomainFiniteness.velocity_ne_zero hc s)

/-- The upper circles of the glued diagram. -/
def upperCircle : Fin H₁.genus ⊕ Fin H₂.genus → Circle → GluedSurface H₁ H₂ :=
  Sum.elim (fun j => left H₁ H₂ ∘ H₁.beta j) fun j => right H₁ H₂ ∘ H₂.beta j

/-- A smoothly embedded circle along the glued arc. -/
def gluedArcCircle (i : Fin (2 * k)) : Circle → GluedSurface H₁ H₂ :=
  (exists_gluedArc_circle H₁ H₂ i).choose

theorem range_gluedArcCircle (i : Fin (2 * k)) :
    range (gluedArcCircle H₁ H₂ i) = gluedArc H₁ H₂ i :=
  (exists_gluedArc_circle H₁ H₂ i).choose_spec.2

/-- The lower circles of the glued diagram: the α-circles of both and the glued arcs. -/
def lowerCircle :
    (Fin H₁.alphaCount ⊕ Fin H₂.alphaCount) ⊕ Fin (2 * k) → Circle → GluedSurface H₁ H₂ :=
  Sum.elim (Sum.elim (fun i => left H₁ H₂ ∘ H₁.alpha i) fun i => right H₁ H₂ ∘ H₂.alpha i)
    (gluedArcCircle H₁ H₂)

/-- The upper circles are smoothly embedded and disjoint. -/
theorem upperCircle_spec :
    (∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (upperCircle H₁ H₂ j)) ∧
      Pairwise fun j j' =>
        Disjoint (range (upperCircle H₁ H₂ j)) (range (upperCircle H₁ H₂ j')) := by
  refine ⟨?_, fun j j' hjj => disjoint_left.2 fun p hp hp' => ?_⟩
  · rintro (j | j)
    · exact isSmoothEmbedding_left H₁ H₂ (H₁.circle_spec.1 j).1 (beta_notMem H₁ j)
    · exact isSmoothEmbedding_right H₁ H₂ (H₂.circle_spec.1 j).1 (beta_notMem H₂ j)
  obtain ⟨s, rfl⟩ := hp
  obtain ⟨t, ht⟩ := hp'
  have hl : ∀ j s, H₁.beta j s ∈ (left H₁ H₂).source := fun j s =>
    mem_piece H₁ H₂ (notMem_disc H₁ (beta_notMem H₁ j s) (ball_subset_ball (by norm_num)))
  have hr : ∀ j s, H₂.beta j s ∈ (right H₁ H₂).source := fun j s =>
    mem_piece' H₁ H₂ (notMem_disc H₂ (beta_notMem H₂ j s) (ball_subset_ball (by norm_num)))
  rcases j with j | j <;> rcases j' with j' | j'
  · exact disjoint_left.1 (H₁.circle_spec.2.2.1 fun e => hjj (congrArg _ e)) (mem_range_self s)
      ⟨t, (left H₁ H₂).injOn (hl j' t) (hl j s) ht⟩
  · exact left_ne_right H₁ H₂ (beta_notMem H₁ j s) (hr j' t) ht.symm
  · exact left_ne_right H₁ H₂ (beta_notMem H₁ j' t) (hr j s) ht
  · exact disjoint_left.1 (H₂.circle_spec.2.2.1 fun e => hjj (congrArg _ e)) (mem_range_self s)
      ⟨t, (right H₁ H₂).injOn (hr j' t) (hr j s) ht⟩

/-- The lower circles are smoothly embedded and disjoint. -/
theorem lowerCircle_spec :
    (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (lowerCircle H₁ H₂ i)) ∧
      Pairwise fun i i' =>
        Disjoint (range (lowerCircle H₁ H₂ i)) (range (lowerCircle H₁ H₂ i')) := by
  refine ⟨?_, fun i i' hii => disjoint_left.2 fun p hp hp' => ?_⟩
  · rintro ((i | i) | i)
    · exact isSmoothEmbedding_left H₁ H₂ (H₁.circle_spec.2.1 i).1 (alpha_notMem H₁ i)
    · exact isSmoothEmbedding_right H₁ H₂ (H₂.circle_spec.2.1 i).1 (alpha_notMem H₂ i)
    · exact (exists_gluedArc_circle H₁ H₂ i).choose_spec.1
  have hl : ∀ i s, H₁.alpha i s ∉ H₁.endChart.symm '' ball 0 (1 / 2) := fun i s =>
    notMem_disc H₁ (alpha_notMem H₁ i s) (ball_subset_ball (by norm_num))
  have hr : ∀ i s, H₂.alpha i s ∉ H₂.endChart.symm '' ball 0 (1 / 2) := fun i s =>
    notMem_disc H₂ (alpha_notMem H₂ i s) (ball_subset_ball (by norm_num))
  have key : ∀ (a : Fin H₁.alphaCount ⊕ Fin H₂.alphaCount) (i : Fin (2 * k)) p,
      p ∈ range (lowerCircle H₁ H₂ (.inl a)) → p ∉ gluedArc H₁ H₂ i := by
    rintro (a | a) i p ⟨s, rfl⟩ h
    · exact disjoint_left.1 ((H₁.arc_spec.1 i).2.2.2 a) (mem_arc_of_left H₁ H₂ (hl a s) h)
        (mem_range_self s)
    · exact disjoint_left.1 ((H₂.arc_spec.1 i).2.2.2 a) (mem_arc_of_right H₁ H₂ (hr a s) h)
        (mem_range_self s)
  rcases i with i | i <;> rcases i' with i' | i'
  · obtain ⟨s, rfl⟩ := hp
    obtain ⟨t, ht⟩ := hp'
    rcases i with i | i <;> rcases i' with i' | i'
    · exact disjoint_left.1 (H₁.circle_spec.2.2.2 fun e => hii (congrArg (Sum.inl ∘ Sum.inl) e))
        (mem_range_self s)
        ⟨t, (left H₁ H₂).injOn (mem_piece H₁ H₂ (hl i' t)) (mem_piece H₁ H₂ (hl i s)) ht⟩
    · exact left_ne_right H₁ H₂ (alpha_notMem H₁ i s) (mem_piece' H₁ H₂ (hr i' t)) ht.symm
    · exact left_ne_right H₁ H₂ (alpha_notMem H₁ i' t) (mem_piece' H₁ H₂ (hr i s)) ht
    · exact disjoint_left.1 (H₂.circle_spec.2.2.2 fun e => hii (congrArg (Sum.inl ∘ Sum.inr) e))
        (mem_range_self s)
        ⟨t, (right H₁ H₂).injOn (mem_piece' H₁ H₂ (hr i' t)) (mem_piece' H₁ H₂ (hr i s)) ht⟩
  · exact key i i' p hp (range_gluedArcCircle H₁ H₂ i' ▸ hp')
  · exact key i' i p hp' (range_gluedArcCircle H₁ H₂ i ▸ hp)
  · exact disjoint_left.1 (pairwise_disjoint_gluedArc H₁ H₂ fun e => hii (congrArg _ e))
      (range_gluedArcCircle H₁ H₂ i ▸ hp) (range_gluedArcCircle H₁ H₂ i' ▸ hp')

/-- The two families cross transversely. -/
theorem crosses : ∀ i j s t, lowerCircle H₁ H₂ i s = upperCircle H₁ H₂ j t →
    ((starRingEnd ℂ) (velocity (lowerCircle H₁ H₂ i) s) *
      velocity (upperCircle H₁ H₂ j) t).im ≠ 0 := by
  intro i j s t h
  have hLe := ConformalSewing.contMDiffOn_toLeft_symm (c := endCoordinates H₁) (i := 0)
    (d := endCoordinates H₂) (j := 0) |>.mdifferentiableOn (by simp)
  have hLe' := ConformalSewing.contMDiffOn_toLeft (c := endCoordinates H₁) (i := 0)
    (d := endCoordinates H₂) (j := 0) |>.mdifferentiableOn (by simp)
  have hRe := ConformalSewing.contMDiffOn_toRight_symm (c := endCoordinates H₁) (i := 0)
    (d := endCoordinates H₂) (j := 0) |>.mdifferentiableOn (by simp)
  have hRe' := ConformalSewing.contMDiffOn_toRight (c := endCoordinates H₁) (i := 0)
    (d := endCoordinates H₂) (j := 0) |>.mdifferentiableOn (by simp)
  have hemb := (lowerCircle_spec H₁ H₂).1 i
  have htends := hemb.isEmbedding.continuous.tendsto s
  rcases j with j | j
  · have hb : H₁.beta j t ∉ H₁.endChart.source := beta_notMem H₁ j t
    have hb2 : H₁.beta j t ∉ H₁.endChart.symm '' ball 0 (1 / 2) :=
      notMem_disc H₁ hb (ball_subset_ball (by norm_num))
    have hbs := mem_piece H₁ H₂ hb2
    have hbc := ((H₁.circle_spec.1 j).1.contMDiff t)
    -- near the crossing the lower circle stays in the first piece, on one lower curve
    suffices ∃ a : Circle → H₁.Surface, Topology.IsEmbedding a ∧ ∃ u,
        a u = H₁.beta j t ∧ ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ a u ∧ velocity a u ≠ 0 ∧
        ((starRingEnd ℂ) (velocity a u) * velocity (H₁.beta j) t).im ≠ 0 ∧
        ∀ᶠ w in 𝓝 s, lowerCircle H₁ H₂ i w ∈ left H₁ H₂ '' (range a ∩ (left H₁ H₂).source) by
      obtain ⟨a, ha, u, hu, hau, hv, hne, hsub⟩ := this
      exact crossing_comp (left H₁ H₂) hLe hLe' hemb ha hau hv hbc (hu.symm ▸ hbs) hu
        (h.trans (congrArg (left H₁ H₂) hu.symm)) hsub hne
    rcases i with (i | i) | i
    · have he := (left H₁ H₂).injOn
        (mem_piece H₁ H₂ (notMem_disc H₁ (alpha_notMem H₁ i s) (ball_subset_ball (by norm_num))))
        hbs h
      exact ⟨_, (H₁.circle_spec.2.1 i).1.isEmbedding, s, he, (H₁.circle_spec.2.1 i).1.contMDiff s,
        DomainFiniteness.velocity_ne_zero (H₁.circle_spec.2.1 i).1 s, H₁.transverse.1 i j s t he,
        Eventually.of_forall fun w => ⟨_, ⟨mem_range_self w, mem_piece H₁ H₂
          (notMem_disc H₁ (alpha_notMem H₁ i w) (ball_subset_ball (by norm_num)))⟩, rfl⟩⟩
    · exact absurd h.symm (left_ne_right H₁ H₂ hb (mem_piece' H₁ H₂
        (notMem_disc H₂ (alpha_notMem H₂ i s) (ball_subset_ball (by norm_num)))))
    · obtain ⟨u, hu⟩ := mem_arc_of_left H₁ H₂ (i := i) hb2
        (range_gluedArcCircle H₁ H₂ i ▸ ⟨s, h⟩)
      have hu1 : u ≠ 1 := fun e => hb (by
        rw [← hu, e, (H₁.arc_spec.1 i).2.1]; exact H₁.endChart_spec.1)
      refine ⟨_, (H₁.arc_spec.1 i).1, u, hu, ((H₁.arc_spec.1 i).2.2.1 u hu1).1,
        ((H₁.arc_spec.1 i).2.2.1 u hu1).2, H₁.transverse.2 i j u t hu, ?_⟩
      set K := H₁.endChart.symm '' closedBall 0 (1 / 2) with hK
      have hKc : IsClosed K := (((isCompact_closedBall (0 : ℂ) (1 / 2)).image_of_continuousOn
        (H₁.endChart.continuousOn_symm.mono (by
          rw [H₁.endChart_spec.2.2.1]; exact closedBall_subset_ball (by norm_num))))).isClosed
      have hsub : Kᶜ ⊆ (left H₁ H₂).source := fun x hx =>
        mem_piece H₁ H₂ fun hx' => hx (image_mono ball_subset_closedBall hx')
      have hopen := (left H₁ H₂).isOpen_image_of_subset_source hKc.isOpen_compl hsub
      have hmem : lowerCircle H₁ H₂ (.inr i) s ∈ left H₁ H₂ '' Kᶜ :=
        ⟨_, notMem_disc H₁ hb (closedBall_subset_ball (by norm_num)), h.symm⟩
      filter_upwards [htends.eventually (hopen.mem_nhds hmem)] with w ⟨x, hx, hxw⟩
      exact ⟨x, ⟨mem_arc_of_left H₁ H₂ (fun hx' => hx (image_mono ball_subset_closedBall hx'))
        (range_gluedArcCircle H₁ H₂ i ▸ ⟨w, hxw.symm⟩), hsub hx⟩, hxw⟩
  · have hb : H₂.beta j t ∉ H₂.endChart.source := beta_notMem H₂ j t
    have hb2 : H₂.beta j t ∉ H₂.endChart.symm '' ball 0 (1 / 2) :=
      notMem_disc H₂ hb (ball_subset_ball (by norm_num))
    have hbs := mem_piece' H₁ H₂ hb2
    have hbc := ((H₂.circle_spec.1 j).1.contMDiff t)
    suffices ∃ a : Circle → H₂.Surface, Topology.IsEmbedding a ∧ ∃ u,
        a u = H₂.beta j t ∧ ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ a u ∧ velocity a u ≠ 0 ∧
        ((starRingEnd ℂ) (velocity a u) * velocity (H₂.beta j) t).im ≠ 0 ∧
        ∀ᶠ w in 𝓝 s, lowerCircle H₁ H₂ i w ∈ right H₁ H₂ '' (range a ∩ (right H₁ H₂).source) by
      obtain ⟨a, ha, u, hu, hau, hv, hne, hsub⟩ := this
      exact crossing_comp (right H₁ H₂) hRe hRe' hemb ha hau hv hbc (hu.symm ▸ hbs) hu
        (h.trans (congrArg (right H₁ H₂) hu.symm)) hsub hne
    rcases i with (i | i) | i
    · exact absurd h (left_ne_right H₁ H₂ (alpha_notMem H₁ i s) hbs)
    · have he := (right H₁ H₂).injOn
        (mem_piece' H₁ H₂ (notMem_disc H₂ (alpha_notMem H₂ i s) (ball_subset_ball (by norm_num))))
        hbs h
      exact ⟨_, (H₂.circle_spec.2.1 i).1.isEmbedding, s, he, (H₂.circle_spec.2.1 i).1.contMDiff s,
        DomainFiniteness.velocity_ne_zero (H₂.circle_spec.2.1 i).1 s, H₂.transverse.1 i j s t he,
        Eventually.of_forall fun w => ⟨_, ⟨mem_range_self w, mem_piece' H₁ H₂
          (notMem_disc H₂ (alpha_notMem H₂ i w) (ball_subset_ball (by norm_num)))⟩, rfl⟩⟩
    · obtain ⟨u, hu⟩ := mem_arc_of_right H₁ H₂ (i := i) hb2
        (range_gluedArcCircle H₁ H₂ i ▸ ⟨s, h⟩)
      have hu1 : u ≠ 1 := fun e => hb (by
        rw [← hu, e, (H₂.arc_spec.1 i).2.1]; exact H₂.endChart_spec.1)
      refine ⟨_, (H₂.arc_spec.1 i).1, u, hu, ((H₂.arc_spec.1 i).2.2.1 u hu1).1,
        ((H₂.arc_spec.1 i).2.2.1 u hu1).2, H₂.transverse.2 i j u t hu, ?_⟩
      set K := H₂.endChart.symm '' closedBall 0 (1 / 2) with hK
      have hKc : IsClosed K := (((isCompact_closedBall (0 : ℂ) (1 / 2)).image_of_continuousOn
        (H₂.endChart.continuousOn_symm.mono (by
          rw [H₂.endChart_spec.2.2.1]; exact closedBall_subset_ball (by norm_num))))).isClosed
      have hsub : Kᶜ ⊆ (right H₁ H₂).source := fun x hx =>
        mem_piece' H₁ H₂ fun hx' => hx (image_mono ball_subset_closedBall hx')
      have hopen := (right H₁ H₂).isOpen_image_of_subset_source hKc.isOpen_compl hsub
      have hmem : lowerCircle H₁ H₂ (.inr i) s ∈ right H₁ H₂ '' Kᶜ :=
        ⟨_, notMem_disc H₂ hb (closedBall_subset_ball (by norm_num)), h.symm⟩
      filter_upwards [htends.eventually (hopen.mem_nhds hmem)] with w ⟨y, hy, hyw⟩
      exact ⟨y, ⟨mem_arc_of_right H₁ H₂ (fun hy' => hy (image_mono ball_subset_closedBall hy'))
        (range_gluedArcCircle H₁ H₂ i ▸ ⟨w, hyw.symm⟩), hsub hy⟩, hyw⟩

end BorderedFloer.Gluing
