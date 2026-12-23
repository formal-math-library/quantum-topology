/-
The drawn surface near a point of the link outside the boxes.
-/
import Canon.Knot.StateSurface.Proofs.Model.Lateral
import Canon.Knot.StateSurface.Proofs.Model.Slope
import Canon.Knot.StateSurface.Proofs.Model.Band

/-!
# The surface along the edges of a diagram

Near a point of a curve of the diagram outside the boxes the drawn surface is the disc of one
state circle. In lateral coordinates `(t, w)` and height `z` it lies in `z ≤ 0`, meets each line
`t, z = const` in one point at most and, for small `z ≤ 0`, near the curve.

## Main result

* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.edge_section`
-/

open Set Filter Topology Metric

noncomputable section

namespace SkeinStructure.StateSurface

open Diagram Diagram.PlaneDiagram

variable {n : ℕ} {D : PlaneDiagram n} {X : BoxSystem D}

namespace BoxSystem

/-- Near a point outside the boxes the state circles are the curve through it. -/
theorem eventually_mem_stateCurves_lateral {i : Fin n} {t₀ : ℝ}
    (h : D i t₀ ∉ ⋃ x, X.box x '' square) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, 0), X.lateral i p.1 p.2 ∈ X.stateCurves ↔ p.2 = 0 := by
  obtain ⟨e, he, hev⟩ := X.exists_lateral_chart i t₀
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 (e.open_source.mem_nhds he)
  obtain ⟨V, hV, hVp⟩ := exists_nhds_params D (D i t₀)
    (O := fun i' => {r | i' = i ∧ r ∈ near t₀ η})
    (fun i' => isOpen_const.and (isOpen_near t₀ η))
    (fun i' r k hr => ⟨hr.1, near_periodic hr.2⟩)
    (fun i' r hr => by
      by_cases hs : SameParam i' i r t₀
      · obtain ⟨rfl, k, hk⟩ := hs
        exact ⟨rfl, k, by rw [hk, sub_self, abs_zero]; exact hη⟩
      · exact absurd (X.crossings_subset ⟨i', i, r, t₀, hr, rfl, hs⟩) h)
  have hc : ContinuousAt (fun p : ℝ × ℝ => X.lateral i p.1 p.2) (t₀, 0) :=
    (X.contDiff_lateral i).continuous.continuousAt
  have hq : X.lateral i t₀ 0 = D i t₀ := X.lateral_zero i t₀
  filter_upwards [hc.preimage_mem_nhds (show V ∈ 𝓝 (X.lateral i t₀ 0) by rwa [hq]),
    hc.preimage_mem_nhds (show (⋃ x, X.box x '' square)ᶜ ∈ 𝓝 (X.lateral i t₀ 0) by
      rw [hq]; exact X.isCompact_boxes.isClosed.isOpen_compl.mem_nhds h),
    Metric.ball_mem_nhds (t₀, (0 : ℝ)) hη] with p hpV hpB hp
  constructor
  · rintro (⟨hr, -⟩ | hr)
    · obtain ⟨i', r, hir⟩ := mem_iUnion.1 hr
      obtain ⟨rfl, k, hk⟩ := hVp i' r (hir ▸ hpV)
      have h0 : (r - k * (2 * Real.pi), (0 : ℝ)) ∈ e.source := hball (by
        rw [mem_ball, Prod.dist_eq, Real.dist_eq, dist_self]
        exact max_lt (by rwa [sub_right_comm] at hk) hη)
      refine congrArg Prod.snd (e.injOn (hball hp) h0 ?_)
      rw [hev, hev, X.lateral_zero, (D.periodic i').sub_int_mul_eq k, hir]
    · obtain ⟨x, q, hq', he'⟩ := mem_iUnion.1 hr
      refine (hpB (mem_iUnion.2 ⟨x, q, ?_, he'⟩)).elim
      obtain ⟨s, u, hs, hu, rfl⟩ := hq'
      rcases hs with rfl | rfl <;>
        exact ⟨⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩,
          by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
  · intro h0
    obtain ⟨t, w⟩ := p
    obtain rfl : w = 0 := h0
    rw [mem_preimage, X.lateral_zero] at hpB
    simp only [X.lateral_zero]
    exact Or.inl ⟨mem_iUnion.2 ⟨i, t, rfl⟩, hpB⟩

namespace StateDiscs

variable (S : X.StateDiscs) {δ : ℝ}

/-- Near a point of a state circle outside the boxes the surface is the disc of the circle. -/
theorem eventually_mem_surface_iff {j : Fin S.count} {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ S.circle j) (h : q ∉ ⋃ x, X.box x '' square) :
    ∀ᶠ p : EuclideanSpace ℝ (Fin 2) × ℝ in 𝓝 (q, 0),
      lift p.1 p.2 ∈ S.surface δ ↔ p.1 ∈ S.disc j ∧ p.2 = -S.depth j p.1 := by
  have hoff : ∀ᶠ p : EuclideanSpace ℝ (Fin 2) × ℝ in 𝓝 (q, 0),
      ∀ k, k ≠ j → p.1 ∈ S.disc k → p.2 ≠ -S.depth k p.1 := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : k = j
    · exact Eventually.of_forall fun p hp => absurd hk hp
    refine (S.eventually_off_disc k fun hqk => ?_).mono fun p hp _ => hp
    have ho : q ∈ S.openDisc k := by
      rw [S.disc_eq k] at hqk
      exact hqk.resolve_right fun hc => disjoint_left.1 (S.disjoint hk) hc hq
    linarith [S.depth_pos ho]
  filter_upwards [hoff, continuous_fst.continuousAt.eventually
    (X.isCompact_boxes.isClosed.isOpen_compl.mem_nhds h)] with p hp hpB
  constructor
  · rintro (hd | hb)
    · obtain ⟨k, z, hz⟩ := mem_iUnion.1 hd
      obtain ⟨hpq, hpz⟩ := lift_inj.1 hz
      have hmem : p.1 ∈ S.disc k := hpq ▸ ⟨z, z.2, rfl⟩
      rw [hpq] at hpz
      by_cases hk : k = j
      · exact hk ▸ ⟨hmem, hpz.symm⟩
      · exact absurd hpz.symm (hp k hk hmem)
    · obtain ⟨x, s, hs, u, hu, he⟩ := mem_iUnion.1 hb
      refine (hpB (mem_iUnion.2 ⟨x, _, ?_, (lift_inj.1 he).1.symm⟩)).elim
      exact ⟨⟨by nlinarith [hs.1, hs.2, hu.1, hu.2], by nlinarith [hs.1, hs.2, hu.1, hu.2]⟩,
        by nlinarith [hs.1, hs.2, hu.1, hu.2], by nlinarith [hs.1, hs.2, hu.1, hu.2]⟩
  · rintro ⟨⟨w, hw, hwp⟩, hp2⟩
    exact Or.inl (mem_iUnion.2 ⟨j, ⟨w, hw⟩, by rw [discMap, hwp, hp2]⟩)

/-- **The section along an edge.** Outside the boxes the surface lies below the plane, meets each
short lateral segment once at most and, below the plane and near it, once. -/
theorem edge_section {i : Fin n} {t₀ : ℝ} (h : D i t₀ ∉ ⋃ x, X.box x '' square) :
    (∀ᶠ p : ℝ × ℝ × ℝ × ℝ in 𝓝 (t₀, 0, 0, 0),
      lift (X.lateral i p.1 p.2.1) p.2.2.2 ∈ S.surface δ → p.2.2.2 ≤ 0 ∧
        (lift (X.lateral i p.1 p.2.2.1) p.2.2.2 ∈ S.surface δ → p.2.1 = p.2.2.1)) ∧
      ∀ ρ > 0, ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, 0), p.2 ≤ 0 →
        ∃ w, |w| ≤ ρ ∧ lift (X.lateral i p.1 w) p.2 ∈ S.surface δ := by
  obtain ⟨j, hj⟩ : ∃ j, D i t₀ ∈ S.circle j := by
    have hq : D i t₀ ∈ X.stateCurves := Or.inl ⟨mem_iUnion.2 ⟨i, t₀, rfl⟩, h⟩
    rw [← S.iUnion_eq] at hq
    exact mem_iUnion.1 hq
  obtain ⟨A, hA⟩ := X.exists_hasStrictFDerivAt_lateral i t₀
  have hlat : Continuous fun p : ℝ × ℝ => X.lateral i p.1 p.2 :=
    (X.contDiff_lateral i).continuous
  obtain ⟨σ, hσ, hside, c, hc, hgain⟩ := S.exists_side (j := j) (g := fun _ => 0)
    (Γ := fun p => X.lateral i p.1 p.2) hA (LipschitzWith.const (α := ℝ) (0 : ℝ))
    (by rwa [X.lateral_zero]) (X.eventually_mem_stateCurves_lateral h)
  simp only [sub_zero] at hside hgain
  have hσσ : σ * σ = 1 := by rcases hσ with e | e <;> rw [e] <;> norm_num
  have htend : Tendsto (fun p : ℝ × ℝ × ℝ => (X.lateral i p.1 p.2.1, p.2.2)) (𝓝 (t₀, 0, 0))
      (𝓝 (D i t₀, 0)) := by
    have hcont : Continuous fun p : ℝ × ℝ × ℝ => (X.lateral i p.1 p.2.1, p.2.2) :=
      (hlat.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)
    exact hcont.tendsto' _ _ (by rw [X.lateral_zero])
  have hF : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (t₀, 0, 0), lift (X.lateral i p.1 p.2.1) p.2.2 ∈ S.surface δ ↔
      0 ≤ σ * p.2.1 ∧ p.2.2 = -S.depth j (X.lateral i p.1 p.2.1) := by
    have hproj : Tendsto (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) (𝓝 (t₀, 0, 0)) (𝓝 (t₀, 0)) :=
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto _
    filter_upwards [htend.eventually (S.eventually_mem_surface_iff hj h),
      hproj.eventually hside] with p h1 h2
    rw [h1, h2.1]
  constructor
  · have h1 : Tendsto (fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2.2))
        (𝓝 (t₀, 0, 0, 0)) (𝓝 (t₀, 0, 0)) :=
      (Continuous.prodMk continuous_fst (by fun_prop)).tendsto _
    have h2 : Tendsto (fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.2.1, p.2.2.2))
        (𝓝 (t₀, 0, 0, 0)) (𝓝 (t₀, 0, 0)) :=
      (Continuous.prodMk continuous_fst (by fun_prop)).tendsto _
    have h3 : Tendsto (fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2.1))
        (𝓝 (t₀, 0, 0, 0)) (𝓝 (t₀, 0, 0)) :=
      (Continuous.prodMk continuous_fst (by fun_prop)).tendsto _
    have h4 : Tendsto (fun p : ℝ × ℝ × ℝ × ℝ => (p.1, p.2.2.1, p.2.1))
        (𝓝 (t₀, 0, 0, 0)) (𝓝 (t₀, 0, 0)) :=
      (Continuous.prodMk continuous_fst (by fun_prop)).tendsto _
    filter_upwards [h1.eventually hF, h2.eventually hF, h3.eventually hgain,
      h4.eventually hgain] with p e1 e2 g1 g2 hm
    obtain ⟨hw, hz⟩ := e1.1 hm
    refine ⟨by linarith [S.depth_nonneg j (X.lateral i p.1 p.2.1)], fun hm' => ?_⟩
    obtain ⟨hw', hz'⟩ := e2.1 hm'
    by_contra hne
    have hpos : 0 < c * |p.2.2.1 - p.2.1| := mul_pos hc (abs_pos.2 (sub_ne_zero.2 (Ne.symm hne)))
    have hne' : σ * p.2.1 ≠ σ * p.2.2.1 := fun e => hne
      (mul_left_cancel₀ (by rcases hσ with e' | e' <;> rw [e'] <;> norm_num) e)
    rcases hne'.lt_or_gt with hlt | hlt
    · have := g1 hw hlt
      linarith
    · have := g2 hw' hlt
      rw [abs_sub_comm] at this
      linarith
  · intro ρ hρ
    obtain ⟨r₀, hr₀, hr⟩ := Metric.eventually_nhds_iff.1 (hF.and hgain)
    set ρ' := min ρ (r₀ / 2) with hρ'
    have hρ'0 : 0 < ρ' := lt_min hρ (half_pos hr₀)
    have hbox : ∀ t a b, |t - t₀| < r₀ → |a| < r₀ → |b| < r₀ →
        dist ((t, a, b) : ℝ × ℝ × ℝ) (t₀, 0, 0) < r₀ := fun t a b ht ha hb => by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
      exact max_lt ht (max_lt ha hb)
    have habs : ∀ a, |σ * a| = |a| := fun a => by
      rcases hσ with e | e <;> rw [e] <;> simp
    have hzero : ∀ᶠ t in 𝓝 t₀, S.depth j (X.lateral i t 0) = 0 := by
      filter_upwards [((continuous_id.prodMk continuous_const).tendsto' t₀ (t₀, (0 : ℝ))
          rfl).eventually
        hside] with t ht
      exact S.depth_eq_zero (ht.2.2 rfl)
    filter_upwards [Metric.ball_mem_nhds (t₀, (0 : ℝ)) (lt_min hr₀ (mul_pos hc hρ'0)),
      continuous_fst.continuousAt.eventually hzero] with p hp h0 hp0
    obtain ⟨t, z⟩ := p
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, max_lt_iff] at hp
    have ht : |t - t₀| < r₀ := hp.1.trans_le (min_le_left _ _)
    have hρr : ρ' < r₀ := (min_le_right _ _).trans_lt (half_lt_self hr₀)
    have hg := (hr (hbox t 0 (σ * ρ') ht (by rwa [abs_zero])
      (by rwa [habs, abs_of_pos hρ'0]))).2 (by simp) (by simp [← mul_assoc, hσσ, hρ'0])
    simp only at hg
    rw [h0, zero_add, sub_zero, habs, abs_of_pos hρ'0] at hg
    have hz : -z ∈ Icc (S.depth j (X.lateral i t (σ * 0)))
        (S.depth j (X.lateral i t (σ * ρ'))) := by
      rw [mul_zero, h0]
      exact ⟨by linarith, by linarith [neg_le_abs z, hp.2.trans_le (min_le_right _ _)]⟩
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc hρ'0.le
      (((S.continuous_depth j).comp (hlat.comp (continuous_const.prodMk
        (continuous_const.mul continuous_id)))).continuousOn) hz
    refine ⟨σ * u, ?_, ?_⟩
    · rw [habs, abs_of_nonneg hu.1]
      exact hu.2.trans (min_le_left _ _)
    · have := (hr (hbox t (σ * u) z ht (by
        rw [habs, abs_of_nonneg hu.1]; linarith [hu.2])
        (hp.2.trans_le (min_le_left _ _)))).1
      refine this.2 ⟨?_, ?_⟩
      · show 0 ≤ σ * (σ * u)
        rw [← mul_assoc, hσσ, one_mul]
        exact hu.1
      · show z = -S.depth j (X.lateral i t (σ * u))
        simp only [Function.comp_apply, Pi.mul_apply, id_eq] at hu'
        linarith

end StateDiscs

end BoxSystem

end SkeinStructure.StateSurface
