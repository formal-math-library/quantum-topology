/-
Finitely many non-negative domains with given multiplicities at the puncture of a bordered diagram.
-/
import Canon.BorderedFloer.AnalyticDiagram
import Canon.Lemmas.FloerAnalysis.Diag.Regions
import Canon.Lemmas.FloerAnalysis.HAT.Finiteness
import Canon.Lemmas.FloerAnalysis.TRI.CosetFiniteness
import Canon.Lemmas.HeegaardFloer.SmoothCircle

/-!
# Finiteness of domains from provincial admissibility

The curves of a bordered diagram cut the surface into finitely many regions: away from the
puncture two transverse arcs cut a neighbourhood into four pieces, and at the puncture the rays
cut the chart into sectors.  So finitely many points meet every region, a domain is its values at
these points, and in a provincially admissible diagram there are only finitely many non-negative
domains that differ by periodic domains and agree near the puncture.

## Main results

* `BorderedFloer.DomainFiniteness.exists_finite_meetsEveryRegion`: finitely many marked points.
* `BorderedFloer.DomainFiniteness.finite_nonneg_domains`: the finiteness for a provincially
  admissible diagram; `finite_nonneg_domains_of_isAdmissible` for an admissible one.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.DomainFiniteness

/-- A smoothly embedded circle of a Riemann surface has a non-zero velocity everywhere. -/
theorem velocity_ne_zero {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {c : Circle → S} (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (s : Circle) :
    velocity c s ≠ 0 := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨hγ, -, hd, -⟩ := hc.comp_circleExp (by simp)
  exact fun h => hd θ (SmoothEmbedding.mfderiv_eq_zero_of_deriv_chartAt_eq_zero
    ((hγ θ).mdifferentiableAt (by simp)) h)

/-- Near a point where it is smooth an embedded closed curve is a differentiable arc. -/
theorem exists_arc {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {c : Circle → S} (hc : Topology.IsEmbedding c) {s₀ : Circle}
    (hs : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c s₀) :
    ∃ F : ℝ → ℂ, ContDiffAt ℝ 1 F 0 ∧ HasDerivAt F (velocity c s₀) 0 ∧
      F 0 = chartAt ℂ (c s₀) (c s₀) ∧
      ∀ r > 0, ∀ᶠ x in 𝓝 (c s₀), x ∈ range c →
        ∃ s, |s| < r ∧ chartAt ℂ (c s₀) x = F s := by
  set p := c s₀ with hp
  set F : ℝ → ℂ := fun θ => chartAt ℂ p (c (s₀ * Circle.exp θ)) with hF
  have hFd : ContDiffAt ℝ 1 F 0 := by
    have hrot : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 fun θ : ℝ => s₀ * Circle.exp θ :=
      contMDiff_const.mul (contMDiff_circleExp.of_le le_top)
    have h0 : s₀ * Circle.exp 0 = s₀ := by simp
    have hcs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (fun θ : ℝ => c (s₀ * Circle.exp θ)) 0 :=
      ContMDiffAt.comp (0 : ℝ) (g := c) (h0.symm ▸ hs.of_le (by simp)) (hrot 0)
    have hchart : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (chartAt ℂ p) p :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)
        (mem_chart_source ℂ p)
    exact contMDiffAt_iff_contDiffAt.1
      (ContMDiffAt.comp (0 : ℝ) (g := chartAt ℂ p) (by simpa [hp] using hchart) hcs)
  refine ⟨F, hFd, (hFd.differentiableAt one_ne_zero).hasDerivAt, by simp [hF, hp], fun r hr => ?_⟩
  have ho : IsOpen ((fun θ : ℝ => s₀ * Circle.exp θ) '' Metric.ball 0 r) := by
    rw [← Set.image_image (fun u => s₀ * u) Circle.exp]
    exact (Homeomorph.mulLeft s₀).isOpenMap _
      (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _ Metric.isOpen_ball)
  obtain ⟨O, hO, hOc⟩ := hc.isInducing.isOpen_iff.1 ho
  have hpO : p ∈ O := by
    have : s₀ ∈ c ⁻¹' O := hOc.symm ▸ ⟨0, Metric.mem_ball_self hr, by simp⟩
    exact this
  filter_upwards [hO.mem_nhds hpO] with x hx hxc
  obtain ⟨s, rfl⟩ := hxc
  obtain ⟨θ, hθ, rfl⟩ : s ∈ (fun θ : ℝ => s₀ * Circle.exp θ) '' Metric.ball 0 r :=
    hOc ▸ hx
  exact ⟨θ, by simpa [Real.dist_eq] using hθ, rfl⟩

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The curves that meet the punctured surface in the lower set: circles, then arcs. -/
def alphaCurve : Fin H.alphaCount ⊕ Fin (2 * k) → Circle → H.Surface :=
  Sum.elim H.alpha H.arc

/-- The lower set without the puncture is covered by the curves. -/
theorem exists_alphaCurve {p : H.Surface} (hp : p ∈ H.alphaSet) (hne : p ≠ H.puncture) :
    ∃ i s, alphaCurve H i s = p := by
  rcases hp with (hp | hp) | hp
  · exact absurd hp hne
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hp
    exact ⟨.inl i, s, rfl⟩
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hp
    exact ⟨.inr i, s, rfl⟩

/-- Each lower curve is embedded and, off the puncture, smooth of non-zero velocity. -/
theorem alphaCurve_spec (i : Fin H.alphaCount ⊕ Fin (2 * k)) :
    Topology.IsEmbedding (alphaCurve H i) ∧ ∀ s, alphaCurve H i s ≠ H.puncture →
      ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (alphaCurve H i) s ∧ velocity (alphaCurve H i) s ≠ 0 := by
  rcases i with i | i
  · exact ⟨(H.circle_spec.2.1 i).1.isEmbedding, fun s _ =>
      ⟨(H.circle_spec.2.1 i).1.contMDiff s, velocity_ne_zero (H.circle_spec.2.1 i).1 s⟩⟩
  · exact ⟨(H.arc_spec.1 i).1, fun s hs =>
      (H.arc_spec.1 i).2.2.1 s fun h => hs (h ▸ (H.arc_spec.1 i).2.1)⟩

/-- Two lower curves meet at the puncture at most. -/
theorem eq_of_mem_range_alphaCurve {p : H.Surface} (hne : p ≠ H.puncture)
    {i i' : Fin H.alphaCount ⊕ Fin (2 * k)} (h : p ∈ range (alphaCurve H i))
    (h' : p ∈ range (alphaCurve H i')) : i = i' := by
  by_contra hii
  rcases i with i | i <;> rcases i' with i' | i'
  · exact disjoint_left.1 (H.circle_spec.2.2.2 fun e => hii (congrArg _ e)) h h'
  · exact disjoint_left.1 ((H.arc_spec.1 i').2.2.2 i) h' h
  · exact disjoint_left.1 ((H.arc_spec.1 i).2.2.2 i') h h'
  · exact hne ((H.arc_spec.2 i i' fun e => hii (congrArg _ e)).le ⟨h, h'⟩)

/-- Near a point of a lower curve other than the puncture, the lower set is that curve. -/
theorem eventually_mem_range_alphaCurve {p : H.Surface} (hne : p ≠ H.puncture)
    {i : Fin H.alphaCount ⊕ Fin (2 * k)} (h : p ∈ range (alphaCurve H i)) :
    ∀ᶠ x in 𝓝 p, x ∈ H.alphaSet → x ∈ range (alphaCurve H i) := by
  have hclosed : IsClosed ({H.puncture} ∪ ⋃ i' ∈ ({i}ᶜ : Set _), range (alphaCurve H i')) :=
    isClosed_singleton.union ((Set.toFinite _).isClosed_biUnion fun i' _ =>
      (isCompact_range (alphaCurve_spec H i').1.continuous).isClosed)
  have hp : p ∉ {H.puncture} ∪ ⋃ i' ∈ ({i}ᶜ : Set _), range (alphaCurve H i') := by
    rintro (rfl | h')
    · exact hne rfl
    · obtain ⟨i', hi', hp⟩ := mem_iUnion₂.1 h'
      exact hi' (eq_of_mem_range_alphaCurve H hne hp h)
  filter_upwards [hclosed.isOpen_compl.mem_nhds hp] with x hx hxA
  obtain ⟨i', s, rfl⟩ := exists_alphaCurve H hxA fun e => hx (Or.inl e)
  by_contra hxi
  exact hx (Or.inr (mem_iUnion₂.2 ⟨i', fun e => hxi (e ▸ ⟨s, rfl⟩), s, rfl⟩))

/-- Near a point of a β-circle the upper set is that circle. -/
theorem eventually_mem_range_beta {p : H.Surface} {j : Fin H.genus}
    (h : p ∈ range (H.beta j)) : ∀ᶠ x in 𝓝 p, x ∈ H.betaSet → x ∈ range (H.beta j) := by
  have hclosed : IsClosed (⋃ j' ∈ ({j}ᶜ : Set _), range (H.beta j')) :=
    (Set.toFinite _).isClosed_biUnion fun j' _ =>
      (isCompact_range (H.circle_spec.1 j').1.isEmbedding.continuous).isClosed
  have hp : p ∉ ⋃ j' ∈ ({j}ᶜ : Set _), range (H.beta j') := fun h' => by
    obtain ⟨j', hj', hp⟩ := mem_iUnion₂.1 h'
    exact disjoint_left.1 (H.circle_spec.2.2.1 hj') hp h
  filter_upwards [hclosed.isOpen_compl.mem_nhds hp] with x hx hxB
  obtain ⟨j', hxj⟩ := mem_iUnion.1 hxB
  by_contra hxi
  exact hx (mem_iUnion₂.2 ⟨j', fun e => hxi (e ▸ hxj), hxj⟩)

/-- The lower set is closed. -/
theorem isClosed_alphaSet : IsClosed H.alphaSet :=
  (isClosed_singleton.union (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (alphaCurve_spec H (.inl i)).1.continuous).isClosed)).union
    (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (alphaCurve_spec H (.inr i)).1.continuous).isClosed)

/-- The upper set is closed. -/
theorem isClosed_betaSet : IsClosed H.betaSet :=
  isClosed_iUnion_of_finite fun j =>
    (isCompact_range (H.circle_spec.1 j).1.isEmbedding.continuous).isClosed

/-- Away from the puncture the complement of the curves is locally covered by finitely many
preconnected sets off the curves, in any given neighbourhood. -/
theorem exists_cover_of_ne {p : H.Surface} (hne : p ≠ H.puncture) {W : Set H.Surface}
    (hW : W ∈ 𝓝 p) :
    ∃ U ∈ 𝓝 p, ∃ P : Set (Set H.Surface), P.Finite ∧
      (∀ s ∈ P, IsPreconnected s ∧ s ⊆ W \ (H.alphaSet ∪ H.betaSet)) ∧
      U \ (H.alphaSet ∪ H.betaSet) ⊆ ⋃₀ P := by
  suffices ∃ U ∈ 𝓝 p, ∃ P : Bool × Bool → Set H.Surface,
      (∀ σ, IsPreconnected (P σ) ∧ P σ ⊆ (H.alphaSet ∪ H.betaSet ∪ Wᶜ)ᶜ) ∧
        U \ (H.alphaSet ∪ H.betaSet ∪ Wᶜ) ⊆ ⋃ σ, P σ by
    obtain ⟨U, hU, P, hP, hcov⟩ := this
    exact ⟨U ∩ W, inter_mem hU hW, range P, finite_range P,
      forall_mem_range.2 fun σ => ⟨(hP σ).1,
        fun x hx => ⟨not_not.1 fun h => (hP σ).2 hx (.inr h), fun h => (hP σ).2 hx (.inl h)⟩⟩,
      fun x hx => by simpa using hcov ⟨hx.1.1, fun h => h.elim hx.2 fun h' => h' hx.1.2⟩⟩
  set z := chartAt ℂ p p with hz
  have hline : ∀ v : ℂ, ContDiffAt ℝ 1 (fun s : ℝ => z + s • v) 0 ∧
      HasDerivAt (fun s : ℝ => z + s • v) v 0 ∧ z + (0 : ℝ) • v = chartAt ℂ p p := fun v =>
    ⟨by fun_prop, by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z,
      by simp [hz]⟩
  have hI : ∀ v : ℂ, v ≠ 0 → (conj v * (Complex.I * v)).im ≠ 0 ∧
      (conj (Complex.I * v) * v).im ≠ 0 := fun v hv => by
    have h : conj v * (Complex.I * v) = Complex.I * (Complex.normSq v : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self]; ring
    have h' : conj (Complex.I * v) * v = -(Complex.I * (Complex.normSq v : ℂ)) := by
      rw [Complex.normSq_eq_conj_mul_self, map_mul, Complex.conj_I]; ring
    rw [h, h', Complex.neg_im, Complex.I_mul_im, Complex.ofReal_re, neg_ne_zero]
    exact ⟨Complex.normSq_eq_zero.not.2 hv, Complex.normSq_eq_zero.not.2 hv⟩
  by_cases hpA : p ∈ H.alphaSet
  · obtain ⟨i, s, rfl⟩ := exists_alphaCurve H hpA hne
    obtain ⟨hemb, hsm⟩ := alphaCurve_spec H i
    obtain ⟨F, hF, hFv, hF0, hFC⟩ := exists_arc hemb (hsm s hne).1
    have hA := eventually_mem_range_alphaCurve H hne (mem_range_self s)
    by_cases hpB : alphaCurve H i s ∈ H.betaSet
    · obtain ⟨j, t, hjt⟩ := mem_iUnion.1 hpB
      obtain ⟨G, hG, hGw, hG0, hGC⟩ :=
        exists_arc (H.circle_spec.1 j).1.isEmbedding ((H.circle_spec.1 j).1.contMDiff t)
      have hB := eventually_mem_range_beta H (p := H.beta j t) (j := j) (mem_range_self t)
      rw [hjt] at hG0 hGC hB
      refine FloerAnalysis.Diag.exists_preconnected_cover_compl hF hG hFv hGw hF0 hG0 ?_
        fun r hr => ?_
      · rcases i with i | i
        exacts [H.transverse.1 i j s t hjt.symm, H.transverse.2 i j s t hjt.symm]
      · filter_upwards [hFC r hr, hGC r hr, hA, hB, hW] with x hxa hxb hxA hxB hxW hx
        exact (hx.resolve_right (not_not.2 hxW)).imp (fun h => hxa (hxA h)) fun h => hxb (hxB h)
    · obtain ⟨hG, hGw, hG0⟩ := hline (Complex.I * velocity (alphaCurve H i) s)
      refine FloerAnalysis.Diag.exists_preconnected_cover_compl hF hG hFv hGw hF0 hG0
        (hI _ (hsm s hne).2).1 fun r hr => ?_
      filter_upwards [hFC r hr, hA, (isClosed_betaSet H).isOpen_compl.mem_nhds hpB, hW]
        with x hxa hxA hxB hxW hx
      exact Or.inl (hxa (hxA ((hx.resolve_right (not_not.2 hxW)).resolve_right hxB)))
  · by_cases hpB : p ∈ H.betaSet
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hpB
      obtain ⟨G, hG, hGw, hG0, hGC⟩ :=
        exists_arc (H.circle_spec.1 j).1.isEmbedding ((H.circle_spec.1 j).1.contMDiff t)
      have hB := eventually_mem_range_beta H (p := H.beta j t) (j := j) (mem_range_self t)
      obtain ⟨hF, hFv, hF0⟩ := hline (Complex.I * velocity (H.beta j) t)
      refine FloerAnalysis.Diag.exists_preconnected_cover_compl hF hG hFv hGw hF0 hG0
        (hI _ (velocity_ne_zero (H.circle_spec.1 j).1 t)).2 fun r hr => ?_
      filter_upwards [hGC r hr, hB, (isClosed_alphaSet H).isOpen_compl.mem_nhds hpA, hW]
        with x hxb hxB hxA hxW hx
      exact Or.inr (hxb (hxB ((hx.resolve_right (not_not.2 hxW)).resolve_left hxA)))
    · obtain ⟨hF, hFv, hF0⟩ := hline 1
      obtain ⟨hG, hGw, hG0⟩ := hline Complex.I
      refine FloerAnalysis.Diag.exists_preconnected_cover_compl hF hG hFv hGw hF0 hG0 (by simp)
        fun r hr => ?_
      filter_upwards [(isClosed_alphaSet H).isOpen_compl.mem_nhds hpA,
        (isClosed_betaSet H).isOpen_compl.mem_nhds hpB, hW] with x hxa hxb hxW hx
      exact absurd hx (not_or.2 ⟨not_or.2 ⟨hxa, hxb⟩, not_not.2 hxW⟩)

/-- The chart at the puncture meets the curves only in the rays. -/
theorem symm_mem_curves_iff {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    H.endChart.symm z ∈ H.alphaSet ∪ H.betaSet ↔
      ∃ q, z = (‖z‖ : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I) := by
  obtain ⟨hsrc, hctr, htgt, -, -⟩ := H.endChart_spec
  have hzs : H.endChart.symm z ∈ H.endChart.source := H.endChart.map_target (htgt ▸ hz)
  have hne : H.endChart.symm z ≠ H.puncture := fun e => hz0 (by
    have hzt : z ∈ H.endChart.target := htgt ▸ hz
    rw [← H.endChart.right_inv hzt, e, hctr])
  constructor
  · rintro (((h | h) | h) | h)
    · exact absurd h hne
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact absurd hzs (disjoint_left.1 (H.circle_spec.2.1 i).2 hi)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      obtain ⟨q, -, hq⟩ := ((H.arc_rays i z hz).1 hi).resolve_left hz0
      exact ⟨q, hq⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact absurd hzs (disjoint_left.1 (H.circle_spec.1 j).2 hj)
  · rintro ⟨q, hq⟩
    exact Or.inl (Or.inr (mem_iUnion.2 ⟨Z.matching q,
      (H.arc_rays _ z hz).2 (Or.inr ⟨q, rfl, hq⟩)⟩))

/-- The part of the chart at the puncture with its angle in a set. -/
def sector (A : Set ℝ) : Set H.Surface :=
  (fun w : ℝ × ℝ => H.endChart.symm ((w.1 : ℂ) * Complex.exp ((w.2 : ℂ) * Complex.I))) ''
    (Ioo (0 : ℝ) 1 ×ˢ A)

/-- A sector of an interval of angles that holds no end of an arc is preconnected and off the
curves. -/
theorem sector_spec {A : Set ℝ} (hA : IsPreconnected A) (hsub : A ⊆ Icc (-(2 * π)) 0)
    (hoff : ∀ q, H.angle q ∉ A) :
    IsPreconnected (sector H A) ∧ sector H A ⊆ (H.alphaSet ∪ H.betaSet)ᶜ := by
  obtain ⟨-, -, htgt, -, -⟩ := H.endChart_spec
  have hmem : ∀ w ∈ Ioo (0 : ℝ) 1 ×ˢ A,
      (w.1 : ℂ) * Complex.exp ((w.2 : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := fun w hw => by
    simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hw.1.1, hw.1.2]
  refine ⟨(isPreconnected_Ioo.prod hA).image _ (H.endChart.continuousOn_symm.comp
    (by fun_prop) fun w hw => htgt ▸ hmem w hw), ?_⟩
  rintro _ ⟨⟨ρ, θ⟩, hw, rfl⟩
  have hne : (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hw.1.1.ne') (Complex.exp_ne_zero _)
  rw [mem_compl_iff, symm_mem_curves_iff H (hmem _ hw) hne]
  rintro ⟨q, hq⟩
  simp only [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_eq_abs, abs_of_pos hw.1.1] at hq
  have h := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hw.1.1.ne') hq
  have h' : Circle.exp θ = Circle.exp (H.angle q) := Subtype.ext (by simpa using h)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h'
  obtain ⟨ha, hb⟩ := H.angle_spec.2 q
  obtain ⟨hc, hd⟩ := hsub hw.2
  have hπ : 0 < 2 * π := by positivity
  have hm0 : m = 0 := by
    by_contra hm0
    rcases lt_or_gt_of_ne hm0 with hm0 | hm0
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
      nlinarith
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      nlinarith
  exact hoff q (by simpa [hm, hm0] using hw.2)

/-- In the chart at the puncture the complement of the curves is covered by finitely many
sectors. -/
theorem exists_cover_puncture :
    ∃ P : Set (Set H.Surface), P.Finite ∧
      (∀ s ∈ P, IsPreconnected s ∧ s ⊆ H.endChart.source \ (H.alphaSet ∪ H.betaSet)) ∧
      H.endChart.source \ (H.alphaSet ∪ H.betaSet) ⊆ ⋃₀ P := by
  obtain ⟨hsrc, hctr, htgt, -, -⟩ := H.endChart_spec
  set T : Set ℝ := insert (-(2 * π)) (insert 0 (range H.angle)) with hTdef
  have hT : T.Finite := ((finite_range _).insert _).insert _
  set 𝒜 : Set (Set ℝ) := insert {0}
    ((fun ab : ℝ × ℝ => Ioo ab.1 ab.2) '' {ab ∈ T ×ˢ T | ∀ t ∈ T, t ∉ Ioo ab.1 ab.2})
  have hTsub : T ⊆ Icc (-(2 * π)) 0 := by
    have hπ := Real.pi_pos
    rintro t (rfl | rfl | ⟨q, rfl⟩)
    exacts [⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩,
      ⟨(H.angle_spec.2 q).1.le, (H.angle_spec.2 q).2.le⟩]
  have hsub' : ∀ A, sector H A ⊆ H.endChart.source := by
    rintro A _ ⟨w, hw, rfl⟩
    refine H.endChart.map_target (htgt ▸ mem_ball_zero_iff.2 ?_)
    simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos hw.1.1] using hw.1.2
  refine ⟨sector H '' 𝒜,
    ((((hT.prod hT).subset fun ab h => h.1).image _).insert _).image _, ?_, ?_⟩
  · rintro _ ⟨A, (rfl | ⟨ab, ⟨hab, hgap⟩, rfl⟩), rfl⟩
    · obtain ⟨h1, h2⟩ := sector_spec H isPreconnected_singleton
        (singleton_subset_iff.2 (hTsub (Or.inr (Or.inl rfl))))
        fun q h => (H.angle_spec.2 q).2.ne h
      exact ⟨h1, fun x hx => ⟨hsub' _ hx, h2 hx⟩⟩
    · obtain ⟨h1, h2⟩ := sector_spec H isPreconnected_Ioo
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc (hTsub hab.1).1 (hTsub hab.2).2))
        fun q => hgap _ (Or.inr (Or.inr ⟨q, rfl⟩))
      exact ⟨h1, fun x hx => ⟨hsub' _ hx, h2 hx⟩⟩
  rintro x ⟨hxs, hx⟩
  have hzt := H.endChart.map_source hxs
  rw [htgt] at hzt
  have hxz : H.endChart.symm (H.endChart x) = x := H.endChart.left_inv hxs
  set z := H.endChart x
  have hz0 : z ≠ 0 := fun h => hx (Or.inl (Or.inl (Or.inl
    (H.endChart.injOn hxs hsrc (h.trans hctr.symm)))))
  set θ : ℝ := if Complex.arg z ≤ 0 then Complex.arg z else Complex.arg z - 2 * π with hθ
  have hθI : θ ∈ Ioc (-(2 * π)) 0 := by
    have h1 := Complex.neg_pi_lt_arg z
    have h2 := Complex.arg_le_pi z
    have h3 := Real.pi_pos
    rw [hθ]
    split_ifs with h
    · exact ⟨by linarith, h⟩
    · exact ⟨by linarith [not_le.1 h], by linarith⟩
  have hze : z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [hθ]
    split_ifs with h
    · exact (Complex.norm_mul_exp_arg_mul_I z).symm
    · push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one,
        Complex.norm_mul_exp_arg_mul_I]
  have hθA : ∀ q, θ ≠ H.angle q := fun q h => hx (by
    rw [← hxz, symm_mem_curves_iff H hzt hz0]
    exact ⟨q, h ▸ hze⟩)
  have hin : ∀ A : Set ℝ, θ ∈ A → x ∈ sector H A := fun A hA =>
    ⟨(‖z‖, θ), ⟨⟨norm_pos_iff.2 hz0, by simpa using hzt⟩, hA⟩, by
      show H.endChart.symm _ = x
      rw [← hze, hxz]⟩
  rcases hθI.2.lt_or_eq with hθ0 | hθ0
  · obtain ⟨a, ⟨haT, haθ⟩, hamax⟩ := Set.exists_max_image {t ∈ T | t < θ} id
      (hT.subset (sep_subset _ _)) ⟨_, Or.inl rfl, hθI.1⟩
    obtain ⟨b, ⟨hbT, hbθ⟩, hbmin⟩ := Set.exists_min_image {t ∈ T | θ < t} id
      (hT.subset (sep_subset _ _)) ⟨0, Or.inr (Or.inl rfl), hθ0⟩
    refine ⟨sector H (Ioo a b), mem_image_of_mem _ (Or.inr ⟨(a, b), ⟨⟨haT, hbT⟩, ?_⟩, rfl⟩),
      hin _ ⟨haθ, hbθ⟩⟩
    rintro t htT ⟨hat, htb⟩
    rcases lt_trichotomy t θ with ht | ht | ht
    · exact (hamax t ⟨htT, ht⟩).not_gt hat
    · rcases htT with h | h | ⟨q, h⟩
      · exact hθI.1.ne' (ht.symm.trans h)
      · exact hθ0.ne (ht.symm.trans h)
      · exact hθA q (ht.symm.trans h.symm)
    · exact (hbmin t ⟨htT, ht⟩).not_gt htb
  · exact ⟨sector H {0}, mem_image_of_mem _ (mem_insert _ _), hin _ hθ0⟩

/-- Near every point the complement of the curves is covered by finitely many preconnected sets
off the curves, in any given neighbourhood. -/
theorem exists_cover (p : H.Surface) {W : Set H.Surface} (hW : W ∈ 𝓝 p) :
    ∃ U ∈ 𝓝 p, ∃ P : Set (Set H.Surface), P.Finite ∧
      (∀ s ∈ P, IsPreconnected s ∧ s ⊆ W \ (H.alphaSet ∪ H.betaSet)) ∧
      U \ (H.alphaSet ∪ H.betaSet) ⊆ ⋃₀ P := by
  by_cases hp : p = H.puncture
  swap
  · exact exists_cover_of_ne H hp hW
  subst hp
  -- shrink the sectors towards the puncture along the rays
  obtain ⟨hsrc, hctr, htgt, -, -⟩ := H.endChart_spec
  set e := H.endChart
  have hW' : e.symm ⁻¹' W ∈ 𝓝 (0 : ℂ) := by
    have h := e.continuousAt_symm (x := 0) (by simp [htgt])
    refine h.preimage_mem_nhds ?_
    rwa [← hctr, e.left_inv hsrc]
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 hW'
  set ρ := min r 1
  have hρ : 0 < ρ := lt_min hr one_pos
  set σ : H.Surface → H.Surface := fun x => e.symm ((ρ : ℂ) * e x)
  have hball : ∀ x ∈ e.source, (ρ : ℂ) * e x ∈ Metric.ball (0 : ℂ) ρ := fun x hx => by
    have hx' := e.map_source hx
    rw [htgt, mem_ball_zero_iff] at hx'
    simpa [abs_of_pos hρ] using mul_lt_of_lt_one_right hρ hx'
  have htarget : ∀ x ∈ e.source, (ρ : ℂ) * e x ∈ e.target := fun x hx =>
    htgt ▸ Metric.ball_subset_ball (min_le_right _ _) (hball x hx)
  obtain ⟨P, hPfin, hP, hcov⟩ := exists_cover_puncture H
  have hoff : ∀ x ∈ e.source, σ x ∈ H.alphaSet ∪ H.betaSet ↔ x ∈ H.alphaSet ∪ H.betaSet := by
    intro x hx
    by_cases hx0 : e x = 0
    · have hσx : σ x = x := by
        simp only [σ]
        rw [hx0, mul_zero, ← hx0, e.left_inv hx]
      rw [hσx]
    · have hxt : e x ∈ Metric.ball (0 : ℂ) 1 := htgt ▸ e.map_source hx
      have h1 := symm_mem_curves_iff H hxt hx0
      rw [e.left_inv hx] at h1
      rw [h1, symm_mem_curves_iff H (htgt ▸ htarget x hx)
        (mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') hx0)]
      refine exists_congr fun q => ?_
      simp [abs_of_pos hρ, mul_assoc, hρ.ne']
  refine ⟨e.source ∩ e ⁻¹' Metric.ball 0 ρ, inter_mem (e.open_source.mem_nhds hsrc)
      ((e.continuousAt hsrc).preimage_mem_nhds (by rw [hctr]; exact Metric.ball_mem_nhds 0 hρ)),
    (fun s => σ '' s) '' P, hPfin.image _, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨(hP s hs).1.image _ ((e.continuousOn_symm.comp (continuousOn_const.mul e.continuousOn)
      htarget).mono fun x hx => ((hP s hs).2 hx).1), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hxs, hxc⟩ := (hP s hs).2 hx
    exact ⟨hrW (Metric.ball_subset_ball (min_le_left _ _) (hball x hxs)),
      fun h => hxc ((hoff x hxs).1 h)⟩
  · rintro x ⟨⟨hxs, hxb⟩, hxc⟩
    have hyt : (ρ : ℂ)⁻¹ * e x ∈ e.target := by
      rw [mem_preimage, mem_ball_zero_iff] at hxb
      rw [htgt, mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hρ.le, inv_mul_lt_one₀ hρ]
      exact hxb
    have hys := e.map_target hyt
    have hσ : σ (e.symm ((ρ : ℂ)⁻¹ * e x)) = x := by
      simp only [σ, e.right_inv hyt]
      rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hρ.ne'), e.left_inv hxs]
    obtain ⟨s, hs, hys'⟩ := hcov ⟨hys, fun h => hxc (hσ ▸ (hoff _ hys).2 h)⟩
    exact ⟨_, mem_image_of_mem _ hs, _, hys', hσ⟩

/-- Finitely many points off the curves meet every region of a bordered diagram. -/
theorem exists_finite_meetsEveryRegion :
    ∃ B : Set H.Surface, B.Finite ∧ Disjoint B (H.alphaSet ∪ H.betaSet) ∧
      ∀ x ∉ H.alphaSet ∪ H.betaSet,
        ∃ z ∈ B, z ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x := by
  classical
  have hloc : ∀ p : H.Surface, ∃ U ∈ 𝓝 p, ∃ P : Set (Set H.Surface), P.Finite ∧
      (∀ s ∈ P, IsPreconnected s ∧ s ⊆ univ \ (H.alphaSet ∪ H.betaSet)) ∧
      U \ (H.alphaSet ∪ H.betaSet) ⊆ ⋃₀ P := fun p => exists_cover H p univ_mem
  choose U hU P hPfin hP hcov using hloc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover U fun p _ => hU p
  have hfin : (⋃ p ∈ t, P p).Finite := t.finite_toSet.biUnion fun p _ => hPfin p
  refine ⟨(fun s : Set H.Surface => if h : s.Nonempty then h.some else H.puncture) ''
      {s ∈ ⋃ p ∈ t, P p | s.Nonempty}, (hfin.subset (sep_subset _ _)).image _, ?_, fun x hx => ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨s, ⟨hs, hne⟩, rfl⟩
    obtain ⟨p, -, hsp⟩ := mem_iUnion₂.1 hs
    exact ((hP p s hsp).2 (by simp [hne, hne.some_mem])).2
  · obtain ⟨p, hp, hxU⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    obtain ⟨s, hs, hxs⟩ := hcov p ⟨hxU, hx⟩
    exact ⟨_, mem_image_of_mem _ ⟨mem_iUnion₂.2 ⟨p, hp, hs⟩, x, hxs⟩, by
      have hne : s.Nonempty := ⟨x, hxs⟩
      rw [dif_pos hne]
      exact (hP p s hs).1.subset_connectedComponentIn hxs (fun y hy => ((hP p s hs).2 hy).2)
        (Set.Nonempty.some_mem _)⟩

/-- The direction of the basepoint lies in the chart at the puncture, off the lower set. -/
theorem baseRay_subset : H.baseRay ⊆ H.endChart.source \ H.alphaSet := by
  rintro _ ⟨r, hr, rfl⟩
  have hrb : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp [abs_of_pos hr.1, hr.2]
  refine ⟨H.endChart.map_target (H.endChart_spec.2.2.1 ▸ hrb), fun h => ?_⟩
  have hoff := (sector_spec H isPreconnected_singleton
    (singleton_subset_iff.2 ⟨by linarith [Real.pi_pos], le_rfl⟩)
    fun q h => (H.angle_spec.2 q).2.ne h).2
  exact hoff ⟨(r, 0), ⟨hr, rfl⟩, by simp⟩ (Or.inl h)

/-- **Finiteness.**  Let the periodic domains that vanish on a set containing the direction of the
basepoint and are non-negative vanish.  Then a set of non-negative domains that agree on the set
and differ by periodic domains is finite up to the values on the curves: finitely many of its
members agree with all of them off the curves. -/
theorem finite_nonneg_domains_of {O : Set H.Surface} (hO : H.baseRay ⊆ O)
    (hadm : ∀ n, H.IsPeriodicDomain n → (∀ y ∈ O, n y = 0) →
      (∀ y ∉ H.alphaSet ∪ H.betaSet, 0 ≤ n y) → ∀ y ∉ H.alphaSet ∪ H.betaSet, n y = 0)
    {𝒟 : Set (H.Surface → ℤ)}
    (hpos : ∀ n ∈ 𝒟, ∀ y ∉ H.alphaSet ∪ H.betaSet, 0 ≤ n y)
    (hend : ∀ n ∈ 𝒟, ∀ n' ∈ 𝒟, ∀ y ∈ O, n' y = n y)
    (hdiff : ∀ n ∈ 𝒟, ∀ n' ∈ 𝒟, H.IsPeriodicDomain (n' - n)) :
    ∃ s ⊆ 𝒟, s.Finite ∧ ∀ n ∈ 𝒟, ∃ n' ∈ s, EqOn n n' (H.alphaSet ∪ H.betaSet)ᶜ := by
  obtain ⟨B, hBfin, hBoff, hB⟩ := exists_finite_meetsEveryRegion H
  have : Finite B := hBfin.to_subtype
  have hconst : ∀ n : H.Surface → ℤ, H.IsPeriodicDomain n →
      ∀ y ∉ H.alphaSet ∪ H.betaSet, ∀ z ∈ B,
        z ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y → n z = n y := fun n hn y hy z _ hz =>
    hn.1 y ⟨mem_univ _, hy⟩ z (by rwa [← compl_eq_univ_sdiff])
  let res : (H.Surface → ℤ) →+ (B → ℤ) :=
    AddMonoidHom.mk' (fun f z => f z) fun _ _ => rfl
  set Q : AddSubgroup (H.Surface → ℤ) :=
    FloerAnalysis.periodicDomains univ H.alphaSet H.betaSet O
  have hQ : ∀ D ∈ Q.map res, 0 ≤ D → D = 0 := by
    rintro _ ⟨f, hf, rfl⟩ h0
    have hf' := FloerAnalysis.mem_periodicDomains.1 hf
    have hper : H.IsPeriodicDomain f :=
      ⟨hf'.1, fun y hy => hf'.2.1 y (hO hy), hf'.2.2⟩
    have hz := hadm f hper hf'.2.1 fun y hy => by
      obtain ⟨z, hzB, hz⟩ := hB y hy
      exact hconst f hper y hy z hzB hz ▸ h0 ⟨z, hzB⟩
    funext z
    exact hz z.1 fun h => disjoint_left.1 hBoff z.2 h
  have hfin : (res '' 𝒟).Finite := by
    refine FloerAnalysis.finite_of_sub_mem_of_bounded_below hQ 0 ?_ ?_
    · rintro _ ⟨n, hn, rfl⟩ z
      exact hpos n hn z.1 fun h => disjoint_left.1 hBoff z.2 h
    · rintro _ ⟨n, hn, rfl⟩ _ ⟨n', hn', rfl⟩
      refine ⟨n' - n, FloerAnalysis.mem_periodicDomains.2
        ⟨(hdiff n hn n' hn').1, fun y hy => ?_, (hdiff n hn n' hn').2.2⟩, map_sub res _ _⟩
      rw [Pi.sub_apply, hend n hn n' hn' y hy, sub_self]
  choose! g hg hgeq using fun D (hD : D ∈ res '' 𝒟) => hD
  refine ⟨g '' (res '' 𝒟), ?_, hfin.image g, fun n hn => ⟨_, mem_image_of_mem g
    (mem_image_of_mem res hn), fun y hy => ?_⟩⟩
  · rintro _ ⟨D, hD, rfl⟩
    exact hg D hD
  obtain ⟨z, hzB, hz⟩ := hB y hy
  have h1 := hconst _ (hdiff n hn _ (hg _ (mem_image_of_mem res hn))) y hy z hzB hz
  have h2 := congrFun (hgeq _ (mem_image_of_mem res hn)) ⟨z, hzB⟩
  change g (res n) z = n z at h2
  simp only [Pi.sub_apply] at h1
  change n y = g (res n) y
  omega

/-- **Finiteness from provincial admissibility.**  In a provincially admissible diagram a set of
non-negative domains that agree near the puncture and differ by periodic domains is finite up to
the values on the curves: finitely many of its members agree with all of them off the curves. -/
theorem finite_nonneg_domains (hadm : H.IsProvinciallyAdmissible) {𝒟 : Set (H.Surface → ℤ)}
    (hpos : ∀ n ∈ 𝒟, ∀ y ∉ H.alphaSet ∪ H.betaSet, 0 ≤ n y)
    (hend : ∀ n ∈ 𝒟, ∀ n' ∈ 𝒟, ∀ y ∈ H.endChart.source \ H.alphaSet, n' y = n y)
    (hdiff : ∀ n ∈ 𝒟, ∀ n' ∈ 𝒟, H.IsPeriodicDomain (n' - n)) :
    ∃ s ⊆ 𝒟, s.Finite ∧ ∀ n ∈ 𝒟, ∃ n' ∈ s, EqOn n n' (H.alphaSet ∪ H.betaSet)ᶜ :=
  finite_nonneg_domains_of H (baseRay_subset H) hadm hpos hend hdiff

/-- **Finiteness from admissibility.**  In an admissible diagram a set of non-negative domains that
differ by periodic domains is finite up to the values on the curves. -/
theorem finite_nonneg_domains_of_isAdmissible (hadm : H.IsAdmissible) {𝒟 : Set (H.Surface → ℤ)}
    (hpos : ∀ n ∈ 𝒟, ∀ y ∉ H.alphaSet ∪ H.betaSet, 0 ≤ n y)
    (hdiff : ∀ n ∈ 𝒟, ∀ n' ∈ 𝒟, H.IsPeriodicDomain (n' - n)) :
    ∃ s ⊆ 𝒟, s.Finite ∧ ∀ n ∈ 𝒟, ∃ n' ∈ s, EqOn n n' (H.alphaSet ∪ H.betaSet)ᶜ :=
  finite_nonneg_domains_of H Subset.rfl (fun n hn _ => hadm n hn) hpos
    (fun n hn n' hn' y hy => sub_eq_zero.1 ((hdiff n hn n' hn').2.1 y hy)) hdiff

end BorderedFloer.DomainFiniteness
