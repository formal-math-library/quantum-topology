/-
The data of a slide from the sides of a band and the tube beyond it.
-/
import Canon.Bridge.Proofs.Kirby.FramingOnArc
import Canon.Bridge.Proofs.Kirby.SlideRadial

/-!
# Slide data at a band that misses a tube

Two loops at the sides of a band, the second one the parallel of a tube that the band misses, get
framings that are vertical along the sides and an annulus below the second one that misses the
band: the data of a slide.  The core of the tube moves to the far edge of the annulus away from
both loops, their sum by caps and the spectators.

## Main results

* `Kirby.BandSides.exists_slideData`
-/

noncomputable section

open Set Filter Function Canon Canon.Skein.Slide Real
open scoped Topology ContDiff

namespace Kirby

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An embedded loop in another parameter is an embedded loop. -/
theorem IsEmbeddedLoop.reparam {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsEmbeddedLoop γ)
    (g : CircleReparam) : IsEmbeddedLoop fun t => γ (g.toFun t) where
  smooth := h.smooth.comp g.smooth
  periodic := periodic_comp_circleReparam h.periodic _
  deriv_ne_zero t := by
    rw [show deriv (fun t => γ (g.toFun t)) t = deriv g.toFun t • deriv γ (g.toFun t) from
      ((h.smooth.differentiable (by simp) _).hasDerivAt.scomp t
        (g.differentiable t).hasDerivAt).deriv]
    exact smul_ne_zero (g.deriv_pos t).ne' (h.deriv_ne_zero _)
  eq_imp s t e := by
    obtain ⟨k, hk⟩ := h.eq_imp _ _ e
    exact ⟨k, g.strictMono.injective (by rw [g.map_add_int, hk])⟩

/-- The range of an embedded loop is closed. -/
theorem IsEmbeddedLoop.isClosed_range {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsEmbeddedLoop γ) :
    IsClosed (range γ) :=
  (h.periodic.compact_of_continuous one_ne_zero h.smooth.continuous).isClosed

/-- **An embedded annulus along a framing.** Short pushes against a framing of an embedded loop
have velocities independent of it and no points in common. -/
theorem IsEmbeddedLoop.eventually_annulus {β v : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hβ : IsEmbeddedLoop β) (hv : IsFraming β v) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ),
      (∀ s ∈ Icc 0 w, ∀ t, LinearIndependent ℝ ![deriv (fun u => β u - s • v u) t, v t]) ∧
      ∀ s ∈ Icc 0 w, ∀ r ∈ Icc 0 w, ∀ t u,
        β t - s • v t = β u - r • v u → s = r ∧ ∃ k : ℤ, u = t + k := by
  let F : SpatialFramedLink := ⟨hβ.toLink, fun _ => v, fun _ => hv⟩
  let j : Fin F.numComponents := (0 : Fin 1)
  have hpush : ∀ s, F.pushOff j (-s) = fun u => β u - s • v u := fun s => funext fun u => by
    show β u + (-s) • v u = β u - s • v u
    rw [neg_smul, sub_eq_add_neg]
  obtain ⟨e₁, he₁, h₁⟩ :=
    Metric.eventually_nhds_iff.1 (F.eventually_linearIndependent_pushOff j)
  obtain ⟨e₂, he₂, h₂⟩ := Metric.eventually_nhds_iff.1 (F.eventually_pushOff_injective j)
  filter_upwards [Ioo_mem_nhdsGT (lt_min he₁ he₂)] with w hw
  have small : ∀ s ∈ Icc 0 w, |s| < min e₁ e₂ := fun s hs => by
    rw [abs_of_nonneg hs.1]
    exact hs.2.trans_lt hw.2
  refine ⟨fun s hs t => ?_, fun s hs r hr t u e => ?_⟩
  · have := h₁ (y := -s) (by simpa using (small s hs).trans_le (min_le_left _ _)) t
    rwa [hpush] at this
  · have hsmall : dist ((-s, -r) : ℝ × ℝ) 0 < e₂ := by
      rw [dist_zero_right, Prod.norm_def, norm_neg, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_lt ((small s hs).trans_le (min_le_right _ _))
        ((small r hr).trans_le (min_le_right _ _))
    obtain ⟨h, k, hk⟩ := h₂ hsmall t u (by simpa only [hpush] using e)
    exact ⟨neg_injective h, k, hk⟩

/-- **The slide data and the motion of the core.** -/
theorem BandSides.exists_slideData {γ β C : ℝ → E3} {b : ℝ × ℝ → E3} {S S₀ : Set E3}
    (B : BandSides γ β C b S) (hB : BandCurves γ β C b) {P : ℝ × ℂ → E3} (hP : IsSmoothTubeMap P)
    (hβ : ∀ t, P (t, 1) = β t)
    (htorus : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ∀ t, ∀ z ∈ Metric.ball (0 : ℂ) 1, P (t, z) ≠ b p)
    (hγP : ∀ s t, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, γ s ≠ P (t, z))
    (hS₀ : IsClosed S₀) (hS₀S : S₀ ⊆ S) (hγS : ∀ s, γ s ∉ S₀)
    (hPS : ∀ t, ∀ z ∈ Metric.closedBall (0 : ℂ) 1, P (t, z) ∉ S₀)
    (z : ℤ) :
    ∃ (D : SlideData S₀) (H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)),
      D.φ = B.ψ ∧ D.a = (fun t => γ (B.ga.toFun t)) ∧ D.b = (fun t => β (B.gb.toFun t)) ∧
      HasPushOffLinking D.a D.va z ∧
      ContDiff ℝ ∞ (uncurry H) ∧ (∀ u, IsEmbeddedLoop (H u)) ∧
      (∀ t, H 0 t = P (B.gb.toFun t, 0)) ∧
      (∀ t, H 1 t = D.b t - D.width • D.vb t) ∧
      (∀ u t, H u t ∉ S₀) ∧ (∀ u t s, H u t ≠ γ s) ∧ (∀ u t s, H u t ≠ β s) ∧
      ∀ u t s, H u t ≠ D.sumCurve bandCap bandCap s := by
  have hδ := B.δ_le
  have hδ0 := B.δ_pos
  set a : ℝ → E3 := fun t => γ (B.ga.toFun t)
  have ha : IsEmbeddedLoop a := hB.left.reparam _
  set Q : ℝ × ℂ → E3 := fun p => P (B.gb.toFun p.1, p.2)
  have hQ : IsSmoothTubeMap Q := hP.reparam _
  have hQ1 : ∀ t, Q (t, 1) = β (B.gb.toFun t) := fun t => hβ _
  -- the framing of the first loop
  have hlin : ContDiff ℝ ∞ fun t : ℝ => (!₂[-1, 16 * t - 2, 0] : E3) :=
    contDiff_euclidean.2 fun k => by
      fin_cases k
      exacts [contDiff_const, (contDiff_const.mul contDiff_id).sub contDiff_const, contDiff_const]
  obtain ⟨va, hva, hvaI, hhom⟩ := exists_framing_eqOn ha.smooth ha.periodic ha.deriv_ne_zero
    ha.eq_imp ((contDiff_chartVertical B.chart.smooth).comp hlin) (lo := 0) (hi := 1 / 4)
    (by norm_num) (z := z) fun t ht =>
      (LinearIndependent.pair_iff' (ha.deriv_ne_zero t)).2 fun r e => by
      have hd : HasDerivAt (fun t : ℝ => (!₂[-1, 16 * t - 2, 0] : E3))
          ((16 : ℝ) • EuclideanSpace.single 1 1) t := by
        have e : (fun t : ℝ => (!₂[-1, 16 * t - 2, 0] : E3)) = fun t : ℝ =>
            (!₂[-1, -2, 0] : E3) + t • ((16 : ℝ) • EuclideanSpace.single 1 1) := funext fun s => by
          ext k
          fin_cases k <;> simp
          ring
        rw [e]
        simpa using ((hasDerivAt_id t).smul_const
          ((16 : ℝ) • (EuclideanSpace.single 1 1 : E3))).const_add (!₂[-1, -2, 0] : E3)
      have hda : deriv a t = fderiv ℝ B.ψ !₂[-1, 16 * t - 2, 0]
          ((16 : ℝ) • EuclideanSpace.single 1 1) := by
        refine ((B.chart.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd
          |>.congr_of_eventuallyEq ?_).deriv
        filter_upwards [Ioo_mem_nhds (show -B.δ < t by linarith [ht.1])
          (show t < 1 / 4 + B.δ by linarith [ht.2])] with s hs
        exact B.side_a s (Ioo_subset_Icc_self hs)
      simp only [comp_apply, chartVertical, hda, ← map_smul] at e
      simpa using congrArg (fun v : E3 => v 2) (B.chart.deriv_injective _ e)
  -- the pushes of the second loop
  have hmiss : ∀ q ∈ innerSquare, ∀ s, ∀ z : ℂ, ‖z‖ < 1 → Q (s, z) ≠ B.ψ q :=
    fun q hq s z hz => by
      obtain ⟨p, hp, e⟩ := B.square_mem (q 0) (q 1) hq.1 hq.2.1
      rw [show (!₂[q 0, q 1, 0] : E3) = q by ext k; fin_cases k <;> simp [hq.2.2]] at e
      exact e ▸ htorus p hp _ z (mem_ball_zero_iff.2 hz)
  have hcube : ∀ t, ∀ q ∈ bandCube, B.ψ q = Q (t, 1) →
      ∃ n : ℤ, t + n ∈ Icc (0 : ℝ) (1 / 4) := fun t q hq e => by
    obtain ⟨-, -, n, -, hy⟩ := B.box_b t q (.inl hq) (e.trans (hQ1 t))
    obtain ⟨y0, y1⟩ := abs_le.1 (hq 1)
    exact ⟨n, by linarith, by linarith⟩
  obtain ⟨vb, G, hG, hvb, hG0, hG1, hvbI, havoid⟩ := hQ.exists_bandPush B.chart hδ0 hδ
    (fun t ht => by rw [hQ1, B.side_b t ht]; rfl) hmiss hcube
  -- the width
  have hlow : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, G w u t ∉ S₀ ∪ range γ :=
    hG.eventually_notMem (hS₀.union hB.left.isClosed_range) fun t h => by
      rcases h with h | ⟨s, hs⟩
      · exact hPS _ 1 (by simp) h
      · exact hB.ne s _ (hs.trans (hQ1 t))
  have hgood : ∀ᶠ w in 𝓝[>] (0 : ℝ), (∀ u ∈ Icc (0 : ℝ) 1, ∀ t, G w u t ∉ S₀ ∪ range γ) ∧
      (∀ u ∈ Icc (0 : ℝ) 1,
        IsEmbeddedLoop (G w u) ∧ (w ≠ 0 → ∀ t t', G w u t ≠ Q (t', 1))) ∧
      ∀ t, (∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ innerSquare, B.ψ q ≠ G w u t) ∧
        ∀ q ∈ bandCube, q 2 = 0 → B.ψ q ≠ G w 1 t := by
    filter_upwards [nhdsWithin_le_nhds hlow, nhdsWithin_le_nhds hG.eventually_isEmbeddedLoop,
      havoid] with w h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨ε, hε, hεgood⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hgood
  obtain ⟨w, hann, hw0, hwε, hw1⟩ := ((hG.loop.eventually_annulus hvb).and
    (eventually_mem_nhdsWithin.and
      (((eventually_le_nhds (show (0 : ℝ) < ε from hε)).and
        (eventually_le_nhds one_pos)).filter_mono nhdsWithin_le_nhds))).exists
  replace hw0 : 0 < w := hw0
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hb0 : ∀ t, β (B.gb.toFun t) - (0 : ℝ) • vb t = β (B.gb.toFun t) := fun t => by simp
  have hpt : ∀ s t, β (B.gb.toFun t) - s • vb t = G s 1 t := fun s t => by rw [hG1, hQ1]
  have hβeq : (fun t => Q (t, 1)) = fun t => β (B.gb.toFun t) := funext hQ1
  let D : SlideData S₀ :=
    { φ := B.ψ, a := a, b := fun t => β (B.gb.toFun t), va := va, vb := vb, width := w
      width_pos := hw0
      smooth_chart := B.chart.smooth
      injective_chart := B.chart.injective
      pos_chart := B.pos
      smooth_a := ha.smooth
      smooth_b := hβeq ▸ hG.loop.smooth
      smooth_va := hva.smooth
      smooth_vb := hvb.smooth
      periodic_a := ha.periodic
      periodic_b := hβeq ▸ hG.loop.periodic
      periodic_va := hva.periodic
      periodic_vb := hvb.periodic
      side_a := fun t ht =>
        ⟨B.side_a t ⟨by linarith [ht.1], by linarith [ht.2]⟩, hvaI ht⟩
      side_b := fun t ht =>
        ⟨B.side_b t ⟨by linarith [ht.1], by linarith [ht.2]⟩, hvbI t ht⟩
      cube_a := fun t q hq e => by
        obtain ⟨h0, h2, -⟩ := B.box_a t q (.inl hq) e
        exact ⟨h0, hq 1, h2⟩
      cube_b := fun t q hq e => by
        obtain ⟨h0, h2, -⟩ := B.box_b t q (.inl hq) e
        exact ⟨h0, hq 1, h2⟩
      injective_a := ha.eq_imp
      independent_a := fun t => (LinearIndependent.pair_iff' (ha.deriv_ne_zero t)).2
        fun c h => hva.ne_smul_deriv t c h.symm
      independent_b := fun s hs t => by
        simpa only [hQ1] using hann.1 s hs t
      injective_annulus := fun s hs r hr t u e =>
        hann.2 s hs r hr t u (by simpa only [hQ1] using e)
      annulus_ne_a := fun s hs t u e => by
        rcases hs.1.eq_or_lt with rfl | hs0
        · exact hB.ne (B.ga.toFun u) _ (((hb0 t).symm.trans e).symm)
        · exact (hεgood ⟨hs0, hs.2.trans hwε⟩).1 1 hone t
            (.inr ⟨_, (((hpt s t).symm.trans e).symm)⟩)
      annulus_ne_band := fun s hs t q hq h2 e =>
        ((hεgood ⟨hs.1, hs.2.trans hwε⟩).2.2 t).2 q hq h2 (e.trans (hpt s t))
      isClosed_spectators := hS₀
      spectators_a := fun t => hγS _
      spectators_annulus := fun s hs t h => by
        rcases hs.1.eq_or_lt with rfl | hs0
        · exact hPS (B.gb.toFun t) 1 (by simp) (by rw [hβ, ← hb0 t]; exact h)
        · exact (hεgood ⟨hs0, hs.2.trans hwε⟩).1 1 hone t (.inl (hpt s t ▸ h))
      spectators_cube := B.cube_spectators.mono_right hS₀S }
  -- the motion of the core
  obtain ⟨g1, g2, g3⟩ := hεgood ⟨hw0, hwε⟩
  set r : ℝ → ℝ := fun u => smoothTransition (2 * u) * (1 - w)
  set l : ℝ → ℝ := fun u => smoothTransition (2 * u - 1)
  set H : ℝ → ℝ → E3 := fun u t => Q (t, ((r u : ℝ) : ℂ)) + (G w (l u) t - G w 0 t)
  have hl : ∀ u, l u ∈ Icc (0 : ℝ) 1 := fun u => ⟨smoothTransition.nonneg _,
    smoothTransition.le_one _⟩
  have hr : ∀ u, r u ∈ Icc (0 : ℝ) (1 - w) := fun u =>
    ⟨mul_nonneg (smoothTransition.nonneg _) (by linarith),
      mul_le_of_le_one_left (by linarith) (smoothTransition.le_one _)⟩
  have hball : ∀ u, ((r u : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := fun u => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr u).1]
    linarith [(hr u).2]
  -- each stage is a smaller parallel or a push
  have hstage : ∀ u, (∀ t, H u t = Q (t, ((r u : ℝ) : ℂ))) ∨ ∀ t, H u t = G w (l u) t := fun u => by
    by_cases h : l u = 0
    · exact .inl fun t => by simp [H, h]
    · refine .inr fun t => ?_
      have h1 : smoothTransition (2 * u) = 1 := smoothTransition.one_of_one_le <| by
        by_contra hh
        exact h (smoothTransition.zero_of_nonpos (by linarith))
      simp only [H, r, h1, one_mul, hG0, add_sub_cancel]
  have hsq : ∀ u t, ∀ q ∈ innerSquare, H u t ≠ B.ψ q := fun u t q hq e => by
    rcases hstage u with h | h <;> rw [h t] at e
    · exact hmiss q hq t _ (mem_ball_zero_iff.1 (hball u)) e
    · exact (g3 t).1 _ (hl u) q hq e.symm
  have hS : ∀ u t, H u t ∉ S₀ ∧ H u t ∉ range γ ∧ ∀ s, H u t ≠ β s := fun u t => by
    rcases hstage u with h | h <;> rw [h t]
    · have hc := Metric.ball_subset_closedBall (hball u)
      refine ⟨hPS _ _ hc, fun ⟨s, hs⟩ => hγP s _ _ hc hs, fun s e => ?_⟩
      have h1 := congrArg Complex.re (hP.eq_imp _ _ (e.trans (hβ s).symm)).1
      simp at h1
      linarith [(hr u).2]
    · refine ⟨fun h => g1 _ (hl u) t (.inl h), fun h => g1 _ (hl u) t (.inr h), fun s e => ?_⟩
      obtain ⟨s', rfl⟩ : ∃ s', B.gb.toFun s' = s := ⟨B.gb.symm.toFun s, B.gb.toFun_symm s⟩
      exact (g2 _ (hl u)).2 hw0.ne' t s' (e.trans (hQ1 s').symm)
  refine ⟨D, H, rfl, rfl, rfl, hhom, ?_, fun u => ?_, fun t => ?_, fun t => ?_,
    fun u t => (hS u t).1, fun u t s e => (hS u t).2.1 ⟨s, e.symm⟩, fun u t => (hS u t).2.2,
    fun u t s e => ?_⟩
  · have hl' : ContDiff ℝ ∞ fun p : ℝ × ℝ => l p.1 :=
      smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
    have hr' : ContDiff ℝ ∞ fun p : ℝ × ℝ => r p.1 :=
      (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)).mul contDiff_const
    exact (hQ.smooth.comp (contDiff_snd.prodMk (Complex.ofRealCLM.contDiff.comp hr'))).add
      ((hG.smooth.comp (contDiff_const.prodMk (hl'.prodMk contDiff_snd))).sub
        (hG.smooth.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd))))
  · rcases hstage u with h | h <;> rw [show H u = _ from funext h]
    · exact hQ.isEmbeddedLoop _
    · exact (g2 _ (hl u)).1
  · simp [H, r, l, Q, smoothTransition.zero_of_nonpos]
  · simp only [H, r, l, show (2 : ℝ) * 1 - 1 = 1 by norm_num, smoothTransition.one,
      smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 * 1 by norm_num), one_mul, hG0, hG1,
      add_sub_cancel, hQ1]
    rfl
  · rcases D.sum_cases isBandCap_bandCap isBandCap_bandCap s with ⟨x, h⟩ | ⟨x, h⟩ | ⟨x, h⟩ |
      ⟨x, h⟩ <;>
      rw [h.apply_eq] at e
    · exact (hS u t).2.1 ⟨_, e.symm⟩
    · obtain ⟨hx, hy, hy', -⟩ := bandCap_bounds h.1
      exact hsq u t _ ⟨hx, abs_le.2 ⟨by linarith, by linarith⟩, bandCap_apply_two x⟩ e
    · exact (hS u t).2.2 _ e
    · obtain ⟨hx, hy, hy', -⟩ := bandCap_bounds h.1
      exact hsq u t _ ⟨by simpa using hx, abs_le.2 ⟨by simp; linarith, by simp; linarith⟩,
        by simp⟩ e

end Kirby
