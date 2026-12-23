/-
Free stabilisations of admissible diagrams are admissible.
-/
import Canon.Lemmas.FloerAnalysis.BP.FreeStabilisation
import Canon.Lemmas.FloerAnalysis.BP.PairPeriodic

/-!
# Admissibility of free stabilisations

A periodic domain of a free stabilisation is, near a common point of the two new circles, a
constant plus multiples of the two open discs which they bound.  Without these multiples it
extends to a periodic domain of the old diagram, which has no negative coefficient if the given
one has none; so it is zero, and then so are the multiples.  No hypothesis is made on the region
in which the disc lies.

## Main results

* `FloerAnalysis.INV.isAdmissible_stabilised`: the free stabilisation of an admissible diagram is
  admissible.
-/

open Set Filter Metric Topology Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.INV

/-- An integer function continuous near a point of a unit circle and off it has one value on each
side near the point. -/
theorem exists_eventually_side {f : ℂ → ℤ} {c z₀ : ℂ} (hz₀ : ‖z₀ - c‖ = 1) {V : Set ℂ}
    (hV : V ∈ 𝓝 z₀) (hf : ContinuousOn f (V \ sphere c 1)) :
    ∃ vo vi, ∀ᶠ z in 𝓝 z₀, (1 < ‖z - c‖ → f z = vo) ∧ (‖z - c‖ < 1 → f z = vi) := by
  set u₀ := z₀ - c with hu₀
  have hne : u₀ ≠ 0 := fun h => by simp [h] at hz₀
  set m : ℝ × ℝ → ℂ := fun s =>
    c + ((1 + s.1 : ℝ) : ℂ) * Complex.exp ((s.2 : ℂ) * Complex.I) * u₀ with hm
  have hmc : Continuous m := by fun_prop
  have hm0 : m 0 = z₀ := by simp [hm, hu₀]
  obtain ⟨δ', hδ', hsub'⟩ := Metric.mem_nhds_iff.1
    (hmc.continuousAt.preimage_mem_nhds (hm0.symm ▸ hV))
  set δ := min δ' 1
  have hδ : 0 < δ := lt_min hδ' one_pos
  have hnorm : ∀ s : ℝ × ℝ, -1 < s.1 → ‖m s - c‖ = 1 + s.1 := fun s hs => by
    simp only [hm, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
      hz₀, mul_one, Real.norm_eq_abs]
    exact abs_of_pos (by linarith)
  have hin : ∀ s ∈ ball (0 : ℝ × ℝ) δ, m s ∈ V ∧ -1 < s.1 := fun s hs => by
    refine ⟨hsub' (ball_subset_ball (min_le_left _ _) hs), ?_⟩
    have h1 := (norm_fst_le s).trans_lt (mem_ball_zero_iff.1 hs)
    rw [Real.norm_eq_abs] at h1
    linarith [(abs_lt.1 h1).1, min_le_right δ' 1]
  have hhalf : ∀ ε : ℝ, |ε| < δ → ((ε, 0) : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) δ := fun ε hε => by
    rw [mem_ball_zero_iff]
    simpa [Prod.norm_def, hδ] using hε
  have key : ∀ H : Set (ℝ × ℝ), Convex ℝ H → (∀ s ∈ H, s.1 ≠ 0) →
      ∀ s ∈ ball (0 : ℝ × ℝ) δ ∩ H, ∀ s' ∈ ball (0 : ℝ × ℝ) δ ∩ H, f (m s) = f (m s') := by
    intro H hH hne s hs s' hs'
    refine eq_of_continuousOn_of_isPreconnected hf
      (((convex_ball _ _).inter hH).isPreconnected.image m hmc.continuousOn) ?_
      (mem_image_of_mem m hs) (mem_image_of_mem m hs')
    rintro _ ⟨t, ⟨ht, htH⟩, rfl⟩
    refine ⟨(hin t ht).1, fun h => hne t htH ?_⟩
    rw [mem_sphere, dist_eq_norm, hnorm t (hin t ht).2] at h
    linarith
  refine ⟨f (m (δ / 2, 0)), f (m (-(δ / 2), 0)), ?_⟩
  set σ : ℂ → ℝ × ℝ := fun z => (‖(z - c) / u₀‖ - 1, Complex.arg ((z - c) / u₀))
  have hσc : ContinuousAt σ z₀ := by
    have hdiv : ContinuousAt (fun z => (z - c) / u₀) z₀ := by fun_prop
    refine ((hdiv.norm).sub continuousAt_const).prodMk ?_
    exact (Complex.continuousAt_arg (by simp [← hu₀, hne])).comp' hdiv
  have hσ0 : σ z₀ = 0 := by simp [σ, ← hu₀, hne]
  filter_upwards [hσc.preimage_mem_nhds
    (show ball (0 : ℝ × ℝ) δ ∈ 𝓝 (σ z₀) by rw [hσ0]; exact ball_mem_nhds _ hδ)] with z hz
  have hmz : m (σ z) = z := by
    simp only [hm, σ, add_sub_cancel, Complex.norm_mul_exp_arg_mul_I]
    rw [div_mul_cancel₀ _ hne]
    ring
  have hnz : (σ z).1 = ‖z - c‖ - 1 := by simp [σ, hz₀]
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · rw [← hmz]
    exact key {s | 0 < s.1} (convex_halfSpace_gt (LinearMap.fst ℝ ℝ ℝ).isLinear 0)
      (fun s hs => ne_of_gt hs) _ ⟨hz, show 0 < (σ z).1 by rw [hnz]; linarith⟩ _
      ⟨hhalf _ (by rw [abs_of_pos (by linarith)]; linarith), show 0 < δ / 2 by linarith⟩
  · rw [← hmz]
    exact key {s | s.1 < 0} (convex_halfSpace_lt (LinearMap.fst ℝ ℝ ℝ).isLinear 0)
      (fun s hs => ne_of_lt hs) _ ⟨hz, show (σ z).1 < 0 by rw [hnz]; linarith⟩ _
      ⟨hhalf _ (by rw [abs_neg, abs_of_pos (by linarith)]; linarith),
        show -(δ / 2) < 0 by linarith⟩

/-- The image of an open round disc of a disc of a surface, as an integer function, is
continuous off the image of its circle. -/
theorem continuousOn_indicator_disc {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] {ψ : ℂ → S} {O : Set ℂ} (hψ : BP.IsDisc ψ O) {c : ℂ}
    (hc : closedBall c 1 ⊆ O) :
    ContinuousOn ((ψ '' ball c 1).indicator (1 : S → ℤ)) (range (BP.discCircle ψ c))ᶜ := by
  have hK : IsClosed (ψ '' closedBall c 1) := ((isCompact_closedBall c 1).image_of_continuousOn
    (hψ.contMDiffOn.continuousOn.mono hc)).isClosed
  have hB : IsOpen (ψ '' ball c 1) :=
    hψ.isOpen_image isOpen_ball (ball_subset_closedBall.trans hc)
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hxK : x ∈ ψ '' closedBall c 1
  · have hxB : x ∈ ψ '' ball c 1 := by
      obtain ⟨z, hz, rfl⟩ := hxK
      rw [← ball_union_sphere] at hz
      rcases hz with hz | hz
      · exact mem_image_of_mem ψ hz
      · exact absurd (BP.range_discCircle ψ c ▸ mem_image_of_mem ψ hz) hx
    refine (continuousAt_const (y := (1 : ℤ))).congr ?_
    filter_upwards [hB.mem_nhds hxB] with y hy
    simp [hy]
  · refine (continuousAt_const (y := (0 : ℤ))).congr ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hxK] with y hy
    exact (indicator_of_notMem (fun h => hy (image_mono ball_subset_closedBall h)) _).symm

/-- **Free stabilisations keep admissibility.** -/
theorem isAdmissible_stabilised {D : PointedDiagram} {Z : Set D.Surface} {p : D.Surface}
    {ψ : ℂ → D.Surface} {O : Set ℂ} (h : BP.IsFreeDisc D Z p ψ O) (hD : D.IsAdmissible) :
    h.stabilised.IsAdmissible := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hψ := h.isDisc
  set P := h.pairData with hP
  set L := circleSet P.addPair.lower with hL
  set U := circleSet P.addPair.upper with hU
  set old := BP.PairData.old (D := D) with hold
  intro φ hφ hpos
  have hball2 : closedBall (0 : ℂ) 2 ⊆ O := h.subset
  have hcl := BP.PairData.isClosed_circleSet P.addPair
  have hsplit : IsSplit L U φ := isSplit_of_isPeriodicDomain hcl.1 hcl.2 (fun x hx => by
    obtain ⟨d, hd, hds, hd0, -, hax⟩ := BP.exists_crossing_chart P.addPair hx univ_mem
    exact ⟨_, CornerChart.isCrossingChart_onUniv hd hds hd0 hax⟩) hφ
  -- a point of the disc of radius two lies on no old circle
  have hoff : ∀ z ∈ closedBall (0 : ℂ) 2, ψ z ∉ old := fun z hz hz' =>
    h.notMem hz (Or.inl (Or.inl hz'))
  have hiff : ∀ c : ℂ, ‖c‖ = 1 / 2 → ∀ z ∈ closedBall (0 : ℂ) 2,
      (ψ z ∈ range (BP.discCircle ψ c) ↔ ‖z - c‖ = 1) ∧
        (ψ z ∈ ψ '' ball c 1 ↔ ‖z - c‖ < 1) := by
    intro c hc z hz
    have hsub := BP.ball_half_subset hc
    refine ⟨⟨fun h' => ?_, fun h' => ?_⟩, ⟨fun h' => ?_, fun h' => ?_⟩⟩
    · rw [BP.range_discCircle] at h'
      obtain ⟨z', hz', he⟩ := h'
      obtain rfl := hψ.injOn (hball2 (hsub.2.1 hz')) (hball2 hz) he
      simpa [dist_eq_norm] using hz'
    · rw [BP.range_discCircle]
      exact mem_image_of_mem ψ (by simpa [dist_eq_norm] using h')
    · obtain ⟨z', hz', he⟩ := h'
      obtain rfl := hψ.injOn (hball2 (hsub.2.2 (ball_subset_closedBall hz'))) (hball2 hz) he
      simpa [dist_eq_norm] using hz'
    · exact mem_image_of_mem ψ (by simpa [dist_eq_norm] using h')
  have hL' : ∀ z ∈ closedBall (0 : ℂ) 2, (ψ z ∈ L ↔ ‖z - -(1 / 2)‖ = 1) := fun z hz => by
    rw [hL, P.circleSet_lower, mem_union, or_iff_left fun h' => hoff z hz (Or.inl h')]
    exact (hiff _ (by simp) z hz).1
  have hU' : ∀ z ∈ closedBall (0 : ℂ) 2, (ψ z ∈ U ↔ ‖z - 1 / 2‖ = 1) := fun z hz => by
    rw [hU, P.circleSet_upper, mem_union, or_iff_left fun h' => hoff z hz (Or.inr h')]
    exact (hiff _ (by simp) z hz).1
  -- the upper common point of the new circles
  set s : ℝ := Real.sqrt 3 / 2 with hs
  have hs2 : s * s = 3 / 4 := by
    rw [hs]
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hspos : 1 / 2 < s := by nlinarith [show 0 ≤ s by positivity]
  have hnorm : ∀ z c : ℂ, ‖z - c‖ ^ 2 = (z.re - c.re) ^ 2 + (z.im - c.im) ^ 2 := fun z c => by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  set z₀ : ℂ := ⟨0, s⟩ with hz₀
  have hz₀n : ∀ c : ℂ, c.im = 0 → |c.re| = 1 / 2 → ‖z₀ - c‖ = 1 := fun c h1 h2 => by
    have h3 : c.re ^ 2 = 1 / 4 := by rw [← sq_abs, h2]; norm_num
    refine (sq_eq_one_iff.1 ?_).resolve_right (by linarith [norm_nonneg (z₀ - c)])
    rw [hnorm, h1]
    simp only [hz₀]
    nlinarith
  have hz₀2 : z₀ ∈ ball (0 : ℂ) 2 := by
    rw [mem_ball_zero_iff]
    refine lt_of_pow_lt_pow_left₀ 2 zero_le_two ?_
    have h' := hnorm z₀ 0
    rw [sub_zero] at h'
    rw [h', show z₀.re = 0 from rfl, show z₀.im = s from rfl, Complex.zero_re, Complex.zero_im]
    nlinarith
  -- near it the domain is a constant plus multiples of the two discs
  obtain ⟨V, hV, he, f, g, hf, hg, hfg⟩ := hsplit (ψ z₀)
  have hcψ : ContinuousOn ψ (closedBall (0 : ℂ) 2) := hψ.contMDiffOn.continuousOn.mono hball2
  have hW : ball (0 : ℂ) 2 ∩ ψ ⁻¹' V ∈ 𝓝 z₀ :=
    inter_mem (isOpen_ball.mem_nhds hz₀2) ((hcψ.continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds hz₀2) ball_subset_closedBall)).preimage_mem_nhds
        (hV.mem_nhds he))
  obtain ⟨fo, fi, hfside⟩ := exists_eventually_side (f := f ∘ ψ) (c := (-(1 / 2) : ℂ))
    (hz₀n _ (by simp) (by norm_num))
    hW (hf.comp (hcψ.mono fun z hz => ball_subset_closedBall hz.1.1) fun z hz => ⟨hz.1.2,
      fun h' => hz.2 (by simpa [dist_eq_norm] using
        (hL' z (ball_subset_closedBall hz.1.1)).1 h')⟩)
  obtain ⟨go, gi, hgside⟩ := exists_eventually_side (f := g ∘ ψ) (c := (1 / 2 : ℂ))
    (hz₀n _ (by simp) (by norm_num))
    hW (hg.comp (hcψ.mono fun z hz => ball_subset_closedBall hz.1.1) fun z hz => ⟨hz.1.2,
      fun h' => hz.2 (by simpa [dist_eq_norm] using
        (hU' z (ball_subset_closedBall hz.1.1)).1 h')⟩)
  set A : Set D.Surface := ψ '' ball (-(1 / 2) : ℂ) 1 with hA
  set B : Set D.Surface := ψ '' ball (1 / 2 : ℂ) 1 with hB
  set g₀ : D.Surface → ℤ :=
    fun x => φ x - ((fi - fo) * A.indicator 1 x + (gi - go) * B.indicator 1 x) with hg₀
  have hnear : ∀ᶠ z in 𝓝 z₀, z ∈ closedBall (0 : ℂ) 2 ∧
      (ψ z ∉ L ∪ U → g₀ (ψ z) = fo + go) := by
    filter_upwards [hfside, hgside, hW] with z hfz hgz hz
    have hz2 := ball_subset_closedBall hz.1
    refine ⟨hz2, fun hzF => ?_⟩
    have hla : ‖z - -(1 / 2)‖ ≠ 1 := fun h' => hzF (Or.inl ((hL' z hz2).2 h'))
    have hub : ‖z - 1 / 2‖ ≠ 1 := fun h' => hzF (Or.inr ((hU' z hz2).2 h'))
    have hmA := (hiff (-(1 / 2)) (by simp) z hz2).2
    have hmB := (hiff (1 / 2) (by simp) z hz2).2
    have hφz : φ (ψ z) = f (ψ z) + g (ψ z) := hfg _ ⟨hz.2, hzF⟩
    simp only [hg₀, hA, hB, hφz]
    rcases hla.lt_or_gt with ha | ha <;> rcases hub.lt_or_gt with hb | hb
    · simp only [indicator_of_mem (hmA.2 ha), indicator_of_mem (hmB.2 hb), Pi.one_apply,
        show f (ψ z) = fi from hfz.2 ha, show g (ψ z) = gi from hgz.2 hb]
      ring
    · simp only [indicator_of_mem (hmA.2 ha), indicator_of_notMem fun h' => hb.asymm (hmB.1 h'),
        Pi.one_apply, show f (ψ z) = fi from hfz.2 ha, show g (ψ z) = go from hgz.1 hb]
      ring
    · simp only [indicator_of_notMem fun h' => ha.asymm (hmA.1 h'), indicator_of_mem (hmB.2 hb),
        Pi.one_apply, show f (ψ z) = fo from hfz.1 ha, show g (ψ z) = gi from hgz.2 hb]
      ring
    · simp only [indicator_of_notMem fun h' => ha.asymm (hmA.1 h'),
        indicator_of_notMem fun h' => hb.asymm (hmB.1 h'), show f (ψ z) = fo from hfz.1 ha,
        show g (ψ z) = go from hgz.1 hb]
      ring
  -- it extends to a periodic domain of the old diagram
  have hdisc : ∀ c : ℂ, ‖c‖ = 1 / 2 →
      ContinuousOn ((ψ '' ball c 1).indicator (1 : D.Surface → ℤ))
        (range (BP.discCircle ψ c))ᶜ :=
    fun c hc => continuousOn_indicator_disc hψ ((BP.ball_half_subset hc).2.2.trans hball2)
  have hg₀split : IsSplit L U g₀ := fun x => by
    obtain ⟨V, hV, hx, f, g, hf, hg, hfg⟩ := hsplit x
    refine ⟨V, hV, hx, fun y => f y - (fi - fo) * A.indicator 1 y,
      fun y => g y - (gi - go) * B.indicator 1 y, hf.sub (continuousOn_const.mul
        ((hdisc _ (by simp)).mono fun y hy h' => hy.2 ?_)), hg.sub (continuousOn_const.mul
        ((hdisc _ (by simp)).mono fun y hy h' => hy.2 ?_)), fun y hy => ?_⟩
    · rw [hL, P.circleSet_lower]; exact Or.inl h'
    · rw [hU, P.circleSet_upper]; exact Or.inl h'
    · simp only [hg₀]
      rw [hfg y hy]
      ring
  obtain ⟨hsA, hsB⟩ := P.isSplit_of_isPeriodicDomain
    (isPeriodicDomain_of_isSplit (b := ∅) hg₀split fun y hy => hy.elim)
  have hFeq : range P.a ∪ range P.b ∪ old = L ∪ U := P.union_circleSet.symm
  have he₂ := ball_subset_closedBall hz₀2
  have hea : ψ z₀ ∈ range P.a := (hiff _ (by simp) z₀ he₂).1.2 (hz₀n _ (by simp) (by norm_num))
  have heb : ψ z₀ ∈ range P.b := (hiff _ (by simp) z₀ he₂).1.2 (hz₀n _ (by simp) (by norm_num))
  have hev := BP.eventually_const_of_split P.isClosed_range.1 P.isClosed_range.2
    BP.PairData.isClosed_old
    (isPreconnected_range P.a_isSmoothEmbedding.contMDiff.continuous)
    (isPreconnected_range P.b_isSmoothEmbedding.contMDiff.continuous) hsA hsB P.hasAxisCharts_a
    P.hasAxisCharts_b hea heb ⟨fo + go, by
      obtain ⟨N, hN, hNo, hz₀N⟩ := _root_.eventually_nhds_iff.1 hnear
      filter_upwards [(hψ.isOpen_image (hNo.inter isOpen_ball)
        (inter_subset_right.trans (ball_subset_closedBall.trans hball2))).mem_nhds
        (mem_image_of_mem ψ ⟨hz₀N, hz₀2⟩)]
      rintro _ ⟨z, hz, rfl⟩ hzF
      exact (hN z hz.1).2 (by rwa [hFeq] at hzF)⟩
  have hdense : oldᶜ ⊆ closure (L ∪ U)ᶜ := P.old_compl_subset_closure
  have holdo : IsOpen oldᶜ := BP.PairData.isClosed_old.isOpen_compl
  obtain ⟨G, hG, hGc⟩ := BP.exists_extend_of_eventually_const (U := (L ∪ U)ᶜ) holdo
    P.compl_subset_compl_old hdense g₀ fun x hx => by
      rw [← hFeq]
      exact hev x hx
  have hout : ∀ x ∉ L ∪ U, x ∉ A → x ∉ B → G x = φ x := fun x hx hxA hxB => by
    rw [hG hx]
    simp [hg₀, indicator_of_notMem hxA, indicator_of_notMem hxB]
  have hwout : ∀ m, D.w m ∉ A ∧ D.w m ∉ B := fun m => by
    constructor <;>
    · rintro ⟨z, hz, he'⟩
      exact h.notMem ((BP.ball_half_subset (by simp)).2.2 (ball_subset_closedBall hz))
        (he' ▸ Or.inl (Or.inr (mem_range_self m)))
  have hGper : IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) (range D.w) G := by
    refine isPeriodicDomain_of_isSplit (fun x => ?_) ?_
    · by_cases hx : x ∈ old
      · have hxa : x ∉ range P.a ∪ range P.b := by
          rintro (h' | h') <;> simp only [hP, BP.IsFreeDisc.pairData] at h'
          · exact disjoint_left.1 (h.disjoint_range (by simp) subset_rfl) h'
              (Or.inl (Or.inl hx))
          · exact disjoint_left.1 (h.disjoint_range (by simp) subset_rfl) h'
              (Or.inl (Or.inl hx))
        obtain ⟨V, hV, hxV, f, g, hf, hg, hfg⟩ := hg₀split x
        refine ⟨V ∩ (range P.a ∪ range P.b)ᶜ,
          hV.inter (P.isClosed_range.1.union P.isClosed_range.2).isOpen_compl, ⟨hxV, hxa⟩,
          f, g, hf.mono ?_, hg.mono ?_, fun y hy => ?_⟩
        · rintro y ⟨⟨hy, hy'⟩, hyL⟩
          refine ⟨hy, fun h' => ?_⟩
          rw [hL, P.circleSet_lower] at h'
          exact h'.elim (fun h'' => hy' (Or.inl h'')) hyL
        · rintro y ⟨⟨hy, hy'⟩, hyU⟩
          refine ⟨hy, fun h' => ?_⟩
          rw [hU, P.circleSet_upper] at h'
          exact h'.elim (fun h'' => hy' (Or.inr h'')) hyU
        · have hyF : y ∈ (L ∪ U)ᶜ := by
            rw [← hFeq]
            rintro (h' | h')
            exacts [hy.1.2 h', hy.2 h']
          rw [hG hyF]
          exact hfg y ⟨hy.1.1, hyF⟩
      · exact ⟨oldᶜ, holdo, hx, G, 0, fun y hy => ((continuousAt_const (y := G y)).congr
          ((hGc y hy.1).mono fun z hz => hz.symm)).continuousWithinAt, continuousOn_const,
          fun y _ => by simp⟩
    · rintro _ ⟨m, rfl⟩
      have hm : D.w m ∉ L ∪ U := P.addPair.w_notMem m.succ
      rw [hout _ hm (hwout m).1 (hwout m).2]
      exact hφ.2.1 _ ⟨m.succ, rfl⟩
  have hGpos : ∀ x ∈ univ \ old, 0 ≤ G x := by
    rintro x ⟨-, hx⟩
    by_cases hxK : x ∈ ψ '' closedBall 0 2
    · have h2 : (2 : ℂ) ∈ closedBall (0 : ℂ) 2 := by simp
      have hcomp : ψ '' closedBall 0 2 ⊆ connectedComponentIn oldᶜ (ψ 2) :=
        ((convex_closedBall _ _).isPreconnected.image ψ hcψ).subset_connectedComponentIn
          (mem_image_of_mem ψ h2) (by rintro _ ⟨z, hz, rfl⟩; exact hoff z hz)
      rw [BP.eq_of_mem_connectedComponentIn hGc (hcomp hxK)]
      have hnl : ¬‖(2 : ℂ) - -(1 / 2)‖ ≤ 1 ∧ ¬‖(2 : ℂ) - 1 / 2‖ ≤ 1 := by norm_num
      have hF2 : ψ 2 ∉ L ∪ U := fun h' => h'.elim (fun h'' => hnl.1 ((hL' 2 h2).1 h'').le)
        fun h'' => hnl.2 ((hU' 2 h2).1 h'').le
      rw [hout _ hF2 (fun h' => hnl.1 ((hiff _ (by simp) 2 h2).2.1 h').le)
        fun h' => hnl.2 ((hiff _ (by simp) 2 h2).2.1 h').le]
      exact hpos _ ⟨mem_univ _, hF2⟩
    · have hK : IsClosed (ψ '' closedBall 0 2) :=
        ((isCompact_closedBall 0 2).image_of_continuousOn hcψ).isClosed
      obtain ⟨y, ⟨hyG, hyK⟩, hyF⟩ := mem_closure_iff_nhds.1 (hdense hx) _
        ((hGc x hx).and (hK.isOpen_compl.mem_nhds hxK))
      have hnot : ∀ c : ℂ, ‖c‖ = 1 / 2 → y ∉ ψ '' ball c 1 := fun c hc h' =>
        hyK (image_mono (ball_subset_closedBall.trans (BP.ball_half_subset hc).2.2) h')
      rw [← hyG, hout y hyF (hnot _ (by simp)) (hnot _ (by simp))]
      exact hpos _ ⟨mem_univ _, hyF⟩
  have hG0 := hD G hGper hGpos
  -- the values in the four quarters
  obtain ⟨ε, hε, hεn⟩ := Metric.eventually_nhds_iff.1 hnear
  set t : ℝ := min (ε / 2) (1 / 4)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  have ht4 : t ≤ 1 / 4 := min_le_right _ _
  have hval : ∀ v : ℂ, ‖v‖ = 1 →
      (1 / 2 + t * v.re) ^ 2 + (s + t * v.im) ^ 2 ≠ 1 →
      (-(1 / 2) + t * v.re) ^ 2 + (s + t * v.im) ^ 2 ≠ 1 →
      ψ (z₀ + t * v) ∉ L ∪ U ∧ g₀ (ψ (z₀ + t * v)) = fo + go ∧
        z₀ + t * v ∈ closedBall (0 : ℂ) 2 := by
    intro v hv h1 h2
    obtain ⟨hz, hgv⟩ := hεn (show dist (z₀ + t * v) z₀ < ε by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, hv, mul_one, Complex.norm_real,
        Real.norm_of_nonneg ht.le]
      linarith [min_le_left (ε / 2) (1 / 4)])
    have hoffF : ψ (z₀ + t * v) ∉ L ∪ U := by
      rintro (h' | h')
      · have := hnorm (z₀ + t * v) (-(1 / 2))
        rw [(hL' _ hz).1 h'] at this
        exact h1 (by simp [hz₀] at this; linarith [this, add_comm (t * v.re) (1 / 2)])
      · have := hnorm (z₀ + t * v) (1 / 2)
        rw [(hU' _ hz).1 h'] at this
        exact h2 (by simp [hz₀] at this; linarith [this, add_comm (t * v.re) (-(1 / 2))])
    exact ⟨hoffF, hgv hoffF, hz⟩
  obtain ⟨hO', vO, zO⟩ := hval Complex.I Complex.norm_I
    (by simp; nlinarith) (by simp; nlinarith)
  obtain ⟨hI', vI, zI⟩ := hval (-Complex.I) (by simp) (by simp; nlinarith) (by simp; nlinarith)
  obtain ⟨hH', vH, zH⟩ := hval (-1) (by simp) (by simp; nlinarith) (by simp; nlinarith)
  obtain ⟨hV', vV, zV⟩ := hval 1 (by simp) (by simp; nlinarith) (by simp; nlinarith)
  have hin : ∀ (v c : ℂ), z₀ + t * v ∈ closedBall (0 : ℂ) 2 → ‖c‖ = 1 / 2 → c.im = 0 →
      ((-c.re + t * v.re) ^ 2 + (s + t * v.im) ^ 2 < 1 →
        ψ (z₀ + t * v) ∈ ψ '' ball c 1) ∧
      (1 < (-c.re + t * v.re) ^ 2 + (s + t * v.im) ^ 2 →
        ψ (z₀ + t * v) ∉ ψ '' ball c 1) := by
    intro v c hz hc hci
    have hq : ‖z₀ + t * v - c‖ ^ 2 = (-c.re + t * v.re) ^ 2 + (s + t * v.im) ^ 2 := by
      rw [hnorm]
      simp [hz₀, hci]
      ring
    refine ⟨fun h' => (hiff c hc _ hz).2.2 ?_, fun h' h'' => ?_⟩
    · exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rwa [hq, one_pow])
    · have := pow_lt_pow_left₀ ((hiff c hc _ hz).2.1 h'') (norm_nonneg _) two_ne_zero
      rw [hq, one_pow] at this
      linarith
  have hc₀ : (0 : ℤ) = fo + go := by
    rw [← vO, ← hG hO']
    exact (hG0 _ ⟨mem_univ _, hoff _ zO⟩).symm
  have hHpos : 0 ≤ fi - fo := by
    have hmA : ψ (z₀ + t * (-1)) ∈ A := (hin _ (-(1 / 2)) zH (by simp) (by simp)).1
      (by simp; nlinarith)
    have hmB : ψ (z₀ + t * (-1)) ∉ B := (hin _ (1 / 2) zH (by simp) (by simp)).2
      (by simp; nlinarith)
    have := hpos _ ⟨mem_univ _, hH'⟩
    simp only [hg₀, indicator_of_mem hmA, indicator_of_notMem hmB, Pi.one_apply] at vH
    linarith
  have hVpos : 0 ≤ gi - go := by
    have hmA : ψ (z₀ + t * 1) ∉ A := (hin _ (-(1 / 2)) zV (by simp) (by simp)).2
      (by simp; nlinarith)
    have hmB : ψ (z₀ + t * 1) ∈ B := (hin _ (1 / 2) zV (by simp) (by simp)).1
      (by simp; nlinarith)
    have := hpos _ ⟨mem_univ _, hV'⟩
    simp only [hg₀, indicator_of_notMem hmA, indicator_of_mem hmB, Pi.one_apply] at vV
    linarith
  have hsum : (fi - fo) + (gi - go) = 0 := by
    have hmA : z₀ + t * (-Complex.I) ∈ ball (-(1 / 2) : ℂ) 1 ∧
        z₀ + t * (-Complex.I) ∈ ball (1 / 2 : ℂ) 1 := by
      constructor <;>
      · rw [mem_ball, dist_eq_norm]
        refine lt_of_pow_lt_pow_left₀ 2 zero_le_one ?_
        rw [hnorm, one_pow]
        simp [hz₀]
        nlinarith
    set K : Set ℂ := ball (-(1 / 2)) 1 ∩ ball (1 / 2) 1
    have hK2 : K ⊆ closedBall (0 : ℂ) 2 := fun z hz =>
      (BP.ball_half_subset (c := 1 / 2) (by simp)).2.2 (ball_subset_closedBall hz.2)
    have hKF : ψ '' K ⊆ univ \ (L ∪ U) := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨mem_univ _, fun h' => h'.elim (fun h'' => ?_) fun h'' => ?_⟩
      · exact (mem_ball_iff_norm.1 hz.1).ne ((hL' z (hK2 hz)).1 h'')
      · exact (mem_ball_iff_norm.1 hz.2).ne ((hU' z (hK2 hz)).1 h'')
    have h0K : (0 : ℂ) ∈ K := by constructor <;> simp <;> norm_num
    have hφ0 : φ (ψ (z₀ + t * (-Complex.I))) = 0 := by
      rw [hφ.1 (ψ 0) (hKF (mem_image_of_mem ψ h0K)) _
        ((((convex_ball _ _).inter (convex_ball _ _)).isPreconnected.image ψ
          (hcψ.mono hK2)).subset_connectedComponentIn (mem_image_of_mem ψ h0K) hKF
          (mem_image_of_mem ψ hmA))]
      exact hφ.2.1 _ ⟨0, rfl⟩
    simp only [hg₀, hA, hB, hφ0, indicator_of_mem (mem_image_of_mem ψ hmA.1),
      indicator_of_mem (mem_image_of_mem ψ hmA.2), Pi.one_apply] at vI
    linarith
  rintro y ⟨-, hy⟩
  have hyold : y ∉ old := P.compl_subset_compl_old hy
  have := hG hy
  rw [hG0 y ⟨mem_univ _, hyold⟩] at this
  simp only [hg₀, show fi - fo = 0 by linarith, show gi - go = 0 by linarith, zero_mul, add_zero,
    sub_zero] at this
  exact this.symm

end FloerAnalysis.INV
