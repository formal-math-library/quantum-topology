/-
A map of a punctured half disc with finite energy extends over the puncture.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Sheets
import Canon.Lemmas.Analysis.ShortArc
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Removal of a corner

Let an open map of a half disc to a closed surface be continuous on the edge less the centre, with
one half of the edge in a closed set `A`, the other in a closed set `B`, which meet in finitely
many points, and let its energy be finite.  Among the half circles about the centre there are
arbitrarily short ones, and these lie near a point of `A ∩ B`.  What two of them bound covers a
region of the complement of the curves or lies near `A ∩ B`, and near the centre there is no energy
left for a region.  So the map has a limit at the centre.

## Main results

* `BorderedFloer.FiniteEnergy.exists_finite_regions`: a closed set bounded by the curves lies
  near finitely many points, or covers one of finitely many open sets.
* `BorderedFloer.FiniteEnergy.exists_le_energy`: covering an open set costs energy.
* `BorderedFloer.FiniteEnergy.exists_tendsto`: the limit.
-/

open scoped Topology Manifold ContDiff ENNReal Real ComplexConjugate
open Set Filter MeasureTheory

noncomputable section

namespace BorderedFloer.FiniteEnergy

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [CompactSpace S]

/-- Let the complement of the closed set `C` be locally finitely connected and let `W` be a closed
neighbourhood of finitely many points.  There are a smaller neighbourhood `W'` and finitely many
non-empty open sets such that a closed set which is a neighbourhood of its points off `C ∪ W'` and
has its points off `C` dense lies in `W` or contains one of the open sets. -/
theorem exists_finite_regions {C : Set S} (hC : IsClosed C)
    (hloc : ∀ p : S, ∀ W ∈ 𝓝 p, ∃ U ∈ 𝓝 p, ∃ P : Set (Set S), P.Finite ∧
      (∀ s ∈ P, IsPreconnected s ∧ s ⊆ W \ C) ∧ U \ C ⊆ ⋃₀ P)
    {F : Set S} (hF : F.Finite) {W : Set S} (hW : ∀ a ∈ F, W ∈ 𝓝 a) (hWc : IsClosed W) :
    ∃ W' : Set S, IsClosed W' ∧ (∀ a ∈ F, W' ∈ 𝓝 a) ∧ ∃ 𝒢 : Set (Set S), 𝒢.Finite ∧
      (∀ G ∈ 𝒢, IsOpen G ∧ G.Nonempty ∧ Disjoint G (C ∪ W')) ∧
      ∀ K : Set S, IsClosed K → K ⊆ closure (K \ C) → (∀ s ∈ K, s ∉ C ∪ W' → K ∈ 𝓝 s) →
        K ⊆ W ∨ ∃ G ∈ 𝒢, G ⊆ K := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace ℂ S
  -- a smaller closed neighbourhood
  obtain ⟨W', hW'F, hW'c, hW'W⟩ : ∃ W' : Set S, (∀ a ∈ F, W' ∈ 𝓝 a) ∧ IsClosed W' ∧
      W' ⊆ interior W := by
    have h : interior W ∈ 𝓝ˢ F := isOpen_interior.mem_nhdsSet.2 fun a ha =>
      mem_interior_iff_mem_nhds.2 (hW a ha)
    obtain ⟨V, hVo, hFV, hVW⟩ := normal_exists_closure_subset hF.isClosed isOpen_interior
      (subset_interior_iff_mem_nhdsSet.2 (by simpa using h))
    exact ⟨closure V, fun a ha => mem_of_superset (hVo.mem_nhds (hFV ha)) subset_closure,
      isClosed_closure, by simpa using hVW⟩
  set V := (C ∪ W')ᶜ
  have hVo : IsOpen V := (hC.union hW'c).isOpen_compl
  have hstep : ∀ p : S, p ∉ interior W → ∃ U ∈ 𝓝 p, ∃ P : Set (Set S), P.Finite ∧
      (∀ s ∈ P, IsPreconnected s ∧ s ⊆ V) ∧ U \ C ⊆ ⋃₀ P := fun p hp => by
    obtain ⟨U, hU, P, hP, hPs, hcov⟩ := hloc p W'ᶜ
      (hW'c.isOpen_compl.mem_nhds fun h => hp (hW'W h))
    exact ⟨U, hU, P, hP, fun s hs => ⟨(hPs s hs).1, fun x hx =>
      fun h => h.elim ((hPs s hs).2 hx).2 ((hPs s hs).2 hx).1⟩, hcov⟩
  choose! U hU P hP hPs hcov using hstep
  obtain ⟨t, hts, ht⟩ := (isOpen_interior (s := W)).isClosed_compl.isCompact.elim_nhds_subcover
    U fun p hp => hU p hp
  refine ⟨W', hW'c, hW'F, (fun x => connectedComponentIn V x) ''
    ⋃ p ∈ t, ⋃ s ∈ {s ∈ P p | s.Nonempty}, {x | ∃ h : s.Nonempty, x = h.some}, ?_, ?_, ?_⟩
  · refine Set.Finite.image _ (t.finite_toSet.biUnion fun p hp =>
      ((hP p (hts p hp)).subset (sep_subset _ _)).biUnion fun s hs => ?_)
    exact (finite_singleton hs.2.some).subset fun x ⟨_, hx⟩ => hx
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 hx
    obtain ⟨s, hs, h, rfl⟩ := mem_iUnion₂.1 hx
    have hxV := (hPs p (hts p hp) s hs.1).2 h.some_mem
    exact ⟨hVo.connectedComponentIn, ⟨_, mem_connectedComponentIn hxV⟩,
      disjoint_left.2 fun y hy hy' => connectedComponentIn_subset V _ hy hy'⟩
  · intro K hK hdense hopen
    by_contra! hne
    obtain ⟨hKW, hG⟩ := hne
    obtain ⟨x, ⟨hxK, hxC⟩, hxW⟩ : ∃ x ∈ K \ C, x ∉ W := by
      by_contra! h
      exact hKW (hdense.trans (closure_minimal h hWc))
    obtain ⟨p, hp, hxU⟩ := mem_iUnion₂.1 (ht (fun h => hxW (interior_subset h) :
      x ∈ (interior W)ᶜ))
    obtain ⟨s, hs, hxs⟩ := hcov p (hts p hp) ⟨hxU, hxC⟩
    have hne : s.Nonempty := ⟨x, hxs⟩
    obtain ⟨hsp, hsV⟩ := hPs p (hts p hp) s hs
    have hxG : x ∈ connectedComponentIn V hne.some :=
      hsp.subset_connectedComponentIn hne.some_mem hsV hxs
    refine hG _ ⟨hne.some, mem_iUnion₂.2 ⟨p, hp, mem_iUnion₂.2 ⟨s, ⟨hs, hne⟩, hne, rfl⟩⟩, rfl⟩
      ((isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_interior
        hK.isOpen_compl (disjoint_compl_right.mono_left interior_subset) (fun y hy => ?_)
        ⟨x, hxG, ?_⟩).trans interior_subset)
    · exact or_iff_not_imp_right.2 fun hyK => mem_interior_iff_mem_nhds.2
        (hopen y (not_not.1 hyK) (connectedComponentIn_subset V _ hy))
    · exact mem_interior_iff_mem_nhds.2 (hopen x hxK (hsV hxs))

section Energy

open FloerAnalysis Complex

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- The pulled-back area form is at most half the squared norm of the derivative. -/
theorem abs_areaJacobian_le (hg : IsInvariantI g) (f : ℂ → S) (z : ℂ) :
    |areaJacobian g f z| ≤ 2⁻¹ * (metricAt g (f z) (derivAt f z 1) (derivAt f z 1) +
      metricAt g (f z) (derivAt f z I) (derivAt f z I)) := by
  have h1 := inner_one_pos (g := g) (f z)
  rw [areaJacobian, inner_I_mul_eq hg, inner_self_eq hg _ (derivAt f z 1),
    inner_self_eq hg _ (derivAt f z I), ← mul_add, abs_mul, abs_of_pos h1, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((abs_im_le_norm _).trans ?_) h1.le
  rw [norm_mul, norm_conj, normSq_eq_norm_sq, normSq_eq_norm_sq]
  nlinarith [sq_nonneg (‖derivAt f z 1‖ - ‖derivAt f z I‖)]

/-- **Covering an open set costs energy.** -/
theorem exists_le_energy (hg : IsInvariantI g) {G : Set S} (hG : IsOpen G) (hne : G.Nonempty) :
    ∃ η : ℝ≥0∞, 0 < η ∧ ∀ (f : ℂ → S) (Ω : Set ℂ), MeasurableSet Ω →
      (∀ z ∈ Ω, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) → G ⊆ f '' Ω → η ≤ energy g Ω f := by
  obtain ⟨c, hc⟩ := hne
  set φ := chartAt ℂ c
  set O := G ∩ φ.source
  have hO : IsOpen O := hG.inter φ.open_source
  have hT : IsOpen (φ '' O) := φ.isOpen_image_of_subset_source hO inter_subset_right
  have hTt : φ '' O ⊆ φ.target := (image_mono inter_subset_right).trans φ.image_source_eq_target.le
  set ρ : ℂ → ℝ≥0∞ := φ.target.indicator fun y => ENNReal.ofReal (chartArea g c y)
  have hρ : Measurable ρ := measurable_indicator_chartArea c
  refine ⟨∫⁻ y in φ '' O, ρ y, ?_, fun f Ω hΩ hd hcov => ?_⟩
  · rw [setLIntegral_pos_iff hρ]
    refine lt_of_lt_of_le (hT.measure_pos volume ⟨_, mem_image_of_mem φ ⟨hc, mem_chart_source ℂ c⟩⟩)
      (measure_mono fun y hy => ⟨?_, hy⟩)
    rw [Function.mem_support, show ρ y = _ from indicator_of_mem (hTt hy) _]
    exact (ENNReal.ofReal_pos.2 (chartArea_pos c (hTt hy))).ne'
  have hcont : ContinuousOn f Ω := fun z hz => (hd z hz).continuousAt.continuousWithinAt
  set s := Ω ∩ f ⁻¹' O
  have hs : MeasurableSet s := by
    obtain ⟨U, hU, hUe⟩ := continuousOn_iff'.1 hcont O hO
    rw [show s = U ∩ Ω by rw [← hUe, inter_comm]]
    exact hU.measurableSet.inter hΩ
  set h : ℂ → ℂ := fun w => φ (f w)
  have hform := lintegral_abs_det_mul_eq_lintegral_encard_mul volume hs
    (fun z hz => (hasFDerivAt_chart_comp (hd z hz.1) hz.2.2).hasFDerivWithinAt) hρ
  calc ∫⁻ y in φ '' O, ρ y ≤ ∫⁻ y, (s ∩ h ⁻¹' {y}).encard * ρ y := by
        rw [← lintegral_indicator hT.measurableSet]
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ φ '' O
        · rw [indicator_of_mem hy]
          obtain ⟨a, ha, rfl⟩ := hy
          obtain ⟨z, hz, rfl⟩ := hcov ha.1
          have h1 : 1 ≤ (s ∩ h ⁻¹' {φ (f z)}).encard :=
            one_le_encard_iff_nonempty.2 ⟨z, ⟨hz, ha⟩, rfl⟩
          exact le_mul_of_one_le_left zero_le (ENat.toENNReal_one ▸ ENat.toENNReal_le.2 h1)
        · rw [indicator_of_notMem hy]
          exact zero_le
    _ = ∫⁻ z in s, ENNReal.ofReal |(fderiv ℝ h z).det| * ρ (h z) := hform.symm
    _ ≤ ∫⁻ z in s, 2⁻¹ * ENNReal.ofReal
          (metricAt g (f z) (derivAt f z 1) (derivAt f z 1) +
            metricAt g (f z) (derivAt f z I) (derivAt f z I)) := by
        refine setLIntegral_mono' hs fun z hz => ?_
        have ht : h z ∈ φ.target := φ.map_source hz.2.2
        have hpos := chartArea_pos (g := g) c ht
        rw [show ρ (h z) = _ from indicator_of_mem ht _, ← ENNReal.ofReal_mul (abs_nonneg _)]
        have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
          rw [ENNReal.ofReal_inv_of_pos two_pos]; simp
        rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (abs_areaJacobian_le hg f z))
        rw [areaJacobian_eq_chartArea_mul hg (hd z hz.1) hz.2.2, abs_mul, abs_of_pos hpos, mul_comm]
    _ = 2⁻¹ * ∫⁻ z in s, ENNReal.ofReal
          (metricAt g (f z) (derivAt f z 1) (derivAt f z 1) +
            metricAt g (f z) (derivAt f z I) (derivAt f z I)) :=
        lintegral_const_mul' _ _ (by simp)
    _ ≤ energy g Ω f := mul_le_mul_right (lintegral_mono_set inter_subset_left) _

end Energy

/-- The half disc of radius `R` above the real line. -/
def halfDisc (R : ℝ) : Set ℂ :=
  Metric.ball 0 R ∩ {z | 0 < z.im}

theorem isOpen_halfDisc (R : ℝ) : IsOpen (halfDisc R) :=
  Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)

/-- The half disc with its edge, less the centre. -/
def edgedHalfDisc (R : ℝ) : Set ℂ :=
  (Metric.ball 0 R ∩ {z | 0 ≤ z.im}) \ {0}

/-- **Short half circles.**  For a map of finite Dirichlet integral some half circle about the
centre, of a radius less than any given one, is as short as one likes. -/
theorem exists_short_arc {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {f : ℂ → G} {R : ℝ} (hR : 0 < R) (hc : ContinuousOn f (edgedHalfDisc R))
    (hd : DifferentiableOn ℝ f (halfDisc R)) (hE : ∫⁻ z in halfDisc R, ‖fderiv ℝ f z‖ₑ ^ 2 ≠ ⊤)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s ∈ Ioo 0 R, ∀ a ∈ Icc 0 π, ∀ b ∈ Icc 0 π,
      dist (f (circleMap 0 s a)) (f (circleMap 0 s b)) < δ := by
  set ρ : ℂ → ℝ≥0∞ := (halfDisc R).indicator fun z => ‖fderiv ℝ f z‖ₑ
  have hρ : Measurable ρ :=
    (measurable_fderiv ℝ f).enorm.indicator (isOpen_halfDisc R).measurableSet
  set E := ∫⁻ z in Metric.ball 0 R, ρ z ^ 2
  have hEρ : E ≠ ⊤ := by
    refine ne_top_of_le_ne_top hE ?_
    have h : ∀ z, ρ z ^ 2 = (halfDisc R).indicator (fun z => ‖fderiv ℝ f z‖ₑ ^ 2) z := fun z => by
      by_cases hz : z ∈ halfDisc R
      · rw [indicator_of_mem hz, show ρ z = _ from indicator_of_mem hz _]
      · rw [indicator_of_notMem hz, show ρ z = _ from indicator_of_notMem hz _,
          zero_pow two_ne_zero]
    simp only [E, h]
    exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans
      (lintegral_indicator (isOpen_halfDisc R).measurableSet _).le
  set M : ℝ := (2 * π * E.toReal + 1) / δ ^ 2
  have hM : 0 < M := by positivity
  have hr : R * Real.exp (-M) < R := mul_lt_of_lt_one_right hR
    (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hM))
  obtain ⟨s, ⟨hs, -⟩, hL⟩ := Analysis.ShortArc.exists_radius_sq_mul_log_le hρ 0
    (mul_pos hR (Real.exp_pos (-M))) hr finite_empty
  have hs0 : 0 < s := (mul_pos hR (Real.exp_pos _)).trans hs.1
  set L := ∫⁻ θ in Ioo (-π) π, ρ (circleMap 0 s θ) * ENNReal.ofReal s
  have hlog : Real.log (R / (R * Real.exp (-M))) = M := by
    rw [← div_div, div_self hR.ne', one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  rw [hlog] at hL
  have hLδ : L < ENNReal.ofReal δ := by
    by_contra! hle
    have h1 := (mul_le_mul_left (pow_le_pow_left' hle 2) (ENNReal.ofReal M)).trans hL
    rw [← ENNReal.ofReal_pow hδ.le, ← ENNReal.ofReal_mul (by positivity),
      show (∫⁻ z in Metric.ball 0 R, ρ z ^ 2) = ENNReal.ofReal E.toReal from
        (ENNReal.ofReal_toReal hEρ).symm, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have h2 : δ ^ 2 * M = 2 * π * E.toReal + 1 := mul_div_cancel₀ _ (by positivity)
    linarith
  refine ⟨s, ⟨hs0, hs.2⟩, ?_⟩
  have him : ∀ θ, (circleMap 0 s θ).im = s * Real.sin θ := fun θ => by
    simp [circleMap_zero, Complex.exp_ofReal_mul_I_im]
  have hball : ∀ θ, circleMap 0 s θ ∈ Metric.ball 0 R := fun θ => by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hs0]
    exact hs.2
  have hmem : MapsTo (circleMap 0 s) (Icc 0 π) (edgedHalfDisc R) := fun θ hθ =>
    ⟨⟨hball θ, (mul_nonneg hs0.le
      (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)).trans_eq (him θ).symm⟩,
      fun h => hs0.ne' (circleMap_eq_center_iff.1 h)⟩
  have hmem' : MapsTo (circleMap 0 s) (Ioo 0 π) (halfDisc R) := fun θ hθ =>
    ⟨hball θ, (mul_pos hs0 (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)).trans_eq (him θ).symm⟩
  suffices h : ∀ a ∈ Icc 0 π, ∀ b ∈ Icc 0 π, a ≤ b →
      dist (f (circleMap 0 s b)) (f (circleMap 0 s a)) < δ from fun a ha b hb => by
    rcases le_total a b with hab | hab
    · exact dist_comm (f (circleMap 0 s b)) _ ▸ h a ha b hb hab
    · exact h b hb a ha hab
  intro a ha b hb hab
  have hsub : Ioo a b ⊆ Ioo 0 π := Ioo_subset_Ioo ha.1 hb.2
  have hpath := Analysis.ShortArc.edist_le_lintegral (f := fun θ => f (circleMap 0 s θ)) hab
    ((hc.comp (continuous_circleMap 0 s).continuousOn hmem).mono (Icc_subset_Icc ha.1 hb.2))
    (fun t ht => ((hd _ (hmem' (hsub ht))).differentiableAt
      ((isOpen_halfDisc R).mem_nhds (hmem' (hsub ht)))).comp t (differentiable_circleMap 0 s t))
    (h := fun θ => ρ (circleMap 0 s θ) * ENNReal.ofReal s) fun t ht => by
      have hdt := (hd _ (hmem' (hsub ht))).differentiableAt
        ((isOpen_halfDisc R).mem_nhds (hmem' (hsub ht)))
      have hdc : HasDerivAt (fun θ => f (circleMap 0 s θ)) _ t :=
        hdt.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_circleMap 0 s t)
      rw [hdc.deriv, show ρ (circleMap 0 s t) = _ from indicator_of_mem (hmem' (hsub ht)) _]
      refine (ContinuousLinearMap.le_opENorm _ _).trans (mul_le_mul' le_rfl (le_of_eq ?_))
      rw [← ofReal_norm]
      simp [abs_of_pos hs0]
  have hlt := (hpath.trans (lintegral_mono_set (Ioo_subset_Ioo (by linarith [ha.1, Real.pi_pos])
    hb.2))).trans_lt hLδ
  rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ] at hlt

/-- Points close to two closed sets at once are close to their intersection. -/
theorem exists_near_inter {S : Type*} [TopologicalSpace S] [CompactSpace S] {G : Type*}
    [MetricSpace G] {e : S → G} (he : Continuous e) (hinj : Function.Injective e) {A B W : Set S}
    (hA : IsClosed A) (hB : IsClosed B) (hW : ∀ a ∈ A ∩ B, W ∈ 𝓝 a) :
    ∃ δ > 0, ∀ a ∈ A, ∀ b ∈ B, ∀ p, dist (e p) (e a) < δ → dist (e p) (e b) < δ → p ∈ W := by
  set K := A ×ˢ B ×ˢ (interior W)ᶜ
  have hK : IsCompact K := (hA.prod (hB.prod isOpen_interior.isClosed_compl)).isCompact
  set φ : S × S × S → ℝ := fun q => max (dist (e q.2.2) (e q.1)) (dist (e q.2.2) (e q.2.1))
  have hφ : Continuous φ := by fun_prop
  have hpos : ∀ q ∈ K, 0 < φ q := by
    rintro ⟨a, b, p⟩ ⟨ha, hb, hp⟩
    by_contra! h
    have h1 : p = a := hinj (dist_le_zero.1 ((le_max_left _ _).trans h))
    have h2 : p = b := hinj (dist_le_zero.1 ((le_max_right _ _).trans h))
    subst h1
    subst h2
    exact hp (mem_interior_iff_mem_nhds.2 (hW p ⟨ha, hb⟩))
  rcases K.eq_empty_or_nonempty with h0 | h0
  · refine ⟨1, one_pos, fun a ha b hb p _ _ => interior_subset (not_not.1 fun hp => ?_)⟩
    exact (h0.subset (⟨ha, hb, hp⟩ : (a, b, p) ∈ K)).elim
  · obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn h0 hφ.continuousOn
    refine ⟨φ q, hpos q hq, fun a ha b hb p h1 h2 => interior_subset (not_not.1 fun hp => ?_)⟩
    exact (max_lt h1 h2).not_ge (hmin (⟨ha, hb, hp⟩ : (a, b, p) ∈ K))

/-- The edged half disc less its centre is connected, and the half disc is dense in it. -/
theorem edgedHalfDisc_spec {R : ℝ} (hR : 0 < R) : IsPreconnected (edgedHalfDisc R) ∧
    edgedHalfDisc R ⊆ closure (halfDisc R) := by
  obtain ⟨h1, -, -, h4⟩ := BorderedRiemannSurface.halfBall_properties (c := 0) le_rfl hR
    fun h => absurd h (lt_irrefl _)
  exact ⟨h1, sdiff_subset.trans h4⟩

section Limit

open FloerAnalysis Complex

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {A B : Set S} {f : ℂ → S} {R : ℝ}

/-- Near the centre there are half circles in any neighbourhood of the common points of the two
curves. -/
theorem exists_arc_subset (hA : IsClosed A) (hB : IsClosed B) (hR : 0 < R)
    (hc : ContinuousOn f (edgedHalfDisc R))
    (hd : ∀ z ∈ halfDisc R, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)
    (hE : energy g (halfDisc R) f ≠ ⊤) (hp : ∀ x : ℝ, x ∈ Ioo 0 R → f x ∈ A)
    (hn : ∀ x : ℝ, x ∈ Ioo 0 R → f (-x) ∈ B) {W : Set S} (hW : ∀ a ∈ A ∩ B, W ∈ 𝓝 a) :
    ∃ s ∈ Ioo 0 R, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ = s → f z ∈ W := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := IsManifold.real_of_complex S
  obtain ⟨n, e, he, hemb, -⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, ℂ)) (M := S)
  have he' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 1 e := he.of_le (by simp)
  obtain ⟨D, hD⟩ := Strips.exists_norm_mfderiv_sq_le g he'
  have hdiff : ∀ z ∈ halfDisc R, DifferentiableAt ℝ (fun w => e (f w)) z ∧
      ‖fderiv ℝ (fun w => e (f w)) z‖ ^ 2 ≤ D * (metricAt g (f z) (derivAt f z 1) (derivAt f z 1) +
        metricAt g (f z) (derivAt f z I) (derivAt f z I)) := fun z hz => by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e (f z) :=
      he'.mdifferentiableAt one_ne_zero
    have h2 := h1.comp z (hd z hz)
    refine ⟨mdifferentiableAt_iff_differentiableAt.1 h2, ?_⟩
    set L := fderiv ℝ (fun w => e (f w)) z
    have hL : ∀ v : ℂ, ‖L v‖ ^ 2 ≤ D * metricAt g (f z) (derivAt f z v) (derivAt f z v) :=
      fun v => by
      refine le_trans (le_of_eq ?_) (hD (f z) (derivAt f z v))
      rw [show L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (e ∘ f) z from
        mfderiv_eq_fderiv.symm, mfderiv_comp z h1 (hd z hz)]
      rfl
    have hop : ‖L‖ ^ 2 ≤ ‖L 1‖ ^ 2 + ‖L I‖ ^ 2 := by
      rw [← Real.sqrt_le_sqrt_iff (by positivity), Real.sqrt_sq (norm_nonneg _)]
      refine L.opNorm_le_bound (Real.sqrt_nonneg _) fun v => ?_
      have hv : L v = v.re • L 1 + v.im • L I := by
        rw [← map_smul, ← map_smul, ← map_add]
        congr 1
        simp
      rw [hv, norm_def, ← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, normSq_apply]
      nlinarith [sq_nonneg (|v.re| * ‖L I‖ - |v.im| * ‖L 1‖), sq_abs v.re, sq_abs v.im]
    rw [mul_add]
    exact hop.trans (add_le_add (hL 1) (hL I))
  obtain ⟨δ, hδ, hnear⟩ := exists_near_inter he.continuous hemb.injective hA hB hW
  have hfin : ∫⁻ z in halfDisc R, ‖fderiv ℝ (fun w => e (f w)) z‖ₑ ^ 2 ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := D * (2 * energy g (halfDisc R) f)) (by finiteness) ?_
    rw [energy, ← mul_assoc 2, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul,
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine setLIntegral_mono' (isOpen_halfDisc R).measurableSet fun z hz => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul D.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (hdiff z hz).2
  obtain ⟨s, hs, harc⟩ := exists_short_arc (f := fun w => e (f w)) hR
    (he.continuous.comp_continuousOn hc) (fun z hz => (hdiff z hz).1.differentiableWithinAt) hfin hδ
  refine ⟨s, hs, fun z hz hzs => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc 0 π := ⟨le_rfl, Real.pi_pos.le⟩
  have hπ : π ∈ Icc 0 π := ⟨Real.pi_pos.le, le_rfl⟩
  have hz' : z = circleMap 0 s z.arg := by
    rw [circleMap_zero, ← hzs, norm_mul_exp_arg_mul_I]
  have hθ : z.arg ∈ Icc 0 π := ⟨arg_nonneg_iff.2 hz, arg_le_pi z⟩
  rw [hz']
  refine hnear _ (hp s hs) _ (hn s hs) _ ?_ ?_
  · simpa [circleMap_zero] using harc _ hθ _ h0
  · simpa [circleMap_zero] using harc _ hθ _ hπ

omit [CompactSpace S] in
/-- Near the centre there is little energy. -/
theorem eventually_energy_lt (hE : energy g (halfDisc R) f ≠ ⊤) (hR : 0 < R) {η : ℝ≥0∞}
    (hη : 0 < η) : ∀ᶠ r in 𝓝[>] (0 : ℝ), energy g (halfDisc r) f < η := by
  set h : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (metricAt g (f z) (derivAt f z 1) (derivAt f z 1) +
    metricAt g (f z) (derivAt f z I) (derivAt f z I))
  have hen : ∀ r, energy g (halfDisc r) f = 2⁻¹ * ∫⁻ z in halfDisc r, h z := fun r => rfl
  have hfin : ∫⁻ z in halfDisc R, h z ≠ ⊤ := fun h' => hE (by
    rw [hen, h', ENNReal.mul_top (by simp)])
  have hvol : Tendsto (volume.restrict (halfDisc R) ∘ halfDisc) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hb : Tendsto (fun r : ℝ => volume (Metric.ball (0 : ℂ) r)) (𝓝[>] 0) (𝓝 0) := by
      simp only [Complex.volume_ball]
      have h1 : Tendsto (fun r : ℝ => ENNReal.ofReal r ^ 2 * (NNReal.pi : ℝ≥0∞)) (𝓝 0)
          (𝓝 (ENNReal.ofReal 0 ^ 2 * NNReal.pi)) :=
        ENNReal.Tendsto.mul_const ((ENNReal.continuous_pow 2).tendsto _ |>.comp
          (ENNReal.continuous_ofReal.tendsto 0)) (Or.inr ENNReal.coe_ne_top)
      simpa using h1.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => zero_le)
      fun r => (Measure.restrict_apply_le _ _).trans (measure_mono inter_subset_left)
  have h0 := (tendsto_setLIntegral_zero hfin hvol).eventually_lt_const hη
  filter_upwards [h0, Ioo_mem_nhdsGT hR] with r hr hrR
  have hsub : halfDisc r ⊆ halfDisc R :=
    inter_subset_inter_left _ (Metric.ball_subset_ball hrR.2.le)
  rw [Measure.restrict_restrict (isOpen_halfDisc r).measurableSet,
    inter_eq_left.2 hsub] at hr
  rw [hen]
  refine lt_of_le_of_lt ?_ hr
  exact mul_le_of_le_one_left zero_le (by simp)

/-- Near the centre the map is near the common points of the two curves. -/
theorem exists_mapsTo_nhds (hg : IsInvariantI g) (hA : IsClosed A) (hB : IsClosed B)
    (hAB : (A ∩ B).Finite) (hint : interior (A ∪ B) = ∅)
    (hloc : ∀ p : S, ∀ W ∈ 𝓝 p, ∃ U ∈ 𝓝 p, ∃ P : Set (Set S), P.Finite ∧
      (∀ s ∈ P, IsPreconnected s ∧ s ⊆ W \ (A ∪ B)) ∧ U \ (A ∪ B) ⊆ ⋃₀ P) (hR : 0 < R)
    (hc : ContinuousOn f (edgedHalfDisc R))
    (hd : ∀ z ∈ halfDisc R, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)
    (ho : ∀ z ∈ halfDisc R, ∀ N ∈ 𝓝 z, f '' N ∈ 𝓝 (f z))
    (hE : energy g (halfDisc R) f ≠ ⊤) (hp : ∀ x : ℝ, x ∈ Ioo 0 R → f x ∈ A)
    (hn : ∀ x : ℝ, x ∈ Ioo 0 R → f (-x) ∈ B) {W : Set S} (hW : ∀ a ∈ A ∩ B, W ∈ 𝓝 a)
    (hWc : IsClosed W) : ∃ r ∈ Ioo 0 R, MapsTo f (edgedHalfDisc r) W := by
  obtain ⟨W', hW'c, hW', 𝒢, h𝒢, hG, htrap⟩ := exists_finite_regions (hA.union hB) hloc hAB hW hWc
  -- a radius within which the energy does not cover a region
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ G ∈ 𝒢, ∀ Ω ⊆ halfDisc r, MeasurableSet Ω →
      r < R → ¬ G ⊆ f '' Ω := by
    rw [Filter.eventually_all_finite h𝒢]
    intro G hG'
    obtain ⟨η, hη, hcov⟩ := exists_le_energy hg (hG G hG').1 (hG G hG').2.1
    filter_upwards [eventually_energy_lt hE hR hη] with r hr Ω hΩ hΩm hrR hGΩ
    have hsub : halfDisc r ⊆ halfDisc R :=
      inter_subset_inter_left _ (Metric.ball_subset_ball hrR.le)
    exact (hcov f Ω hΩm (fun z hz => hd z (hsub (hΩ hz))) hGΩ).not_gt
      (lt_of_le_of_lt (mul_le_mul_right (lintegral_mono_set hΩ) _) hr)
  obtain ⟨r₁, hr₁, hr₁0, hr₁R⟩ := (hev.and (Ioo_mem_nhdsGT hR)).exists
  -- restriction to a smaller half disc
  have hres : ∀ r ∈ Ioo 0 R, ∃ s ∈ Ioo 0 r, ∀ z : ℂ, 0 ≤ z.im → ‖z‖ = s → f z ∈ W' := by
    intro r hr
    have hball : Metric.ball (0 : ℂ) r ⊆ Metric.ball 0 R := Metric.ball_subset_ball hr.2.le
    refine exists_arc_subset (g := g) hA hB hr.1
      (hc.mono (sdiff_subset_sdiff_left (inter_subset_inter_left _ hball)))
      (fun z hz => hd z ⟨hball hz.1, hz.2⟩) (ne_top_of_le_ne_top hE
        (mul_le_mul_right (lintegral_mono_set (inter_subset_inter_left _ hball)) _))
      (fun x hx => hp x ⟨hx.1, hx.2.trans hr.2⟩) (fun x hx => hn x ⟨hx.1, hx.2.trans hr.2⟩) hW'
  obtain ⟨t, ht, htW⟩ := hres r₁ ⟨hr₁0, hr₁R⟩
  refine ⟨t, ⟨ht.1, ht.2.trans hr₁R⟩, fun z hz => ?_⟩
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz.2
  have hzt : ‖z‖ < t := mem_ball_zero_iff.1 hz.1.1
  obtain ⟨s, hs, hsW⟩ := hres ‖z‖ ⟨hz0, hzt.trans (ht.2.trans hr₁R)⟩
  set K₀ : Set ℂ := {w | 0 ≤ w.im ∧ s ≤ ‖w‖ ∧ ‖w‖ ≤ t}
  set Ω : Set ℂ := {w | 0 < w.im ∧ s < ‖w‖ ∧ ‖w‖ < t}
  have hΩo : IsOpen Ω := (isOpen_lt continuous_const continuous_im).inter
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  have hK₀ : IsCompact K₀ := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const continuous_im).inter
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const))) ?_
    exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := t)).subset fun w hw =>
      mem_closedBall_zero_iff.2 hw.2.2
  have hK₀R : K₀ ⊆ edgedHalfDisc R := fun w hw =>
    ⟨⟨mem_ball_zero_iff.2 (hw.2.2.trans_lt (ht.2.trans hr₁R)), hw.1⟩, fun h => by
      rw [mem_singleton_iff] at h
      have := hw.2.1
      rw [h, norm_zero] at this
      exact hs.1.not_ge this⟩
  have hΩK : Ω ⊆ K₀ := fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩
  have hΩr : Ω ⊆ halfDisc r₁ := fun w hw => ⟨mem_ball_zero_iff.2 (hw.2.2.trans ht.2), hw.1⟩
  have hst : s < t := hs.2.trans hzt
  have hdense : K₀ ⊆ closure Ω := fun w hw => by
    set P : ℝ × ℝ → ℂ := fun q => circleMap 0 q.1 q.2
    have hP : Continuous P := by
      simp only [P, circleMap_zero]
      fun_prop
    have hw' : w = P (‖w‖, w.arg) := by
      simp only [P, circleMap_zero, norm_mul_exp_arg_mul_I]
    rw [hw']
    refine map_mem_closure hP (s := Ioo s t ×ˢ Ioo 0 π) ?_ fun q hq => ?_
    · rw [closure_prod_eq, closure_Ioo hst.ne, closure_Ioo Real.pi_pos.ne]
      exact ⟨hw.2, arg_nonneg_iff.2 hw.1, arg_le_pi w⟩
    · have hq0 : 0 < q.1 := hs.1.trans hq.1.1
      refine ⟨?_, ?_, ?_⟩
      · simpa [P, circleMap_zero, exp_ofReal_mul_I_im] using
          mul_pos hq0 (Real.sin_pos_of_pos_of_lt_pi hq.2.1 hq.2.2)
      · simpa [P, norm_circleMap_zero, abs_of_pos hq0] using hq.1.1
      · simpa [P, norm_circleMap_zero, abs_of_pos hq0] using hq.1.2
  have hcK : ContinuousOn f K₀ := hc.mono hK₀R
  have hsubR : halfDisc r₁ ⊆ halfDisc R :=
    inter_subset_inter_left _ (Metric.ball_subset_ball hr₁R.le)
  have himg : IsOpen (f '' Ω) := isOpen_iff_mem_nhds.2 fun _ ⟨w, hw, hwe⟩ =>
    hwe ▸ ho w (hsubR (hΩr hw)) Ω (hΩo.mem_nhds hw)
  -- a point of the closed half annulus is inside, or its value is known
  have hcases : ∀ w ∈ K₀, f w ∉ A ∪ B ∪ W' → w ∈ Ω := by
    intro w hw hfw
    refine ⟨hw.1.lt_of_ne fun h0 => hfw (.inl ?_), hw.2.1.lt_of_ne fun h0 =>
      hfw (.inr (hsW w hw.1 h0.symm)), hw.2.2.lt_of_ne fun h0 => hfw (.inr (htW w hw.1 h0))⟩
    have hwre : w = (w.re : ℂ) := Complex.ext rfl (by simp [← h0])
    have hwR : ‖w‖ < R := hw.2.2.trans_lt (ht.2.trans hr₁R)
    have hws : 0 < ‖w‖ := hs.1.trans_le hw.2.1
    rw [hwre, norm_real, Real.norm_eq_abs] at hwR hws
    rcases lt_trichotomy w.re 0 with h | h | h
    · refine .inr ?_
      have := hn (-w.re) ⟨neg_pos.2 h, by rwa [abs_of_neg h] at hwR⟩
      rwa [ofReal_neg, neg_neg, ← hwre] at this
    · exact absurd h (abs_pos.1 hws)
    · refine .inl ?_
      have := hp w.re ⟨h, by rwa [abs_of_pos h] at hwR⟩
      rwa [← hwre] at this
  have hzK : z ∈ K₀ := ⟨hz.1.2, hs.2.le, hzt.le⟩
  have hclosure : f '' K₀ ⊆ closure (f '' K₀ \ (A ∪ B)) := by
    have hd' : Dense (A ∪ B)ᶜ := interior_eq_empty_iff_dense_compl.1 hint
    have h1 : f '' K₀ ⊆ closure (f '' Ω) := by
      rintro _ ⟨w, hw, rfl⟩
      exact ((hcK w hw).mono hΩK).mem_closure_image (hdense hw)
    refine h1.trans (closure_minimal ((hd'.open_subset_closure_inter himg).trans
      (closure_mono fun y hy => ⟨image_mono hΩK hy.1, hy.2⟩)) isClosed_closure)
  have hnhds : ∀ y ∈ f '' K₀, y ∉ A ∪ B ∪ W' → f '' K₀ ∈ 𝓝 y := by
    rintro _ ⟨w, hw, rfl⟩ hfw
    exact mem_of_superset (himg.mem_nhds ⟨w, hcases w hw hfw, rfl⟩) (image_mono hΩK)
  rcases htrap _ (hK₀.image_of_continuousOn hcK).isClosed hclosure hnhds with h | ⟨G, hG', hGK⟩
  · exact h ⟨z, hzK, rfl⟩
  · refine absurd (fun y hy => ?_) (hr₁ G hG' Ω hΩr hΩo.measurableSet hr₁R)
    obtain ⟨w, hw, rfl⟩ := hGK hy
    exact ⟨w, hcases w hw (disjoint_left.1 (hG G hG').2.2 hy), rfl⟩

/-- **Removal of a corner.**  The map has a limit at the centre, a common point of the two
curves. -/
theorem exists_tendsto (hg : IsInvariantI g) (hA : IsClosed A) (hB : IsClosed B)
    (hAB : (A ∩ B).Finite) (hint : interior (A ∪ B) = ∅)
    (hloc : ∀ p : S, ∀ W ∈ 𝓝 p, ∃ U ∈ 𝓝 p, ∃ P : Set (Set S), P.Finite ∧
      (∀ s ∈ P, IsPreconnected s ∧ s ⊆ W \ (A ∪ B)) ∧ U \ (A ∪ B) ⊆ ⋃₀ P) (hR : 0 < R)
    (hc : ContinuousOn f (edgedHalfDisc R))
    (hd : ∀ z ∈ halfDisc R, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)
    (ho : ∀ z ∈ halfDisc R, ∀ N ∈ 𝓝 z, f '' N ∈ 𝓝 (f z))
    (hE : energy g (halfDisc R) f ≠ ⊤) (hp : ∀ x : ℝ, x ∈ Ioo 0 R → f x ∈ A)
    (hn : ∀ x : ℝ, x ∈ Ioo 0 R → f (-x) ∈ B) :
    ∃ a ∈ A ∩ B, Tendsto f (𝓝[edgedHalfDisc R] 0) (𝓝 a) := by
  have hnear := fun W hW hWc => exists_mapsTo_nhds (W := W) hg hA hB hAB hint hloc hR hc hd ho hE
    hp hn hW hWc
  obtain ⟨U, hU, hUd⟩ := hAB.t2_separation
  choose K hK hKc hKU using fun a => exists_mem_nhds_isClosed_subset ((hU a).2.mem_nhds (hU a).1)
  have hunion : ∀ (N : S → Set S), (∀ a, N a ∈ 𝓝 a) → (∀ a, IsClosed (N a)) →
      ∃ r ∈ Ioo 0 R, MapsTo f (edgedHalfDisc r) (⋃ a ∈ A ∩ B, N a) := fun N hN hNc =>
    hnear _ (fun a ha => mem_of_superset (hN a) (subset_biUnion_of_mem ha))
      (hAB.isClosed_biUnion fun a _ => hNc a)
  obtain ⟨r₀, hr₀, h0⟩ := hunion K hK hKc
  have hcR : ContinuousOn f (edgedHalfDisc r₀) := hc.mono (sdiff_subset_sdiff_left
    (inter_subset_inter_left _ (Metric.ball_subset_ball hr₀.2.le)))
  have hz₀ : ((r₀ / 2 : ℝ) : ℂ) ∈ edgedHalfDisc r₀ := by
    have := hr₀.1
    refine ⟨⟨mem_ball_zero_iff.2 ?_, (ofReal_im _).ge⟩, fun h => ?_⟩
    · rw [norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · rw [mem_singleton_iff, ofReal_eq_zero] at h
      linarith
  obtain ⟨a, ha, haz⟩ := mem_iUnion₂.1 (h0 hz₀)
  -- all values are near one of the points
  have hone : MapsTo f (edgedHalfDisc r₀) (U a) := by
    refine mapsTo_iff_image_subset.2 (((edgedHalfDisc_spec hr₀.1).1.image f
      hcR).subset_left_of_subset_union (v := ⋃ b ∈ (A ∩ B) \ {a}, U b) (hU a).2
      (isOpen_biUnion fun b _ => (hU b).2) ?_ ?_ ⟨_, mem_image_of_mem f hz₀, hKU a haz⟩)
    · exact disjoint_iUnion₂_right.2 fun b hb => hUd ha hb.1 fun e => hb.2 e.symm
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨b, hb, hbz⟩ := mem_iUnion₂.1 (h0 hz)
      by_cases hba : b = a
      · exact .inl (hba ▸ hKU b hbz)
      · exact .inr (mem_iUnion₂.2 ⟨b, ⟨hb, hba⟩, hKU b hbz⟩)
  refine ⟨a, ha, fun N hN => ?_⟩
  classical
  obtain ⟨N', hN', hN'c, hN'N⟩ := exists_mem_nhds_isClosed_subset hN
  obtain ⟨r, hr, h1⟩ := hunion (Function.update K a N') (fun b => by
    by_cases hb : b = a
    · subst hb; simpa using hN'
    · simpa [hb] using hK b) fun b => by
    by_cases hb : b = a
    · subst hb; simpa using hN'c
    · simpa [hb] using hKc b
  have hmin : 0 < min r r₀ := lt_min hr.1 hr₀.1
  show ∀ᶠ z in 𝓝[edgedHalfDisc R] 0, f z ∈ N
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hmin)] with z hz hzr
  have hzr' := mem_ball_zero_iff.1 hzr
  have hz1 : z ∈ edgedHalfDisc r :=
    ⟨⟨mem_ball_zero_iff.2 (hzr'.trans_le (min_le_left _ _)), hz.1.2⟩, hz.2⟩
  have hz2 : z ∈ edgedHalfDisc r₀ :=
    ⟨⟨mem_ball_zero_iff.2 (hzr'.trans_le (min_le_right _ _)), hz.1.2⟩, hz.2⟩
  obtain ⟨b, hb, hbz⟩ := mem_iUnion₂.1 (h1 hz1)
  by_cases hba : b = a
  · subst hba
    exact hN'N (by simpa using hbz)
  · rw [Function.update_of_ne hba] at hbz
    exact (disjoint_left.1 (hUd ha hb fun e => hba e.symm) (hone hz2) (hKU b hbz)).elim

end Limit

end BorderedFloer.FiniteEnergy
