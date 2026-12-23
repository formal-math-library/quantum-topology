/-
The area and the energy of the surface projection of a curve, bounded by its domain.
-/
import Canon.Lemmas.BorderedFloer.WeakCurve.LocalDegree
import Canon.Lemmas.RiemannSurface.BorderedInterior
import Canon.Lemmas.FloerAnalysis.EN.DiscCount
import Canon.FloerAnalysis.Energy
import Canon.Lemmas.FloerAnalysis.CONT.PathCoefficients

/-!
# Area and energy of curves with a given domain

The area formula bounds the area covered by a map of a plane domain into a closed surface by the
number of preimages of almost every point.  For the surface projection of a curve these numbers
are the multiplicities of its domain, and since an admissible path of structures is uniformly
tamed, the energy in every chart of the source is bounded by a constant times the largest
multiplicity.  This is the energy bound of compactness.

## Main results

* `BorderedFloer.CurveArea.exists_lintegral_areaJacobian_le`: area against preimage counts.
* `BorderedFloer.CurveArea.exists_uniform_taming`: the constant of taming of an admissible path.
* `BorderedFloer.CurveArea.exists_energy_le`: the energy bound.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal ComplexConjugate
open Set Filter MeasureTheory Complex HeegaardFloer FloerAnalysis BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.CurveArea

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- A closed curve that is smooth away from one parameter is null. -/
theorem isChartNull_range_of_punctured {γ : Circle → S}
    (hγ : ∀ q, q ≠ 1 → ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ q) : IsChartNull (range γ) := by
  have hsub : range γ ⊆ {γ 1} ∪ γ '' {q | q ≠ 1} := by
    rintro _ ⟨q, rfl⟩
    rcases eq_or_ne q 1 with rfl | hq
    · exact Or.inl rfl
    · exact Or.inr ⟨q, hq, rfl⟩
  have hmain : IsChartNull (γ '' {q | q ≠ 1}) := by
    intro c
    set δ : ℝ → S := fun t => γ (Circle.exp t) with hδ
    set A : Set ℂ := {z | z.im = 0 ∧ Circle.exp z.re ≠ 1 ∧ δ z.re ∈ (chartAt ℂ c).source} with hA
    have hf : DifferentiableOn ℝ (fun z : ℂ => chartAt ℂ c (δ z.re)) A := fun z hz => by
      have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) δ z.re :=
        ((hγ _ hz.2.1).comp z.re (contMDiff_circleExp (m := ∞) z.re)).mdifferentiableAt (by simp)
      have hm := ((mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) c).mdifferentiableAt hz.2.2).comp z.re hd
      exact ((mdifferentiableAt_iff_differentiableAt.1 hm).comp z
        Complex.reCLM.differentiableAt).differentiableWithinAt
    have hA0 : volume A = 0 :=
      measure_mono_null (fun z hz => hz.1) (by
        refine Measure.addHaar_submodule volume (LinearMap.ker Complex.imLm) fun h => ?_
        have : I ∈ LinearMap.ker Complex.imLm := h ▸ Submodule.mem_top
        simp at this)
    refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      volume hf hA0)
    rintro _ ⟨x, ⟨⟨q, hq, rfl⟩, hx⟩, rfl⟩
    obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = q := ⟨Complex.arg q, Circle.exp_arg q⟩
    exact ⟨(t : ℂ), ⟨by simp, by simpa using hq, by simpa [hδ] using hx⟩, by simp [hδ]⟩
  intro c
  exact measure_mono_null (image_mono (inter_subset_inter_left _ hsub))
    ((isChartNull_of_countable (countable_singleton _)).union hmain c)

/-- **The area is at most the count.**  On a closed surface there is a constant which, times a
bound on the numbers of preimages of almost all points, bounds the area covered by a map of a
measurable set of the plane. -/
theorem exists_lintegral_areaJacobian_le [CompactSpace S] (hg : IsInvariantI g) :
    ∃ C : ℝ≥0, ∀ (f : ℂ → S) (Ω : Set ℂ) (N : Set S) (M : ℕ), MeasurableSet Ω →
      (∀ z ∈ Ω, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) → IsChartNull N →
      (∀ a ∉ N, (Ω ∩ f ⁻¹' {a}).encard ≤ M) →
      ∫⁻ z in Ω, ENNReal.ofReal (areaJacobian g f z) ≤ M * C := by
  classical
  obtain ⟨m, c, A, B, hAB, hpart, hfin⟩ := exists_area_partition g
  set P : Fin m → ℝ≥0∞ := fun j => ∫⁻ y in chartAt ℂ (c j) '' (A j \ B j),
    ENNReal.ofReal (chartArea g (c j) y)
  have hP : ∑ j, P j ≠ ⊤ := ENNReal.sum_ne_top.2 fun j _ => (hfin j).ne
  refine ⟨(∑ j, P j).toNNReal, fun f Ω N M hΩ hd hN hcount => ?_⟩
  rw [ENNReal.coe_toNNReal hP, Finset.mul_sum]
  have hcont : ContinuousOn f Ω := fun z hz => (hd z hz).continuousAt.continuousWithinAt
  set s : Fin m → Set ℂ := fun j => Ω ∩ f ⁻¹' (A j \ B j)
  have hs : ∀ j, MeasurableSet (s j) := fun j => by
    obtain ⟨O, hO, hOe⟩ := continuousOn_iff'.1 hcont _ (hAB j).1
    obtain ⟨O', hO', hOe'⟩ := continuousOn_iff'.1 hcont _ (hAB j).2.1
    have : s j = (O ∩ Ω) \ (O' ∩ Ω) := by
      rw [← hOe, ← hOe']
      ext z
      simp [s]
      tauto
    rw [this]
    exact (hO.measurableSet.inter hΩ).diff (hO'.measurableSet.inter hΩ)
  have hcover : Ω = ⋃ j, s j := by
    ext z
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · obtain ⟨j, hj, -⟩ := hpart (f z)
      exact mem_iUnion.2 ⟨j, hz, hj⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      exact hj.1
  conv_lhs => rw [hcover]
  refine (lintegral_iUnion_le _ _).trans ?_
  rw [tsum_fintype]
  refine Finset.sum_le_sum fun j _ => ?_
  have hmem : ∀ z ∈ s j, f z ∈ (chartAt ℂ (c j)).source := fun z hz => (hAB j).2.2 hz.2.1
  have hformula := lintegral_areaJacobian_eq (g := g) hg (hs j) (fun z hz => hd z hz.1) hmem
    (σ := 1) (Or.inl rfl)
  simp only [one_mul] at hformula
  rw [hformula]
  calc _ ≤ ∫⁻ y, (chartAt ℂ (c j) '' (A j \ B j)).indicator
          (fun y => (M : ℝ≥0∞) * ENNReal.ofReal (chartArea g (c j) y)) y := by
        refine lintegral_mono_ae ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hN (c j))] with y hy
        rcases eq_empty_or_nonempty
          {z | z ∈ s j ∧ chartAt ℂ (c j) (f z) = y ∧ 0 < areaJacobian g f z} with h0 | ⟨z₀, hz₀⟩
        · simp [h0]
        · have hyimg : y ∈ chartAt ℂ (c j) '' (A j \ B j) := ⟨f z₀, hz₀.1.2, hz₀.2.1⟩
          have hyt : y ∈ (chartAt ℂ (c j)).target :=
            hz₀.2.1 ▸ (chartAt ℂ (c j)).map_source (hmem z₀ hz₀.1)
          have haN : (chartAt ℂ (c j)).symm y ∉ N := fun h =>
            hy ⟨_, ⟨h, (chartAt ℂ (c j)).map_target hyt⟩, (chartAt ℂ (c j)).right_inv hyt⟩
          rw [indicator_of_mem hyimg, indicator_of_mem hyt]
          refine mul_le_mul_left ?_ _
          have hle : {z | z ∈ s j ∧ chartAt ℂ (c j) (f z) = y ∧ 0 < areaJacobian g f z}.encard ≤
              (M : ℕ∞) := by
            refine (encard_mono ?_).trans (hcount _ haN)
            rintro z ⟨hz, he, -⟩
            exact ⟨hz.1, (by rw [← he, (chartAt ℂ (c j)).left_inv (hmem z hz)] :
              f z = (chartAt ℂ (c j)).symm y)⟩
          exact_mod_cast hle
    _ ≤ ∫⁻ y in chartAt ℂ (c j) '' (A j \ B j),
          (M : ℝ≥0∞) * ENNReal.ofReal (chartArea g (c j) y) := lintegral_indicator_le _ _
    _ = (M : ℝ≥0∞) * P j := lintegral_const_mul' _ _ (ENNReal.natCast_ne_top M)

/-- The derivative of a chart of a Riemann surface is multiplication by a non-zero number. -/
theorem exists_mfderiv_chart_eq_mul {c p : S} (hp : p ∈ (chartAt ℂ c).source) :
    ∃ τ : ℂ, τ ≠ 0 ∧ ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ c) p v : ℂ) = τ * v := by
  set e := chartAt ℂ p with he
  set φ := chartAt ℂ c with hφ
  obtain ⟨hd, hne⟩ := SymmetricProductSpace.differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) c) (mem_chart_source ℂ p) hp
  refine ⟨_, hne, fun v => ?_⟩
  have hT : HasFDerivAt (φ ∘ e.symm)
      ((ContinuousLinearMap.mul ℝ ℂ) (deriv (φ ∘ e.symm) (e p))) (e p) := by
    convert! hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ using 1
    ext a; simp [he, hφ, mul_comm]
  have hm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p :=
    (mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) c).mdifferentiableAt hp
  have hB : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ p : ℂ →L[ℝ] ℂ) =
      (ContinuousLinearMap.mul ℝ ℂ) (deriv (φ ∘ e.symm) (e p)) := by
    rw [hm.mfderiv]
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend_coe,
      modelWithCornersSelf_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_apply,
      Function.id_comp, Function.comp_id, Set.range_id, fderivWithin_univ]
    exact hT.fderiv
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hB

/-- **Uniform taming.**  A smooth path of almost complex structures of a closed Riemann surface
inducing its orientation has one constant with `|v|² + |J v|² ≤ C ⟨i v, J v⟩`. -/
theorem exists_uniform_taming [CompactSpace S]
    {J : ℝ → ∀ a : S, TangentSpace 𝓘(ℝ, ℂ) a →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) a}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, ℂ) J)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (a : S) (v : ℂ), v ≠ 0 →
      let w : ℂ := J t a v
      0 < (conj v * w).im) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ (a : S) (v : ℂ),
      let w : ℂ := J t a v
      0 ≤ (conj v * w).im ∧ normSq v + normSq w ≤ C * (conj v * w).im := by
  classical
  choose r hr hball using fun c : S => Metric.nhds_basis_closedBall.mem_iff.1
    ((chartAt ℂ c).open_target.mem_nhds (mem_chart_target ℂ c))
  have hcover : ∀ c : S, (chartAt ℂ c).source ∩
      chartAt ℂ c ⁻¹' Metric.ball (chartAt ℂ c c) (r c) ∈ 𝓝 c := fun c =>
    ((chartAt ℂ c).isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      ⟨mem_chart_source ℂ c, Metric.mem_ball_self (hr c)⟩
  have hbound : ∀ c : S, ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ a ∈ (chartAt ℂ c).source ∩ chartAt ℂ c ⁻¹' Metric.ball (chartAt ℂ c c) (r c), ∀ v : ℂ,
      let w : ℂ := J t a v
      normSq v + normSq w ≤ C * (conj v * w).im := by
    intro c
    set φ := chartAt ℂ c
    have hφ : ⇑(extChartAt 𝓘(ℝ, ℂ) c) = ⇑φ := by simp [φ]
    set K := Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (φ c) (r c)
    have hKt : K ⊆ Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, ℂ) c).target := by
      rw [show (extChartAt 𝓘(ℝ, ℂ) c).target = φ.target by simp [φ]]
      exact prod_mono le_rfl (hball c)
    have hA : ContinuousOn (PathCoefficients.coefficients J c) K :=
      ((PathCoefficients.contDiffOn_coefficients hJ.2 c).continuousOn).mono hKt
    have hconj : ∀ t, ∀ a ∈ φ.source, ∃ τ : ℂ, τ ≠ 0 ∧ ∀ v : ℂ,
        PathCoefficients.coefficients J c (t, φ a) (τ * v) = τ * (show ℂ from J t a v) := by
      intro t a ha
      obtain ⟨τ, hτ, hD⟩ := exists_mfderiv_chart_eq_mul ha
      refine ⟨τ, hτ, fun v => ?_⟩
      have ha' : a ∈ (extChartAt 𝓘(ℝ, ℂ) c).source := by rwa [extChartAt_source]
      have e1 : (extChartAt 𝓘(ℝ, ℂ) c).symm (φ a) = a :=
        hφ ▸ (extChartAt 𝓘(ℝ, ℂ) c).left_inv ha'
      have : IsManifold 𝓘(ℝ, ℂ) 1 S := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
      have hB := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℝ, ℂ)) ha'
      rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at hB
      have hBv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) c).symm (φ a) (τ * v) = v := by
        rw [← hD v, ← hφ]
        exact ContinuousLinearMap.ext_iff.1 hB v
      have key : ∀ b : S, b = a →
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) c) b (J t b v) =
            τ * (show ℂ from J t a v) := by
        rintro b rfl
        rw [hφ]
        exact hD _
      show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) c) _
        (J t _ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) c).symm (φ a) (τ * v))) = _
      rw [hBv]
      exact key _ e1
    have hscale : ∀ τ v w : ℂ,
        (conj (τ * v) * (τ * w)).im = normSq τ * (conj v * w).im := fun τ v w => by
      simp [Complex.mul_im, Complex.mul_re, normSq_apply]
      ring
    have hposK : ∀ p ∈ K, ∀ w : ℂ, w ≠ 0 →
        0 < (conj w * PathCoefficients.coefficients J c p w).im := by
      rintro ⟨t, y⟩ ⟨ht, hy⟩ w hw
      have hy' : y ∈ φ.target := hball c hy
      obtain ⟨τ, hτ, hτe⟩ := hconj t (φ.symm y) (φ.map_target hy')
      rw [φ.right_inv hy'] at hτe
      have e : τ * (w / τ) = w := by field_simp
      rw [← e, hτe, hscale]
      exact mul_pos (normSq_pos.2 hτ) (hpos t ht _ _ (div_ne_zero hw hτ))
    have hKc : IsCompact (K ×ˢ Metric.sphere (0 : ℂ) 1) :=
      (isCompact_Icc.prod (isCompact_closedBall _ _)).prod (isCompact_sphere _ _)
    have hev : ContinuousOn (fun q : (ℝ × ℂ) × ℂ => PathCoefficients.coefficients J c q.1 q.2)
        (K ×ˢ Metric.sphere (0 : ℂ) 1) :=
      (hA.comp continuousOn_fst fun q hq => hq.1).clm_apply continuousOn_snd
    obtain ⟨C, hC⟩ := hKc.bddAbove_image (f := fun q : (ℝ × ℂ) × ℂ =>
        (normSq q.2 + normSq (PathCoefficients.coefficients J c q.1 q.2)) /
          (conj q.2 * PathCoefficients.coefficients J c q.1 q.2).im)
      (ContinuousOn.div (((Complex.continuous_normSq.comp_continuousOn continuousOn_snd)).add
          (Complex.continuous_normSq.comp_continuousOn hev))
        (Complex.continuous_im.comp_continuousOn
          ((Complex.continuous_conj.comp_continuousOn continuousOn_snd).mul hev))
        fun q hq => (hposK q.1 hq.1 q.2 fun h => by simpa [h] using hq.2).ne')
    refine ⟨|C| + 1, by positivity, fun t ht a ha v => ?_⟩
    intro w
    rcases eq_or_ne v 0 with hv | hv
    · have : w = 0 := by
        subst hv
        exact map_zero (J t a)
      simp [hv, this]
    obtain ⟨τ, hτ, hτe⟩ := hconj t a ha.1
    set L := ‖τ * v‖
    have hL : 0 < L := norm_pos_iff.2 (mul_ne_zero hτ hv)
    set z : ℂ := ((L⁻¹ : ℝ) : ℂ) * (τ * v) with hz
    have hz1 : z ∈ Metric.sphere (0 : ℂ) 1 := by
      have : ‖z‖ = L⁻¹ * L := by
        rw [hz, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hL)]
      rw [mem_sphere_zero_iff_norm, this, inv_mul_cancel₀ hL.ne']
    have hK1 : ((t, φ a) : ℝ × ℂ) ∈ K := ⟨ht, Metric.ball_subset_closedBall ha.2⟩
    have h1 := hC (mem_image_of_mem _ (mk_mem_prod hK1 hz1))
    have hτz : PathCoefficients.coefficients J c (t, φ a) z = ((L⁻¹ : ℝ) : ℂ) * (τ * w) := by
      rw [hz, ← Complex.real_smul, map_smul, hτe, Complex.real_smul]
    have hdenpos : 0 < (conj v * w).im := hpos t ht a v hv
    rw [hτz, hz] at h1
    simp only [map_mul, normSq_ofReal] at h1
    have h2 : (normSq v + normSq w) / (conj v * w).im ≤ C := by
      refine le_trans (le_of_eq ?_) h1
      have h3 : (conj ((L⁻¹ : ℝ) : ℂ) * (conj τ * conj v) * (((L⁻¹ : ℝ) : ℂ) * (τ * w))).im =
          normSq ((L⁻¹ : ℝ) : ℂ) * (normSq τ * (conj v * w).im) := by
        simp [Complex.mul_im, Complex.mul_re, normSq_apply]
        ring
      rw [h3, normSq_ofReal, ← mul_assoc]
      have hnτ : normSq τ ≠ 0 := (normSq_pos.2 hτ).ne'
      field_simp
    rw [div_le_iff₀ hdenpos] at h2
    nlinarith [h2, le_abs_self C]
  choose C hC0 hC using hbound
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover _ fun c _ => hcover c
  have hsum : 0 ≤ ∑ c ∈ T, C c := Finset.sum_nonneg fun c _ => (hC0 c).le
  refine ⟨∑ c ∈ T, C c + 1, by linarith, fun t ht a v => ?_⟩
  intro w
  obtain ⟨c, hc, hac⟩ := mem_iUnion₂.1 (hT (mem_univ a))
  have h0 : 0 ≤ (conj v * w).im := by
    rcases eq_or_ne v 0 with hv | hv
    · simp [hv]
    · exact (hpos t ht a v hv).le
  refine ⟨h0, (hC c t ht a hac v).trans (mul_le_mul_of_nonneg_right ?_ h0)⟩
  linarith [Finset.single_le_sum (fun i _ => (hC0 i).le) hc]

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The curves of a bordered diagram are null. -/
theorem isChartNull_curves (H : AnalyticBorderedDiagram Z) :
    IsChartNull (H.alphaSet ∪ H.betaSet) :=
  (((isChartNull_of_countable (countable_singleton _)).union
    (isChartNull_iUnion fun i => isChartNull_range (H.circle_spec.2.1 i).1.contMDiff)).union
    (isChartNull_iUnion fun i => isChartNull_range_of_punctured fun q hq =>
      ((H.arc_spec.1 i).2.2.1 q hq).1)).union
    (isChartNull_iUnion fun j => isChartNull_range (H.circle_spec.1 j).1.contMDiff)

/-- **The energy bound.**  For an admissible path of structures there is a constant which, times
the largest multiplicity of the domain of a curve, bounds the energy of its surface projection in
each chart of the source. -/
theorem exists_energy_le (H : AnalyticBorderedDiagram Z)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : H.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : IsInvariantI g) {V : Set H.Surface} {J : H.StructureFamily}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    ∃ C : ℝ≥0, ∀ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X)
      (Pm Pp E : Set X) (u : X → H.Surface) (v : X → ℂ) (n : H.Surface → ℤ) (M : ℕ),
      IsWeakCurve H J Pm Pp E u v → H.IsDomain u n →
      (∀ a ∉ H.alphaSet ∪ H.betaSet, n a ≤ M) →
      ∀ e ∈ atlas (EuclideanHalfSpace 2) X,
        energy g (insideTarget e) (u ∘ insideParam e) ≤ C * M := by
  obtain ⟨A, hA⟩ := exists_lintegral_areaJacobian_le (g := g) hg
  obtain ⟨T, hT0, hT⟩ := exists_uniform_taming hJ.1 fun t ht a v hv => (hJ.2 t ht).1 a v hv
  refine ⟨2⁻¹ * T.toNNReal * A, fun X _ _ Pm Pp E u v n M h hn hM e he => ?_⟩
  have := h.source.1
  have := h.source.2
  obtain ⟨hsm, -, heq⟩ := h.holomorphic e he
  set f := u ∘ insideParam e
  set Ω := insideTarget e
  have hΩ : IsOpen Ω := isOpen_insideTarget e
  have hd : ∀ z ∈ Ω, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z := fun z hz =>
    ((hsm z hz).contMDiffAt (hΩ.mem_nhds hz)).mdifferentiableAt (by simp)
  obtain ⟨B, hB, hBn⟩ := hn.2
  have hcount : ∀ a ∉ H.alphaSet ∪ H.betaSet ∪ B, (Ω ∩ f ⁻¹' {a}).encard ≤ M := by
    intro a ha
    have hac : a ∉ H.alphaSet ∪ H.betaSet := fun h' => ha (Or.inl h')
    have hfin := h.finite_fibre hJ hac
    calc (Ω ∩ f ⁻¹' {a}).encard ≤ (u ⁻¹' {a}).encard :=
          encard_le_encard_of_injOn (f := insideParam e) (fun z hz => hz.2) fun z hz w hw hzw => by
            rw [← toComplex_insideParam hz.1, ← toComplex_insideParam hw.1, hzw]
      _ = (u ⁻¹' {a}).ncard := (hfin.cast_ncard_eq).symm
      _ ≤ M := by
        have : ((u ⁻¹' {a}).ncard : ℤ) ≤ M := hBn a ha ▸ hM a hac
        exact_mod_cast this
  have harea := hA f Ω _ M hΩ.measurableSet hd
    ((isChartNull_curves H).union (isChartNull_of_countable hB)) hcount
  have hle : ∀ z ∈ Ω, ENNReal.ofReal
      (g.inner (f z) (derivAt f z 1) (derivAt f z 1) + g.inner (f z) (derivAt f z I) (derivAt f z I))
        ≤ (T.toNNReal : ℝ≥0∞) * ENNReal.ofReal (areaJacobian g f z) := by
    intro z hz
    have hs : ((v ∘ insideParam e) z).re ∈ Icc (0 : ℝ) 1 :=
      h.strip _ fun hp => (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
        (insideParam_mem_interior he hz) (h.punctures.2.1 (Or.inl hp))
    have hI : (derivAt f z I : ℂ) =
        (J ((v ∘ insideParam e) z).re (f z) (derivAt f z (1 : ℂ)) : ℂ) := heq z hz
    obtain ⟨-, h2⟩ := hT _ hs (f z) (derivAt f z 1)
    replace h2 : normSq (derivAt f z 1) + normSq (derivAt f z I) ≤
        T * (conj (derivAt f z 1) * derivAt f z I).im := by rw [hI]; exact h2
    show ENNReal.ofReal (metricAt g (f z) _ _ + metricAt g (f z) _ _) ≤ _
    rw [inner_self_eq hg (f z) (derivAt f z 1), inner_self_eq hg (f z) (derivAt f z I),
      areaJacobian, inner_I_mul_eq hg, ← mul_add,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      Real.coe_toNNReal _ hT0.le, mul_left_comm T]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h2 (inner_one_pos (f z)).le)
  rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
  refine le_trans (mul_le_mul_right ((setLIntegral_mono' hΩ.measurableSet hle).trans
    (le_of_eq (lintegral_const_mul' _ _ ENNReal.coe_ne_top))) _) ?_
  rw [mul_assoc (2⁻¹ : ℝ≥0∞), mul_assoc (2⁻¹ : ℝ≥0∞), mul_assoc, mul_comm (A : ℝ≥0∞)]
  exact mul_le_mul_right (mul_le_mul_right harea _) _

end BorderedFloer.CurveArea

end
