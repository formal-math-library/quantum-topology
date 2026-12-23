/-
The density of a curve over the strip: the derivatives of its sheets, with bounded square integral.
-/
import Canon.Lemmas.BorderedFloer.CurveArea
import Canon.Lemmas.BorderedFloer.CurveLocalDegree
import Canon.Lemmas.RiemannSurface.StripSheets

/-!
# The density of a curve over the strip

Over the regular values of the projection to the strip a curve consists of sheets, on which its
surface projection satisfies the equation in the coordinate of the strip.  For a map `e` of the
surface to a normed space there is therefore a density on the strip which bounds the derivative
of every sheet and whose square has integral at most a constant times the largest multiplicity of
the domain: the short arcs of compactness are taken for this density.

## Main results

* `BorderedFloer.Strips.exists_norm_mfderiv_sq_le`: a map of the surface against the metric.
* `BorderedFloer.Strips.exists_density`: the density.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal ComplexConjugate
open Set Filter MeasureTheory Complex HeegaardFloer FloerAnalysis BorderedRiemannSurface
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

namespace BorderedFloer.Strips

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]

/-- The derivative of a smooth map of a closed surface is bounded by the metric. -/
theorem exists_norm_mfderiv_sq_le
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    {e : S → G} (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, G) 1 e) :
    ∃ C : ℝ≥0, ∀ (p : S) (v : ℂ),
      ‖(show G from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, G) e p v)‖ ^ 2 ≤ C * metricAt g p v v := by
  choose r hr hball using fun c : S => Metric.nhds_basis_closedBall.mem_iff.1
    ((chartAt ℂ c).open_target.mem_nhds (mem_chart_target ℂ c))
  have hcover : ∀ c : S, (chartAt ℂ c).source ∩
      chartAt ℂ c ⁻¹' Metric.ball (chartAt ℂ c c) (r c) ∈ 𝓝 c := fun c =>
    ((chartAt ℂ c).isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      ⟨mem_chart_source ℂ c, Metric.mem_ball_self (hr c)⟩
  have hbound : ∀ c : S, ∃ C : ℝ≥0,
      ∀ a ∈ (chartAt ℂ c).source ∩ chartAt ℂ c ⁻¹' Metric.ball (chartAt ℂ c c) (r c), ∀ v : ℂ,
        ‖(show G from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, G) e a v)‖ ^ 2 ≤ C * metricAt g a v v := by
    intro c
    set φ := chartAt ℂ c
    set F := fun y : ℂ => e (φ.symm y)
    set m := chartMetric g.inner φ
    set K := Metric.closedBall (φ c) (r c)
    have hK : K ⊆ φ.target := hball c
    have hF : ContDiffOn ℝ 1 F φ.target := contMDiffOn_iff_contDiffOn.1
      (he.comp_contMDiffOn ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞)).of_le (by simp)))
    have hF' : ContinuousOn (fderiv ℝ F) φ.target :=
      hF.continuousOn_fderiv_of_isOpen φ.open_target le_rfl
    have hm : ContinuousOn m φ.target :=
      (Riemannian.contDiffOn_chartMetric g (chart_mem_atlas ℂ c)).continuousOn
    have hpos := (Riemannian.isMetricOn_chartMetric g (chart_mem_atlas ℂ c)).pos
    have hKc : IsCompact (K ×ˢ Metric.sphere (0 : ℂ) 1) :=
      (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
    obtain ⟨C, hC⟩ := hKc.bddAbove_image
      (f := fun q : ℂ × ℂ => ‖fderiv ℝ F q.1 q.2‖ ^ 2 / m q.1 q.2 q.2)
      (ContinuousOn.div
        ((((hF'.mono hK).comp continuousOn_fst fun q hq => hq.1).clm_apply
          continuousOn_snd).norm.pow 2)
        ((((hm.mono hK).comp continuousOn_fst fun q hq => hq.1).clm_apply
          continuousOn_snd).clm_apply continuousOn_snd)
        fun q hq => (hpos q.1 (hK hq.1) q.2 fun h => by simpa [h] using hq.2).ne')
    refine ⟨⟨|C|, abs_nonneg C⟩, fun a ha v => ?_⟩
    have haK : φ a ∈ K := Metric.ball_subset_closedBall ha.2
    obtain ⟨τ, hτ, hD⟩ := CurveArea.exists_mfderiv_chart_eq_mul ha.1
    -- the derivative read in the chart
    have hchain : (show G from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, G) e a v) = fderiv ℝ F (φ a) (τ * v) := by
      have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ a :=
        (mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) c).mdifferentiableAt ha.1
      have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, G) F (φ a) :=
        mdifferentiableAt_iff_differentiableAt.2
        ((hF.differentiableOn one_ne_zero).differentiableAt (φ.open_target.mem_nhds (hK haK)))
      have h3 : e =ᶠ[𝓝 a] F ∘ φ := by
        filter_upwards [φ.open_source.mem_nhds ha.1] with b hb
        exact congrArg e (φ.left_inv hb).symm
      rw [h3.mfderiv_eq, mfderiv_comp a h2 h1, mfderiv_eq_fderiv]
      exact congrArg (fderiv ℝ F (φ a)) (hD v)
    have hmet : m (φ a) (τ * v) (τ * v) = metricAt g a v v := by
      rw [← hD v]
      exact Riemannian.chartMetric_apply_mfderiv g (chart_mem_atlas ℂ c) ha.1 v v
    rw [hchain, ← hmet]
    rcases eq_or_ne (τ * v) 0 with h0 | h0
    · simp [h0]
    · set w := τ * v
      have hL : 0 < ‖w‖ := norm_pos_iff.2 h0
      have hz : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hL.ne']
      have h1 := hC (mem_image_of_mem _ (mk_mem_prod haK hz))
      simp only [map_smul, smul_apply, smul_eq_mul, norm_smul, norm_inv, norm_norm] at h1
      have hm0 := hpos _ (hK haK) w h0
      have h2 : ‖fderiv ℝ F (φ a) w‖ ^ 2 / m (φ a) w w ≤ C := by
        refine le_trans (le_of_eq ?_) h1
        field_simp
      rw [div_le_iff₀ hm0] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hm0.le)
  choose C hC using hbound
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover _ fun c _ => hcover c
  refine ⟨∑ c ∈ T, C c, fun p v => ?_⟩
  obtain ⟨c, hc, hpc⟩ := mem_iUnion₂.1 (hT (mem_univ p))
  refine (hC c p hpc v).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact_mod_cast Finset.single_le_sum (fun i _ => zero_le) hc
  · rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (g.pos p v hv).le

end Surface

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : H.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
  {V : Set H.Surface} {J : H.StructureFamily} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

/-- A sheet of a curve satisfies the equation in the coordinate of the strip. -/
theorem sheet_equation (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v)
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)} (he : e ∈ atlas (EuclideanHalfSpace 2) X)
    {φ : ℂ → ℂ} {z : ℂ} (hz : φ z ∈ insideTarget e) (hφ : DifferentiableAt ℂ φ z) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun a => u (insideParam e (φ a))) z ∧
      (derivAt (fun a => u (insideParam e (φ a))) z I : ℂ) =
        J (v (insideParam e (φ z))).re (u (insideParam e (φ z)))
          (derivAt (fun a => u (insideParam e (φ a))) z (1 : ℂ)) := by
  have := h.source.2
  obtain ⟨hsm, -, heq⟩ := h.holomorphic e he
  set U := u ∘ insideParam e
  set c := deriv φ z
  have hU : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U (φ z) :=
    ((hsm _ hz).contMDiffAt ((isOpen_insideTarget e).mem_nhds hz)).mdifferentiableAt (by simp)
  have hφd : HasFDerivAt φ ((ContinuousLinearMap.mul ℝ ℂ) c) z := by
    convert! hφ.hasDerivAt.hasFDerivAt.restrictScalars ℝ using 1
    ext a; simp [c, mul_comm]
  have hφm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z :=
    mdifferentiableAt_iff_differentiableAt.2 hφd.differentiableAt
  refine ⟨hU.comp z hφm, ?_⟩
  set dU : ℂ →L[ℝ] ℂ := derivAt U (φ z)
  have hcomp : ∀ a : ℂ, (derivAt (fun b => U (φ b)) z a : ℂ) = dU (c * a) := fun a => by
    show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (U ∘ φ) z a : ℂ) = _
    rw [mfderiv_comp z hU hφm, mfderiv_eq_fderiv, hφd.fderiv]
    rfl
  set s := (v (insideParam e (φ z))).re
  set a₀ := u (insideParam e (φ z))
  set L : ℂ →L[ℝ] ℂ := J s a₀
  have hI : dU I = L (dU 1) := (heq _ hz).1
  have hLL : L (L (dU 1)) = -dU 1 := hJ.1.1 s
    (h.strip _ fun hp => h.notMem_of_mem_interior (insideParam_mem_interior he hz) (Or.inl hp)) a₀ _
  have hlin : ∀ a : ℂ, dU a = a.re • dU 1 + a.im • dU I := fun a => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  show (derivAt (fun b => U (φ b)) z I : ℂ) = L (derivAt (fun b => U (φ b)) z (1 : ℂ))
  rw [hcomp, hcomp, mul_one, hlin (c * I), hlin c, map_add, map_smul, map_smul, hI, hLL]
  simp only [mul_re, mul_im, I_re, I_im, mul_zero, mul_one, zero_sub, add_zero, neg_smul, smul_neg]
  abel

/-- **The density.** For an admissible path of structures and a smooth map of the surface to a
normed space there is a constant such that every curve with multiplicities at most `M` has off
finitely many values a density on the strip which bounds the derivatives of all sheets and whose
square has integral at most the constant times `M`. -/
theorem exists_density [CompleteSpace G] (hg : IsInvariantI g)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {e : H.Surface → G}
    (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, G) 1 e) :
    ∃ C : ℝ≥0, ∀ (x y : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (X : Type)
      (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X) (Pm Pp E : Set X)
      (u : X → H.Surface) (v : X → ℂ) (n : H.Surface → ℤ) (M : ℕ),
      H.IsEmbeddedCurve J x y ρs Pm Pp E u v → H.IsDomain u n →
      (∀ a ∉ H.alphaSet ∪ H.betaSet, n a ≤ M) →
      ∃ (B : Set ℂ) (ρ : ℂ → ℝ≥0∞), B.Finite ∧ Measurable ρ ∧
        ∫⁻ z in {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1}, ρ z ^ 2 ≤ C * M ∧
        ∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → w ∉ B → ∃ r > 0, ∃ τ : Fin H.genus → ℂ → X,
          (∀ j, ∀ z ∈ Metric.ball w r, τ j z ∈ (𝓡∂ 2).interior X ∧ v (τ j z) = z ∧
            DifferentiableAt ℝ (fun a => e (u (τ j a))) z ∧
            ‖fderiv ℝ (fun a => e (u (τ j a))) z‖ₑ ≤ ρ z) ∧
          ∀ z ∈ Metric.ball w r, ∀ q ∉ Pm ∪ Pp, v q = z → ∃ j, q = τ j z := by
  obtain ⟨A, hA⟩ := CurveArea.exists_lintegral_areaJacobian_le (g := g) hg
  obtain ⟨T, hT0, hT⟩ := CurveArea.exists_uniform_taming hJ.1 fun t ht a v hv =>
    (hJ.2 t ht).1 a v hv
  obtain ⟨D, hD⟩ := exists_norm_mfderiv_sq_le g he
  refine ⟨H.genus * (2 * D * T.toNNReal * A),
    fun x y ρs X _ _ Pm Pp E u v n M h hn hM => ?_⟩
  have := h.source.1
  have := h.source.2
  have hv := CurveProjection.isStripMap h
  obtain ⟨B, hB, hsheet⟩ := hv.exists_sheets
  rw [(CurveProjection.ncard_punctures h).1] at hsheet
  set S₀ := {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1}
  have hS₀ : IsOpen S₀ := isOpen_Ioo.preimage Complex.continuous_re
  set O := S₀ \ B
  choose r hr ch φ hsys using fun c : O => hsheet c c.2.1 c.2.2
  -- countably many discs of sheets cover
  obtain ⟨t, htc, hcover⟩ : ∃ t : Set O, t.Countable ∧ O ⊆ ⋃ c ∈ t, Metric.ball (c : ℂ) (r c) := by
    obtain ⟨T', hT'c, hT'⟩ := TopologicalSpace.isOpen_iUnion_countable
      (fun c : O => Metric.ball (c : ℂ) (r c)) fun c => Metric.isOpen_ball
    exact ⟨T', hT'c, fun w hw => hT'.symm.subset
      (mem_iUnion.2 ⟨⟨w, hw⟩, Metric.mem_ball_self (hr ⟨w, hw⟩)⟩)⟩
  set σ : O → Fin H.genus → ℂ → X := fun c j z => insideParam (ch c j) (φ c j z)
  set f : O → Fin H.genus → ℂ → G := fun c j z => e (u (σ c j z))
  set F : O → ℂ → ℝ≥0∞ := fun c z => ∑ j, ‖fderiv ℝ (f c j) z‖ₑ ^ 2
  set ρ : ℂ → ℝ≥0∞ := fun z => ⨆ c ∈ t, (Metric.ball (c : ℂ) (r c)).indicator
    (fun z => F c z ^ (1 / 2 : ℝ)) z
  have hσint : ∀ c ∈ t, ∀ j, ∀ z ∈ Metric.ball (c : ℂ) (r c), σ c j z ∈ (𝓡∂ 2).interior X :=
    fun c hc j z hz => insideParam_mem_interior ((hsys c).chart j)
      ((hsys c).mem_insideTarget j z hz)
  have hσd : ∀ c ∈ t, ∀ j, ∀ z ∈ Metric.ball (c : ℂ) (r c), ContinuousAt (σ c j) z ∧
      MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun a => u (σ c j a)) z ∧
      (derivAt (fun a => u (σ c j a)) z I : ℂ) =
        J z.re (u (σ c j z)) (derivAt (fun a => u (σ c j a)) z (1 : ℂ)) := by
    intro c hc j z hz
    have hs := hsys c
    have hφ := (hs.differentiableOn j).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    obtain ⟨h1, h2⟩ := sheet_equation hJ h (hs.chart j) (hs.mem_insideTarget j z hz) hφ
    refine ⟨(continuousAt_insideParam (hs.mem_insideTarget j z hz).2).comp hφ.continuousAt, h1, ?_⟩
    rw [hs.section_eq j z hz] at h2
    exact h2
  -- two systems agree near a common point up to the order
  have hmatch : ∀ c ∈ t, ∀ c' ∈ t, ∀ z ∈ Metric.ball (c : ℂ) (r c) ∩ Metric.ball (c' : ℂ) (r c'),
      ∃ π : Fin H.genus → Fin H.genus, Function.Injective π ∧
        ∀ j, σ c j =ᶠ[𝓝 z] σ c' (π j) := by
    rintro c hc c' hc' z ⟨hz, hz'⟩
    have hs := hsys c
    have hs' := hsys c'
    obtain ⟨W, hW, hWd, hWm⟩ := hs.separated
    obtain ⟨W', hW', hWd', hWm'⟩ := hs'.separated
    have hfib : ∀ a ∈ Metric.ball (c : ℂ) (r c) ∩ Metric.ball (c' : ℂ) (r c'), ∀ j, ∃ i,
      σ c j a = σ c' i a :=
      fun a ha j => hs'.fibre a ha.2 _ (fun hp => h.notMem_of_mem_interior (hσint c hc j a ha.1)
        (.inl hp)) (hs.section_eq j a ha.1)
    choose π hπ using hfib z ⟨hz, hz'⟩
    refine ⟨π, fun i j hij => ?_, fun j => ?_⟩
    · by_contra hne
      exact disjoint_left.1 (hWd hne) (hWm i z hz) (by
        show σ c i z ∈ W j
        rw [hπ i, hij, ← hπ j]
        exact hWm j z hz)
    · have hev : ∀ᶠ a in 𝓝 z, σ c j a ∈ W' (π j) :=
        (hσd c hc j z hz).1.eventually_mem ((hW' _).mem_nhds (by rw [hπ j]; exact hWm' _ z hz'))
      filter_upwards [hev, (Metric.isOpen_ball.inter Metric.isOpen_ball).mem_nhds
        ⟨hz, hz'⟩] with a ha hab
      obtain ⟨i, hi⟩ := hfib a hab j
      by_cases hip : i = π j
      · rw [hi, hip]
      · exact (disjoint_left.1 (hWd' hip) (hi ▸ hWm' i a hab.2) ha).elim
  have hFeq : ∀ c ∈ t, ∀ c' ∈ t, ∀ z ∈ Metric.ball (c : ℂ) (r c) ∩ Metric.ball (c' : ℂ) (r c'),
    F c z = F c' z := by
    intro c hc c' hc' z hz
    obtain ⟨π, hπ, heq⟩ := hmatch c hc c' hc' z hz
    refine Fintype.sum_bijective π (Finite.injective_iff_bijective.1 hπ) _ _ fun j => ?_
    have hev : f c j =ᶠ[𝓝 z] f c' (π j) := (heq j).fun_comp fun a => e (u a)
    rw [hev.fderiv_eq]
  have hfd : ∀ c ∈ t, ∀ j, ∀ z ∈ Metric.ball (c : ℂ) (r c), DifferentiableAt ℝ (f c j) z :=
    fun c hc j z hz => mdifferentiableAt_iff_differentiableAt.1
      (((he _).mdifferentiableAt one_ne_zero).comp z (hσd c hc j z hz).2.1)
  have hρ : ∀ c ∈ t, ∀ j, ∀ z ∈ Metric.ball (c : ℂ) (r c), ‖fderiv ℝ (f c j) z‖ₑ ≤ ρ z := by
    intro c hc j z hz
    refine le_trans ?_ (le_iSup₂ (f := fun (c' : O) (_ : c' ∈ t) =>
      (Metric.ball (c' : ℂ) (r c')).indicator
      (fun z => F c' z ^ (1 / 2 : ℝ)) z) c hc)
    rw [indicator_of_mem hz, ← ENNReal.rpow_le_rpow_iff (z := (2 : ℝ)) two_pos, ← ENNReal.rpow_mul]
    norm_num
    exact Finset.single_le_sum (f := fun i => ‖fderiv ℝ (f c i) z‖ₑ ^ 2) (fun i _ => zero_le)
      (Finset.mem_univ j)
  refine ⟨B, ρ, hB, ?_, ?_, fun w hw hwB => ?_⟩
  · refine Measurable.biSup t htc fun c hc => ?_
    refine Measurable.indicator ?_ Metric.isOpen_ball.measurableSet
    refine (Finset.measurable_sum _ fun j _ => ?_).pow_const _
    exact ((measurable_fderiv ℝ (f c j)).enorm).pow_const 2
  swap
  · obtain ⟨c, hc, hwc⟩ := mem_iUnion₂.1 (hcover ⟨hw, hwB⟩)
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball w hwc
    exact ⟨δ, hδ, σ c, fun j z hz => ⟨hσint c hc j z (hsub hz),
      (hsys c).section_eq j z (hsub hz), hfd c hc j z (hsub hz), hρ c hc j z (hsub hz)⟩,
      fun z hz => (hsys c).fibre z (hsub hz)⟩
  rcases t.eq_empty_or_nonempty with ht | ht
  · simp [ρ, ht]
  obtain ⟨c, rfl⟩ := htc.exists_eq_range ht
  set P : ℕ → Set ℂ := fun i => Metric.ball ((c i : O) : ℂ) (r (c i)) \
    ⋃ m ∈ Finset.range i, Metric.closedBall ((c m : O) : ℂ) (r (c m))
  have hPo : ∀ i, IsOpen (P i) := fun i =>
    Metric.isOpen_ball.sdiff (isClosed_biUnion_finset fun m _ => Metric.isClosed_closedBall)
  have hPd : ∀ i m, ∀ z ∈ P i, z ∈ P m → i = m := by
    intro i m z hi hm
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact hm.2 (mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hlt, Metric.ball_subset_closedBall hi.1⟩)
    · exact hi.2 (mem_iUnion₂.2 ⟨m, Finset.mem_range.2 hlt, Metric.ball_subset_closedBall hm.1⟩)
  set N : Set ℂ := B ∪ ⋃ i, Metric.sphere ((c i : O) : ℂ) (r (c i))
  have hN : volume N = 0 := measure_union_null (hB.measure_zero _)
    (measure_iUnion_null fun i => Measure.addHaar_sphere _ _ _)
  have hsub : S₀ ⊆ N ∪ ⋃ i, P i := by
    intro z hz
    by_cases hzN : z ∈ N
    · exact .inl hzN
    have hzc : ∃ i, z ∈ Metric.closedBall ((c i : O) : ℂ) (r (c i)) := by
      obtain ⟨_, ⟨i, rfl⟩, hzi⟩ := mem_iUnion₂.1 (hcover ⟨hz, fun h' => hzN (.inl h')⟩)
      exact ⟨i, Metric.ball_subset_closedBall hzi⟩
    classical
    refine .inr (mem_iUnion.2 ⟨Nat.find hzc, ?_, fun h' => ?_⟩)
    · rcases (Metric.mem_closedBall.1 (Nat.find_spec hzc)).lt_or_eq with h' | h'
      · exact h'
      · exact (hzN (.inr (mem_iUnion.2 ⟨_, h'⟩))).elim
    · obtain ⟨m, hm, hzm⟩ := mem_iUnion₂.1 h'
      exact Nat.find_min hzc (Finset.mem_range.1 hm) hzm
  set Ω := ⋃ i, P i
  classical
  set idx : ℂ → ℕ := fun z => if hz : ∃ i, z ∈ P i then hz.choose else 0
  have hidx : ∀ i, ∀ z ∈ P i, idx z = i := fun i z hz => by
    have h' : ∃ i, z ∈ P i := ⟨i, hz⟩
    simp only [idx, dif_pos h']
    exact hPd _ _ z h'.choose_spec hz
  set fj : Fin H.genus → ℂ → H.Surface := fun j z => u (σ (c (idx z)) j z)
  have hnear : ∀ j i, ∀ z ∈ P i, fj j =ᶠ[𝓝 z] fun a => u (σ (c i) j a) := fun j i z hz => by
    filter_upwards [(hPo i).mem_nhds hz] with a ha
    simp [fj, hidx i a ha]
  obtain ⟨B', hB', hBn⟩ := hn.2
  have harea : ∀ j, ∫⁻ z in Ω, ENNReal.ofReal (areaJacobian g (fj j) z) ≤ M * A := by
    intro j
    refine hA (fj j) Ω _ M (isOpen_iUnion hPo).measurableSet (fun z hz => ?_)
      ((CurveArea.isChartNull_curves H).union (isChartNull_of_countable hB')) fun a ha => ?_
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      exact (hσd _ (mem_range_self i) j z hi.1).2.1.congr_of_eventuallyEq (hnear j i z hi)
    · have hac : a ∉ H.alphaSet ∪ H.betaSet := fun h' => ha (Or.inl h')
      have hfin := CurveLocalDegree.finite_fibre hJ h hac
      calc (Ω ∩ fj j ⁻¹' {a}).encard ≤ (u ⁻¹' {a}).encard := by
            refine encard_le_encard_of_injOn (f := fun z => σ (c (idx z)) j z) (fun z hz => hz.2) ?_
            rintro z ⟨hz, -⟩ z' ⟨hz', -⟩ hzz
            obtain ⟨i, hi⟩ := mem_iUnion.1 hz
            obtain ⟨i', hi'⟩ := mem_iUnion.1 hz'
            simp only [hidx i z hi, hidx i' z' hi'] at hzz
            rw [← (hsys (c i)).section_eq j z hi.1,
              ← (hsys (c i')).section_eq j z' hi'.1]
            exact congrArg v hzz
        _ = (u ⁻¹' {a}).ncard := (hfin.cast_ncard_eq).symm
        _ ≤ M := by
          have : ((u ⁻¹' {a}).ncard : ℤ) ≤ M := hBn a ha ▸ hM a hac
          exact_mod_cast this
  set K : ℝ≥0 := 2 * D * T.toNNReal
  set df : Fin H.genus → ℂ → ℝ≥0∞ := fun j z => ‖fderiv ℝ (fun a => e (fj j a)) z‖ₑ ^ 2
  have hpt : ∀ z ∈ Ω, ρ z ^ 2 ≤ ∑ j, df j z ∧
      ∀ j, df j z ≤ (K : ℝ≥0∞) * ENNReal.ofReal (areaJacobian g (fj j) z) := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    have hρz : ρ z ^ 2 ≤ F (c i) z := by
      rw [← ENNReal.rpow_two]
      refine (ENNReal.rpow_le_rpow (z := (2 : ℝ)) (iSup₂_le fun c' hc' =>
        (?_ : _ ≤ F (c i) z ^ (1 / 2 : ℝ))) (by norm_num)).trans ?_
      · by_cases hz' : z ∈ Metric.ball (c' : ℂ) (r c')
        · rw [indicator_of_mem hz', hFeq c' hc' _ (mem_range_self i) z ⟨hz', hi.1⟩]
        · simp [indicator_of_notMem hz']
      · rw [← ENNReal.rpow_mul]
        norm_num
    have hdf : ∀ j, df j z = ‖fderiv ℝ (f (c i) j) z‖ₑ ^ 2 := fun j => by
      have hev : (fun a => e (fj j a)) =ᶠ[𝓝 z] f (c i) j := (hnear j i z hi).fun_comp e
      simp only [df, hev.fderiv_eq]
    refine ⟨hρz.trans (Finset.sum_le_sum fun j _ => (hdf j).ge), fun j => (hdf j).trans_le ?_⟩
    obtain ⟨-, hmd, hIeq⟩ := hσd _ (mem_range_self i) j z hi.1
    set w : ℂ → H.Surface := fun a => u (σ (c i) j a)
    have hjac : areaJacobian g (fj j) z = areaJacobian g w z := by
      rw [areaJacobian_eq_inner_mul_det hg, areaJacobian_eq_inner_mul_det hg, derivAt, derivAt,
        (hnear j i z hi).mfderiv_eq, (hnear j i z hi).self_of_nhds]
    rw [hjac]
    set a₁ : ℂ := derivAt w z 1
    set a₂ : ℂ := derivAt w z I
    obtain ⟨htame0, htame⟩ := hT z.re (Ioo_subset_Icc_self
      ((hsys (c i)).ball_subset hi.1)) (w z) a₁
    rw [show (J z.re (w z) a₁ : ℂ) = a₂ from hIeq.symm] at htame htame0
    set Lz := fderiv ℝ (f (c i) j) z
    have hde : ∀ a : ℂ, Lz a = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, G) e (w z) (derivAt w z a) := fun a => by
      have h1 := mfderiv_comp z ((he (w z)).mdifferentiableAt one_ne_zero) hmd
      rw [mfderiv_eq_fderiv] at h1
      exact congrArg (fun L : ℂ →L[ℝ] G => L a) h1
    have hn2 : ‖Lz‖ ^ 2 ≤ (2 * D * T) * areaJacobian g w z := by
      have hop : ‖Lz‖ ≤ ‖Lz 1‖ + ‖Lz I‖ := Lz.opNorm_le_bound (by positivity) fun a => by
        calc ‖Lz a‖ = ‖a.re • Lz 1 + a.im • Lz I‖ := by
              rw [← map_smul, ← map_smul, ← map_add]; congr 2; simp
          _ ≤ |a.re| * ‖Lz 1‖ + |a.im| * ‖Lz I‖ := by
              refine (norm_add_le _ _).trans (le_of_eq ?_)
              simp [norm_smul]
          _ ≤ (‖Lz 1‖ + ‖Lz I‖) * ‖a‖ := by
              nlinarith [Complex.abs_re_le_norm a, Complex.abs_im_le_norm a, norm_nonneg (Lz 1),
                norm_nonneg (Lz I)]
      have hb : ∀ a : ℂ, ‖Lz a‖ ^ 2 ≤ D * (metricAt g (w z) 1 1 * normSq (derivAt w z a)) :=
        fun a => by rw [hde, ← inner_self_eq hg]; exact hD _ _
      have hJac : areaJacobian g w z = metricAt g (w z) 1 1 * (conj a₁ * a₂).im :=
        inner_I_mul_eq hg _ _ _
      rw [hJac]
      have hm0 : (0 : ℝ) ≤ D * metricAt g (w z) 1 1 := mul_nonneg D.2 (inner_one_pos _).le
      nlinarith [hb 1, hb I, hop, norm_nonneg Lz, sq_nonneg (‖Lz 1‖ - ‖Lz I‖),
        mul_le_mul_of_nonneg_left htame hm0]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      show (K : ℝ≥0∞) = ENNReal.ofReal (2 * D * T) by
        rw [← ENNReal.ofReal_coe_nnreal]
        simp [K, hT0.le],
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hn2
  calc ∫⁻ z in S₀, ρ z ^ 2 ≤ ∫⁻ z in N ∪ Ω, ρ z ^ 2 := lintegral_mono_set hsub
    _ ≤ ∫⁻ z in Ω, ρ z ^ 2 := by
        refine (lintegral_union_le _ _ _).trans ?_
        rw [setLIntegral_measure_zero _ _ hN, zero_add]
    _ ≤ ∫⁻ z in Ω, ∑ j, df j z :=
        setLIntegral_mono' (isOpen_iUnion hPo).measurableSet fun z hz => (hpt z hz).1
    _ = ∑ j, ∫⁻ z in Ω, df j z :=
        lintegral_finsetSum _ fun j _ => ((measurable_fderiv ℝ _).enorm).pow_const 2
    _ ≤ ∑ j : Fin H.genus, (K : ℝ≥0∞) * (M * A) := by
        refine Finset.sum_le_sum fun j _ =>
          (setLIntegral_mono' (isOpen_iUnion hPo).measurableSet fun z hz => (hpt z hz).2 j).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        exact mul_le_mul_right (harea j) _
    _ = (H.genus * (2 * D * T.toNNReal * A) : ℝ≥0) * M := by
        simp [K]
        ring

end BorderedFloer.Strips
