/-
The area of nearly holomorphic maps over small balls.
-/
import Canon.Lemmas.BareCurves.CompactPrimitives
import Canon.Lemmas.BareCurves.Confinement
import Canon.Lemmas.BareCurves.Invariance
import Canon.Lemmas.BareCurves.MeanLimit
import Canon.Lemmas.BareCurves.NearlyComplexPairs
import Canon.Lemmas.BareCurves.WeightedPrimitive

/-!
# The growth of areas

The area of a nearly holomorphic map over a small ball off the submanifold is at most a power of the
radius, with an exponent larger than one.  So limits of these areas give no mass to sets of
dimension one.

## Main results

* `BareCurves.exists_forall_measure_le_rpow`: the area over small balls.
-/

open Filter Manifold MeasureTheory Metric Set SkeinCount Topology
open FurtherProofs.OoguriVafa
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- **The growth of areas** near a point off `L`, in a chart. -/
theorem exists_bump_forall_measure_le [T2Space X] (hJ : IsAlmostComplexStructure J)
    (ht : σ.IsTamed J) {L : Set X} (hL : IsClosed L) {x₀ : X} (hx₀ : x₀ ∉ L) :
    ∃ F : X → E, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ F ∧ ∃ C : ℝ, ∃ O ∈ 𝓝 x₀, ∀ (u : BareMap L)
      (μ : Measure u.carrier), IsNearlyHolomorphic σ J u → IsAreaMeasure u σ μ → ∀ x ∈ O, ∀ r > 0,
        μ.real {p | u.toFun p ∈ O ∧ ‖F (u.toFun p) - F x‖ ≤ r} ≤
          C * r ^ (3 / 2 : ℝ) * μ.real univ := by
  set e₀ := chartAt E x₀
  have he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X := IsManifold.chart_mem_maximalAtlas x₀
  obtain ⟨F, hF, hFe⟩ := exists_contMDiff_eventuallyEq_chart he₀ (mem_chart_source E x₀)
  have hF₀ (v : E) : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F x₀ : E →L[ℝ] E) v = v := by
    have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by simp)
    have h1 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F x₀ : E →L[ℝ] E) = tangentCoordChange 𝓘(ℝ, E) x₀ x₀ x₀ :=
      hFe.mfderiv_eq.trans (mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source E x₀))
    exact (congrArg (fun T : E →L[ℝ] E => T v) h1).trans
      (tangentCoordChange_self (mem_extChartAt_source x₀))
  obtain ⟨M, hM, hPW⟩ := exists_eventually_forall_le hJ ht hF hF₀
  obtain ⟨Θ, -, hΘ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E)) x₀).mem_iff.1
    (hPW.and (hFe.eventually_nhds.and (hL.isOpen_compl.eventually_mem hx₀)))
  -- the invariant two-form at `x₀`
  set A : E →L[ℝ] E := J x₀
  set B₀ : E [⋀^Fin 2]→L[ℝ] ℝ := σ.toFun x₀
  have hA (v : E) : A (A v) = -v := DFunLike.congr_fun (hJ.comp_self x₀) v
  set B : E [⋀^Fin 2]→L[ℝ] ℝ := (1 / 2 : ℝ) • (B₀ + B₀.compContinuousLinearMap A)
  have hBv (v w : E) : B ![v, w] = 1 / 2 * (B₀ ![v, w] + B₀ ![A v, A w]) :=
    congrArg (fun z => 1 / 2 * (B₀ ![v, w] + B₀ z)) (funext fun i => by fin_cases i <;> rfl)
  have hBA (v w : E) : B ![A v, A w] = B ![v, w] := by
    rw [hBv, hBv, hA, hA, apply_two_neg, apply_two_swap B₀ (-v), apply_two_neg, neg_neg,
      ← apply_two_swap, add_comm]
  have hBq (v : E) : B ![v, A v] = B₀ ![v, A v] := by
    rw [hBv, hA, apply_two_neg, ← apply_two_swap]
    ring
  have hpos (v : E) (hv : v ≠ 0) : 0 < B₀ ![v, A v] := ht x₀ v hv
  obtain ⟨c, hc, hcB⟩ := exists_mul_sq_le B₀ A hpos
  have hB0 (v : E) : 0 ≤ B ![v, A v] := by
    rw [hBq]
    exact (by positivity : 0 ≤ c * ‖v‖ ^ 2).trans (hcB v)
  -- the cut-off function in the chart
  let z₀ : E := extChartAt 𝓘(ℝ, E) x₀ x₀
  let ϑ : ContDiffBump z₀ := Θ.toContDiffBump
  have hϑ : ContDiff ℝ ∞ ϑ := ϑ.contDiff
  obtain ⟨D, hD⟩ := (hϑ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (ϑ.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hΘϑ (y : X) (hy : y ∈ tsupport Θ) : Θ =ᶠ[𝓝 y] ϑ ∘ F := by
    filter_upwards [Θ.eventuallyEq_of_mem_source (Θ.tsupport_subset_chartAt_source hy),
      (hΘ hy).2.1] with z hz hz'
    rw [hz, Function.comp_apply, Function.comp_apply, hz']
    rfl
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD (F x₀))
  have hFx₀ : F x₀ = z₀ := hFe.self_of_nhds
  let R := ϑ.rIn
  have hR : 0 < R := ϑ.rIn_pos
  set O : Set X := {y | y ∈ tsupport Θ ∧ ‖F y - z₀‖ < R / 2}
  have hO : O ∈ 𝓝 x₀ := (Filter.Eventually.and Θ.tsupport_mem_nhds
    ((hF.continuous.sub continuous_const).norm.continuousAt.eventually_lt continuousAt_const (by
      change ‖F x₀ - z₀‖ < R / 2
      rw [hFx₀, sub_self, norm_zero]
      exact half_pos hR)))
  have hB (v w : E) : |B ![v, w]| ≤ ‖B‖ * ‖v‖ * ‖w‖ := abs_apply_two_le _ _ _
  set K := (c * (R / 2) ^ 2) ^ (-(3 / 4) : ℝ) * ‖B‖ * ϑ.rOut * D
  have hK : 0 ≤ K := by
    have := ϑ.rOut_pos.le
    positivity
  refine ⟨F, hF, 25 * (M + 1) * (K * M) * (1 + ‖B‖ * ‖A‖) ^ (3 / 4 : ℝ), O, hO,
    fun u μ hu hμ x hx r hr => ?_⟩
  -- the weighted primitive
  let f : u.carrier → E := F ∘ u.toFun
  let θ : u.carrier → ℝ := Θ ∘ u.toFun
  have hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ f := hF.comp hu.1
  have hθ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ θ := Θ.contMDiff.comp hu.1
  obtain ⟨a, ha, hav, hda⟩ := exists_weightedForm hf hA hBA hB0 (F x) hr
  set h : u.carrier → ℝ := fun p => (r ^ 2 + B ![f p - F x, A (f p - F x)]) ^ (-(3 / 4) : ℝ)
  have hh (p) : 0 < h p := Real.rpow_pos_of_pos (by linarith [hB0 (f p - F x), sq_pos_of_pos hr]) _
  have hη : IsSmoothForm (𝓡∂ 2) fun p => θ p • a p := ha.fun_smul hθ
  have h0 : integral (𝓡∂ 2) (BorderedRiemannSurface.orientation u.carrier)
      (Manifold.extDeriv (𝓡∂ 2) fun p => θ p • a p) = 0 :=
    integral_extDeriv_eq_zero_of_boundary hη fun p hp => by
      have h1 : Θ (u.toFun p) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => (hΘ h).2.2 (u.mapsTo_boundary hp)
      change Θ (u.toFun p) • a p ![EuclideanSpace.single 1 (1 : ℝ)] = 0
      rw [h1, zero_smul]
  -- its exterior derivative
  have key (p : u.carrier) : 0 ≤ areaDensity σ u p ∧ 1 / (25 * (M + 1)) * (θ p * h p) *
      areaDensity σ u p ≤ density (Manifold.extDeriv (𝓡∂ 2) fun p => θ p • a p) p +
        K * M * areaDensity σ u p := by
    let b₁ : TangentSpace 𝓘(ℝ, E) (u.toFun p) :=
      mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ))
    let a₁ : TangentSpace 𝓘(ℝ, E) (u.toFun p) :=
      mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 0 (1 : ℝ))
    have hm : areaDensity σ u p = σ.toFun (u.toFun p) ![b₁, a₁] :=
      congrArg (σ.toFun (u.toFun p)) (funext fun i => by fin_cases i <;> rfl)
    obtain ⟨hn, hn'⟩ := hu.apply_frame p
    have hm0 : 0 ≤ areaDensity σ u p := by
      have := apply_nonneg_of_isTamed σ ht _ b₁
      rw [hm]
      linarith
    have hfd (j : Fin 2) : partialDeriv f j p = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F (u.toFun p)
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single j (1 : ℝ))) :=
      DFunLike.congr_fun (mfderiv_comp p ((hF _).mdifferentiableAt (by simp))
        ((hu.1 _).mdifferentiableAt (by simp))) _
    refine ⟨hm0, ?_⟩
    rw [density_extDeriv_smul hθ ha]
    by_cases hp : u.toFun p ∈ tsupport Θ
    swap
    · have h1 : θ =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [u.continuous_toFun.continuousAt.eventually
          ((isClosed_tsupport Θ).isOpen_compl.eventually_mem hp)] with q hq
          using image_eq_zero_of_notMem_tsupport (f := Θ) hq
      have h2 (j : Fin 2) : partialDeriv θ j p = 0 := by
        rw [partialDeriv, h1.mfderiv_eq, mfderiv_const]
        rfl
      rw [h2, h2, h1.self_of_nhds]
      simp only [zero_mul, mul_zero, sub_zero, zero_add]
      positivity
    have hθ' (j : Fin 2) : partialDeriv θ j p = fderiv ℝ ϑ (f p) (partialDeriv f j p) := by
      have h1 : θ =ᶠ[𝓝 p] fun q => ϑ (f q) :=
        u.continuous_toFun.continuousAt.eventually (hΘϑ _ hp)
      refine Eq.trans ?_ (partialDeriv_comp_fderiv (A := ϑ) (hϑ.differentiable (by simp) _)
        (hf.mdifferentiableAt (by simp)) j)
      exact congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => T (EuclideanSpace.single j 1))
        h1.mfderiv_eq
    obtain ⟨h1, h2, h3⟩ := (hΘ hp).1 a₁ b₁ hn hn'
    simp only [← hm, a₁, b₁, ← hfd] at h1 h2 h3
    have hcross (i j : Fin 2) : |partialDeriv θ i p * a p ![EuclideanSpace.single j (1 : ℝ)]| ≤
        K * (‖partialDeriv f i p‖ * ‖partialDeriv f j p‖) := by
      rw [hθ', hav]
      by_cases h4 : fderiv ℝ ϑ (f p) = 0
      · rw [h4, zero_apply, zero_mul, abs_zero]
        positivity
      have h5 : R ≤ ‖f p - z₀‖ := by
        by_contra! h5
        refine h4 ?_
        rw [(ϑ.eventuallyEq_one_of_mem_ball (mem_ball_iff_norm.2 h5)).fderiv_eq]
        exact fderiv_const_apply _
      have h6 : ‖f p - z₀‖ ≤ ϑ.rOut := by
        have h7 := support_fderiv_subset ℝ (f := ϑ) (Function.mem_support.2 h4)
        rwa [ϑ.tsupport_eq, mem_closedBall_iff_norm] at h7
      have h7 : R / 2 ≤ ‖f p - F x‖ := by
        linarith [norm_sub_le_norm_sub_add_norm_sub (f p) (F x) z₀, hx.2]
      have h8 : ‖f p - F x‖ ≤ 2 * ϑ.rOut := by
        have h9 := norm_sub_le_norm_sub_add_norm_sub (f p) z₀ (F x)
        rw [norm_sub_rev z₀] at h9
        linarith [hx.2, ϑ.rIn_lt_rOut]
      have h9 : h p ≤ (c * (R / 2) ^ 2) ^ (-(3 / 4) : ℝ) := by
        refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
        have h10 := hcB (f p - F x)
        rw [← hBq] at h10
        have h11 : c * (R / 2) ^ 2 ≤ c * ‖f p - F x‖ ^ 2 := by gcongr
        linarith [sq_nonneg r]
      rw [abs_mul, abs_mul, abs_of_pos (hh p), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc _ ≤ D * ‖partialDeriv f i p‖ * ((c * (R / 2) ^ 2) ^ (-(3 / 4) : ℝ) *
            (1 / 2 * (‖B‖ * (2 * ϑ.rOut) * ‖partialDeriv f j p‖))) := by
            have := (hh p).le
            gcongr
            · exact ((fderiv ℝ ϑ (f p)).le_opNorm _).trans
                (mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _))
            · exact (hB _ _).trans (by gcongr)
        _ = _ := by
            simp only [K]
            ring
    have h4 := hda p (by rw [hBq, hBq]; exact h1)
    rw [hBq (partialDeriv f 1 p)] at h4
    have h5 := (abs_le.1 (hcross 1 0)).1
    have h6 := (abs_le.1 (hcross 0 1)).2
    have h7 : K * (‖partialDeriv f 0 p‖ ^ 2 + ‖partialDeriv f 1 p‖ ^ 2) ≤
        K * (M * areaDensity σ u p) := by gcongr
    have h8 : 0 ≤ K * (‖partialDeriv f 0 p‖ - ‖partialDeriv f 1 p‖) ^ 2 := by positivity
    have h9 : 0 ≤ θ p := Θ.nonneg
    have h10 := mul_le_mul_of_nonneg_left h4 h9
    have h11 : 1 / (25 * (M + 1)) * (θ p * h p) * areaDensity σ u p ≤
        θ p * (h p * (1 / 25 * B₀ ![partialDeriv f 1 p, A (partialDeriv f 1 p)])) := by
      have h12 : areaDensity σ u p / (M + 1) ≤
          B₀ ![partialDeriv f 1 p, A (partialDeriv f 1 p)] := by
        rw [div_le_iff₀ (by positivity)]
        have h13 := hB0 (partialDeriv f 1 p)
        rw [hBq] at h13
        linarith
      have h13 := mul_le_mul_of_nonneg_left h12 (mul_nonneg h9 (hh p).le)
      calc _ = 1 / 25 * (θ p * h p * (areaDensity σ u p / (M + 1))) := by
            field_simp
        _ ≤ 1 / 25 * (θ p * h p * B₀ ![partialDeriv f 1 p, A (partialDeriv f 1 p)]) := by gcongr
        _ = _ := by ring
    change θ p * (h p * (1 / 25 * B₀ ![partialDeriv f 1 p, A (partialDeriv f 1 p)])) ≤ _ at h10
    nlinarith
  -- the integrals
  set τ := pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun
  have := hμ.1
  have hτ : ContinuousInCharts (𝓡∂ 2) τ := fun c v => IsSmoothForm.continuousInCharts _
    ((StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero σ).1.pullback hu.1) c v
  have hhc : Continuous h := by
    have hBc : Continuous fun v : E => B ![v, A v] := B.cont.comp (continuous_pi fun i => by
      fin_cases i
      exacts [continuous_id, A.continuous])
    refine (continuous_const.add (hBc.comp (hf.continuous.sub continuous_const))).rpow_const
      fun p => Or.inl (add_pos_of_pos_of_nonneg (sq_pos_of_pos hr) (hB0 _)).ne'
  have hg : Continuous fun p => 1 / (25 * (M + 1)) * (θ p * h p) :=
    continuous_const.mul (hθ.continuous.mul hhc)
  have h1 := integral_le_integral (α := fun p => (1 / (25 * (M + 1)) * (θ p * h p)) • τ p)
    (β := fun p => Manifold.extDeriv (𝓡∂ 2) (fun p => θ p • a p) p + (K * M) • τ p)
    (fun c v => hg.continuousOn.smul (hτ c v))
    (fun c v => (hη.extDeriv.continuousInCharts _ c v).add ((hτ c v).const_smul _))
    fun p => (key p).2
  rw [integral_add_of_continuousInCharts _ _ (hη.extDeriv.continuousInCharts _)
    (fun c v => (hτ c v).const_smul _) finrank_euclideanSpace_fin.symm, h0, zero_add,
    integral_const_smul, ← hμ.2 _ hg] at h1
  have hk : 0 < 1 + ‖B‖ * ‖A‖ := by positivity
  set T := {p | u.toFun p ∈ O ∧ ‖F (u.toFun p) - F x‖ ≤ r}
  set m := (r ^ 2 * (1 + ‖B‖ * ‖A‖)) ^ (-(3 / 4) : ℝ) with hm
  have hm1 : r ^ (3 / 2 : ℝ) * (1 + ‖B‖ * ‖A‖) ^ (3 / 4 : ℝ) * m = 1 := by
    rw [hm, Real.rpow_neg (by positivity), Real.mul_rpow (by positivity) hk.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hr.le]
    norm_num
    field_simp
  have h2 : T ⊆ {p | 1 / (25 * (M + 1)) * m ≤ 1 / (25 * (M + 1)) * (θ p * h p)} := fun p hp => by
    have h3 : θ p = 1 := by
      refine (hΘϑ _ hp.1.1).self_of_nhds.trans (ϑ.one_of_mem_closedBall ?_)
      rw [mem_closedBall_iff_norm]
      exact hp.1.2.le.trans (half_le_self hR.le)
    have h4 : m ≤ h p := by
      refine Real.rpow_le_rpow_of_nonpos (by linarith [hB0 (f p - F x), sq_pos_of_pos hr]) ?_
        (by norm_num)
      have h5 : B ![f p - F x, A (f p - F x)] ≤ ‖B‖ * r * (‖A‖ * r) :=
        ((le_abs_self _).trans (hB _ _)).trans (by
          gcongr
          exacts [hp.2, A.le_of_opNorm_le_of_le le_rfl hp.2])
      linarith
    rw [mem_ofPred_eq, h3, one_mul]
    gcongr
  have h3 := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) h2 (measure_ne_top _ _))
    (by positivity : 0 ≤ 1 / (25 * (M + 1)) * m)).trans ((mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun p => mul_nonneg (by positivity) (mul_nonneg Θ.nonneg (hh p).le))
      (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) _).trans h1)
  have h4 : μ.real univ = integral (𝓡∂ 2) (BorderedRiemannSurface.orientation u.carrier) τ :=
    hμ.real_univ
  rw [← h4] at h3
  have h5 : 0 ≤ 25 * (M + 1) * (r ^ (3 / 2 : ℝ) * (1 + ‖B‖ * ‖A‖) ^ (3 / 4 : ℝ)) := by positivity
  calc μ.real T = 25 * (M + 1) * (r ^ (3 / 2 : ℝ) * (1 + ‖B‖ * ‖A‖) ^ (3 / 4 : ℝ)) *
        (1 / (25 * (M + 1)) * m * μ.real T) := by
        calc _ = r ^ (3 / 2 : ℝ) * (1 + ‖B‖ * ‖A‖) ^ (3 / 4 : ℝ) * m * μ.real T := by
              rw [hm1, one_mul]
          _ = _ := by field_simp
    _ ≤ 25 * (M + 1) * (r ^ (3 / 2 : ℝ) * (1 + ‖B‖ * ‖A‖) ^ (3 / 4 : ℝ)) *
        (K * M * μ.real univ) := mul_le_mul_of_nonneg_left h3 h5
    _ = _ := by ring

/-- **The growth of areas.**  The area of a nearly holomorphic map over a small ball off `L` is at
most a power of the radius, with an exponent larger than one. -/
theorem exists_forall_measure_le_rpow {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {w : X → V} (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J) {L : Set X} (hL : IsClosed L) {K : Set X}
    (hK : IsCompact K) (hKL : Disjoint K L) (a : ℝ) :
    ∃ C, ∃ r₀ > 0, ∀ (u : BareMap L) (μ : Measure u.carrier), IsNearlyHolomorphic σ J u →
      IsAreaMeasure u σ μ → area u σ ≤ a → ∀ x ∈ K, ∀ r ∈ Ioc 0 r₀,
        μ.real {p | ‖w (u.toFun p) - w x‖ ≤ r} ≤ C * r ^ (3 / 2 : ℝ) := by
  have := hw.isEmbedding.t2Space
  refine hK.induction_on (p := fun s => ∃ C, ∃ r₀ > 0, ∀ (u : BareMap L) (μ : Measure u.carrier),
    IsNearlyHolomorphic σ J u → IsAreaMeasure u σ μ → area u σ ≤ a → ∀ x ∈ s, ∀ r ∈ Ioc 0 r₀,
      μ.real {p | ‖w (u.toFun p) - w x‖ ≤ r} ≤ C * r ^ (3 / 2 : ℝ))
    ⟨0, 1, one_pos, fun _ _ _ _ _ _ h => h.elim⟩ ?_ ?_ fun x₀ hx₀ => ?_
  · rintro s t hst ⟨C, r₀, hr₀, h⟩
    exact ⟨C, r₀, hr₀, fun u μ hu hμ ha x hx => h u μ hu hμ ha x (hst hx)⟩
  · rintro s t ⟨C, r₀, hr₀, h⟩ ⟨C', r₁, hr₁, h'⟩
    refine ⟨max C C', min r₀ r₁, lt_min hr₀ hr₁, fun u μ hu hμ ha x hx r hr => ?_⟩
    have h0 : 0 ≤ r ^ (3 / 2 : ℝ) := Real.rpow_nonneg hr.1.le _
    rcases hx with hx | hx
    · exact (h u μ hu hμ ha x hx r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) h0)
    · exact (h' u μ hu hμ ha x hx r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) h0)
  obtain ⟨F, hF, C, O, hO, h⟩ :=
    exists_bump_forall_measure_le hJ ht hL (disjoint_left.1 hKL hx₀)
  obtain ⟨U, p, N, hU, hN, hx₀N, hwN, hp, hpw⟩ :=
    exists_leftInverse_nhds (hw.isImmersion.isImmersionAt x₀)
  -- the function in the chart is Lipschitz on balls
  have hG : ContDiffAt ℝ 1 (F ∘ p) (w x₀) :=
    ((hF.comp_contMDiffOn hp).contDiffOn.contDiffAt (hU.mem_nhds (hwN hx₀N))).of_le (by simp)
  obtain ⟨c, t, ht, hc⟩ := hG.exists_lipschitzOnWith
  have h1 : ∀ᶠ y in comap w (𝓝 (w x₀)), y ∈ O ∧ y ∈ N :=
    hw.isEmbedding.isInducing.nhds_eq_comap x₀ ▸ Filter.Eventually.and hO (hN.mem_nhds hx₀N)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 (((eventually_comap).1 h1).and ht)
  refine ⟨w ⁻¹' ball (w x₀) (δ / 2), mem_nhdsWithin_of_mem_nhds
    (hw.isEmbedding.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (half_pos hδ))),
    |C| * (c + 1) ^ (3 / 2 : ℝ) * max a 0, δ / 2, half_pos hδ, fun u μ hu hμ ha x hx r hr => ?_⟩
  have := hμ.1
  have hx' : w x ∈ ball (w x₀) δ := ball_subset_ball (half_le_self hδ.le) hx
  have h3 : {q | ‖w (u.toFun q) - w x‖ ≤ r} ⊆
      {q | u.toFun q ∈ O ∧ ‖F (u.toFun q) - F x‖ ≤ (c + 1) * r} := fun q hq => by
    have h4 : w (u.toFun q) ∈ ball (w x₀) δ := by
      have h4 : dist (w (u.toFun q)) (w x) ≤ r := (dist_eq_norm _ _).trans_le hq
      exact (dist_triangle _ (w x) _).trans_lt ((add_lt_add_of_le_of_lt (h4.trans hr.2)
        (mem_ball.1 hx)).trans_eq (add_halves δ))
    refine ⟨((h2 _ h4).1 _ rfl).1, ?_⟩
    have h5 := hc.norm_sub_le (h2 _ h4).2 (h2 _ hx').2
    rw [Function.comp_apply, Function.comp_apply, hpw _ ((h2 _ h4).1 _ rfl).2,
      hpw _ ((h2 _ hx').1 _ rfl).2] at h5
    refine h5.trans ?_
    have := hr.1.le
    gcongr
    exacts [by simp, hq]
  have h4 : μ.real univ ≤ max a 0 := hμ.real_univ.le.trans (ha.trans (le_max_left _ _))
  have h5 := h u μ hu hμ x ((h2 _ hx').1 _ rfl).1 ((c + 1) * r) (mul_pos (by positivity) hr.1)
  have h0 : 0 ≤ r := hr.1.le
  calc _ ≤ _ := measureReal_mono h3 (measure_ne_top _ _)
    _ ≤ _ := h5
    _ ≤ |C| * ((c + 1) * r) ^ (3 / 2 : ℝ) * max a 0 := by
      gcongr
      exact le_abs_self C
    _ = _ := by
      rw [Real.mul_rpow (by positivity) h0]
      ring

end BareCurves
