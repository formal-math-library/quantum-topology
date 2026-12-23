/-
Solutions of the equation of a bundle along a curve that vanish near one point.
-/
import Canon.Lemmas.BareCurves.Linear.FlatSections
import Canon.Lemmas.BorderedFloer.CurvePunctures
import Canon.Lemmas.FloerAnalysis.TR.UniqueContinuation

/-!
# Unique continuation along a curve

A field along a holomorphic curve that solves the equation of a bundle off finitely many points, and
vanishes near one point, vanishes on the component of this point.

## Main results

* `BareCurves.eq_zero_of_eventually_eq_zero`
-/

open Filter Manifold Metric Set SkeinCount Topology
open BorderedRiemannSurface (insideTarget isOpen_insideTarget toComplex_mem_insideTarget)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {π : S → E →L[ℝ] E} {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}

/-- A field that is smooth near a point agrees there with a smooth field. -/
theorem exists_isSmoothAlong_eventuallyEq (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {w : S → E}
    {p : S} (hw : ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨u q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) q ∧ π q (w q) = w q) :
    ∃ w' : S → E, IsSmoothAlong u w' ∧ (∀ q, π q (w' q) = w' q) ∧ w' =ᶠ[𝓝 p] w := by
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 2) p).mem_iff.1 hw
  refine ⟨fun q => f q • w q, contMDiff_field_iff.2 fun r => ⟨hu r, ?_⟩, fun q => ?_, ?_⟩
  · simp only [map_smul]
    exact contMDiffAt_smul_of_tsupport f.contMDiffAt fun hr =>
      (Bundle.contMDiffAt_totalSpace.1 (hf hr).1).2
  · beta_reduce
    by_cases hq : q ∈ tsupport f
    · rw [map_smul, (hf hq).2]
    · rw [image_eq_zero_of_notMem_tsupport hq, zero_smul, map_zero]
  · filter_upwards [f.eventuallyEq_one] with q hq
    rw [hq, Pi.one_apply, one_smul]

/-- The derivative in a chart. -/
private theorem dbar_unitVector {n : ℕ} {f : S → Fin n → ℂ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ f) {q : S} {z : ℂ}
    (hz : z ∈ insideTarget (chartAt (EuclideanHalfSpace 2) q)) :
    dbar f (chartPoint q z) (unitVector q (chartPoint q z)) =
      fderiv ℝ (fun z => f (chartPoint q z)) z 1 +
        Complex.I • fderiv ℝ (fun z => f (chartPoint q z)) z Complex.I := by
  have hzt := interior_subset (chartPoint_mem hz)
  have hps : chartPoint q z ∈ (extChartAt (𝓡∂ 2) q).source := (extChartAt (𝓡∂ 2) q).map_target hzt
  have hc := chartCoord_chartPoint hz
  have h1 : DifferentiableAt ℝ (fun z => f (chartPoint q z)) (chartCoord q (chartPoint q z)) := by
    rw [hc]
    exact (((hf _).comp z (contMDiffAt_chartPoint hz)).contDiffAt).differentiableAt (by simp)
  have h2 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) f (chartPoint q z)
      ((fderiv ℝ (fun z => f (chartPoint q z)) z).comp (chartDeriv q (chartPoint q z))) := by
    have h3 := h1.hasFDerivAt.hasMFDerivAt.comp (chartPoint q z) (hasMFDerivAt_chartCoord hps)
    rw [hc] at h3
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_source q).mem_nhds hps] with r hr
    exact congrArg f (chartPoint_chartCoord hr).symm
  have h3 : (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) f (chartPoint q z) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)) = _ := h2.mfderiv
  have h4 := chartDeriv_unitVector hps
  have h5 := chartDeriv_turn hps (unitVector q (chartPoint q z))
  rw [h4, mul_one] at h5
  set D := fderiv ℝ (fun z => f (chartPoint q z)) z
  simp only [dbar, h3]
  change D (chartDeriv q _ _) + Complex.I • D (chartDeriv q _ (turn _)) = _
  rw [h4, h5]

omit [BorderedRiemannSurface S] in
/-- A field that is smooth at a point, and zero at points as near as one likes, vanishes there. -/
theorem eq_zero_of_frequently_eq_zero {w : S → E} {p : S}
    (hw : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨u q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) p) (h : ∃ᶠ q in 𝓝 p, w q = 0) :
    w p = 0 := by
  have h1 := (Bundle.contMDiffAt_totalSpace.1 hw).2.continuousAt
  have h2 := tendsto_nhds_unique_of_frequently_eq h1 (tendsto_const_nhds (x := (0 : E)))
    (h.mono fun q hq => by
      rw [hq]
      exact map_zero (tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q)))
  exact (tangentCoordChange_self (mem_extChartAt_source (u p))).symm.trans h2

variable [FiniteDimensional ℝ E] [CompactSpace S]

/-- The equation for the coordinates of a solution in a chart. -/
private theorem exists_coordinates (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π)
    (hA : A ∈ bundlePotentials J u π) (q : S) : ∃ (n : ℕ) (a : S → E →L[ℝ] (Fin n → ℂ))
      (b : S → (Fin n → ℂ) →L[ℝ] E), (∀ p e, b p (a p e) = π p e) ∧ ∀ (w : S → E) (z : ℂ),
        z ∈ insideTarget (chartAt (EuclideanHalfSpace 2) q) →
        (∀ᶠ p in 𝓝 (chartPoint q z), ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
          (fun q => (⟨u q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) p ∧ π p (w p) = w p ∧
          bundleOperator J u π A w p = 0) →
        let F : ℂ → Fin n → ℂ := fun z => a (chartPoint q z) (w (chartPoint q z))
        ContDiffAt ℝ 2 F z ∧ ∃ C : ℝ, ∀ᶠ ζ in 𝓝 z,
          ‖fderiv ℝ F ζ 1 + Complex.I • fderiv ℝ F ζ Complex.I‖ ≤ C * ‖F ζ‖ := by
  obtain ⟨n, a, b, h1, h2, h3, h4, h5⟩ := exists_isSummand hu hπ
  have hs : IsSummand J i u π a b := ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨B, hB, -, -, hBw⟩ := hs.exists_potential hu hπ hA
  refine ⟨n, a, b, fun p e => (h3 p e).1, fun w z hz hw => ?_⟩
  intro F
  obtain ⟨w', hw', hπw', hww'⟩ := exists_isSmoothAlong_eventuallyEq hu.contMDiff
    (hw.mono fun p hp => ⟨hp.1, hp.2.1⟩)
  have hf := h1 w' hw'
  have hcp := (contMDiffAt_chartPoint hz).continuousAt
  have hF : F =ᶠ[𝓝 z] fun ζ => a (chartPoint q ζ) (w' (chartPoint q ζ)) := by
    filter_upwards [hcp.eventually hww'] with ζ hζ
    rw [hζ]
  refine ⟨(((hf _).comp z (contMDiffAt_chartPoint hz)).contDiffAt.of_le
    ENat.LEInfty.out).congr_of_eventuallyEq hF, ?_⟩
  let L (ζ : ℂ) : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
    (B (chartPoint q ζ)).flip (unitVector q (chartPoint q ζ))
  have hO := (isOpen_insideTarget (chartAt (EuclideanHalfSpace 2) q)).mem_nhds hz
  have hL : ContinuousAt L z :=
    (continuousOn_clm_apply.2 fun c => (contDiffOn_coefficient q (hB c)).continuousOn).continuousAt
      hO
  refine ⟨‖L z‖ + 1, ?_⟩
  filter_upwards [hL.norm.eventually_le_const (lt_add_one _), hF.eventuallyEq_nhds, hO,
    hcp.eventually hw, hcp.eventually hww'.eventuallyEq_nhds] with ζ h6 h7 h8 h9 h10
  rw [h7.fderiv_eq, ← dbar_unitVector hf h8]
  have h11 := hBw w' hw' hπw' (chartPoint q ζ) (unitVector q (chartPoint q ζ))
  rw [bundleOperator_congr h10, h9.2.2, zero_apply, map_zero] at h11
  rw [eq_neg_of_add_eq_zero_left h11, norm_neg, h7.eq_of_nhds]
  exact (L ζ).le_of_opNorm_le h6 _

variable {P : Set S} {w : S → E}

/-- The zeros of a solution spread in the interior. -/
private theorem eventually_eq_zero (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π)
    (hA : A ∈ bundlePotentials J u π) (hP : P.Finite)
    (hw : ∀ p ∉ P, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨u q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) p)
    (hwπ : ∀ p ∉ P, π p (w p) = w p) (hw0 : ∀ p ∉ P, bundleOperator J u π A w p = 0) {q : S}
    (hq : q ∈ (𝓡∂ 2).interior S) (hc : q ∈ closure {p | ∀ᶠ r in 𝓝 p, r ∉ P → w r = 0}) :
    ∀ᶠ r in 𝓝 q, r ∉ P → w r = 0 := by
  obtain ⟨n, a, b, hab, hF⟩ := exists_coordinates hu hπ hA q
  have hqs := mem_extChartAt_source (I := 𝓡∂ 2) q
  have hz₀ : chartCoord q q ∈ insideTarget (chartAt (EuclideanHalfSpace 2) q) :=
    toComplex_mem_insideTarget (chart_mem_atlas _ q) (mem_chart_source _ q) hq
  have hcp := (contMDiffAt_chartPoint hz₀).continuousAt
  have hPc := hP.isClosed.isOpen_compl
  have hP' : ∀ᶠ z in 𝓝 (chartCoord q q), z ∈ insideTarget (chartAt (EuclideanHalfSpace 2) q) ∧
      chartPoint q z ∈ (P \ {q})ᶜ := by
    refine .and ((isOpen_insideTarget _).mem_nhds hz₀) (hcp.tendsto.eventually_mem ?_)
    rw [chartPoint_chartCoord hqs]
    exact (hP.sdiff (t := {q})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  obtain ⟨r₀, hr₀, hball⟩ := eventually_nhds_iff_ball.1 hP'
  set z₀ := chartCoord q q
  let F (z : ℂ) : Fin n → ℂ := a (chartPoint q z) (w (chartPoint q z))
  have hU (z : ℂ) (hz : z ∈ ball z₀ r₀ \ {z₀}) : chartPoint q z ∉ P := fun hzP => by
    refine (hball z hz.1).2 ⟨hzP, fun h => hz.2 ?_⟩
    rw [mem_singleton_iff, ← chartCoord_chartPoint (hball z hz.1).1, mem_singleton_iff.1 h]
  have key (z : ℂ) (hz : z ∈ ball z₀ r₀ \ {z₀}) := hF w z (hball z hz.1).1 (by
    filter_upwards [hPc.mem_nhds (hU z hz)] with p hp using ⟨hw p hp, hwπ p hp, hw0 p hp⟩)
  have hUo : IsOpen (ball z₀ r₀ \ {z₀}) := isOpen_ball.sdiff isClosed_singleton
  have hN : ∀ᶠ r in 𝓝 q, r ∈ (extChartAt (𝓡∂ 2) q).source ∧ chartCoord q r ∈ ball z₀ r₀ :=
    .and ((isOpen_extChartAt_source q).mem_nhds hqs)
      ((contMDiffAt_chartCoord hqs).continuousAt.eventually (ball_mem_nhds _ hr₀))
  obtain ⟨z₁, hz₁, h0⟩ : ∃ z₁ ∈ ball z₀ r₀ \ {z₀}, F =ᶠ[𝓝 z₁] 0 := by
    obtain ⟨p, ⟨hps, hpb⟩, hpZ⟩ := mem_closure_iff_nhds.1 hc _ hN
    have h1 := (contMDiffAt_chartPoint (hball _ hpb).1).continuousAt
    have h2 : ∀ᶠ z in 𝓝 (chartCoord q p), ∀ᶠ ζ in 𝓝 z,
        chartPoint q ζ ∉ P → w (chartPoint q ζ) = 0 :=
      eventually_eventually_nhds.2 (h1.eventually (by rwa [chartPoint_chartCoord hps]))
    obtain ⟨z₁, hne, h3, h4⟩ := (dense_compl_singleton z₀).inter_nhds_nonempty
      (inter_mem (isOpen_ball.mem_nhds hpb) h2)
    refine ⟨z₁, ⟨h3, hne⟩, ?_⟩
    filter_upwards [h4, hUo.mem_nhds ⟨h3, hne⟩] with ζ h5 h6
    rw [Pi.zero_apply, ← map_zero (a (chartPoint q ζ)), ← h5 (hU ζ h6)]
  have h1 := FloerAnalysis.eqOn_zero_of_dbar_le hUo
    (BorderedRiemannSurface.isPreconnected_ball_diff_singleton hr₀)
    (J := fun _ => Complex.I • ContinuousLinearMap.id ℝ (Fin n → ℂ)) contDiffOn_const
    (fun z _ v => by simp [smul_smul]) (fun z hz => (key z hz).1.contDiffWithinAt)
    (fun z hz => (key z hz).2) hz₁ h0
  have h2 : ∀ᶠ r in 𝓝[≠] q, w r = 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hN, self_mem_nhdsWithin] with r ⟨hrs, hrb⟩ hrq
    have h3 : chartCoord q r ∈ ball z₀ r₀ \ {z₀} := ⟨hrb, fun h => hrq ?_⟩
    · have h4 := h1 h3
      have h5 := hU _ h3
      rw [chartPoint_chartCoord hrs] at h5
      change a (chartPoint q (chartCoord q r)) (w (chartPoint q (chartCoord q r))) = 0 at h4
      rw [chartPoint_chartCoord hrs] at h4
      rw [← hwπ r h5, ← hab, h4, map_zero]
    · rw [mem_singleton_iff, ← chartPoint_chartCoord hrs, mem_singleton_iff.1 h,
        chartPoint_chartCoord hqs]
  have := BorderedFloer.CurvePunctures.neBot_punctured q
  filter_upwards [eventually_nhdsWithin_iff.1 h2] with r hr hrP
  by_cases hrq : r = q
  · exact eq_zero_of_frequently_eq_zero (hw r hrP)
      (hrq ▸ h2.frequently.filter_mono nhdsWithin_le_nhds)
  · exact hr hrq

/-- **Unique continuation.** A solution off finitely many points that vanishes near one point
vanishes on its component. -/
theorem eq_zero_of_eventually_eq_zero (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π)
    (hA : A ∈ bundlePotentials J u π) (hP : P.Finite)
    (hw : ∀ p ∉ P, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨u q, w q⟩ : TangentBundle 𝓘(ℝ, E) X)) p)
    (hwπ : ∀ p ∉ P, π p (w p) = w p) (hw0 : ∀ p ∉ P, bundleOperator J u π A w p = 0) {p : S}
    (hp : ∀ᶠ q in 𝓝 p, q ∉ P → w q = 0) : ∀ q ∈ connectedComponent p, q ∉ P → w q = 0 := by
  have hZo : IsOpen {p | ∀ᶠ r in 𝓝 p, r ∉ P → w r = 0} := isOpen_setOfPred_eventually_nhds
  have hint : connectedComponent p ∩ (𝓡∂ 2).interior S ⊆ {p | ∀ᶠ r in 𝓝 p, r ∉ P → w r = 0} := by
    refine (BorderedRiemannSurface.isPreconnected_connectedComponent_inter_interior
      p).subset_of_closure_inter_subset hZo ?_ fun r ⟨hr, _, hri⟩ =>
        eventually_eq_zero hu hπ hA hP hw hwπ hw0 hri hr
    obtain ⟨s, ⟨hs, hsZ⟩, hsi⟩ := mem_closure_iff.1 ((𝓡∂ 2).dense_interior (M := S) p) _
      ((BorderedRiemannSurface.isOpen_connectedComponent p).inter hZo) ⟨mem_connectedComponent, hp⟩
    exact ⟨s, ⟨hs, hsi⟩, hsZ⟩
  intro q hq hqP
  have := BorderedFloer.CurvePunctures.neBot_punctured (X := S)
  refine eq_zero_of_frequently_eq_zero (hw q hqP) (frequently_iff.2 fun {U} hU => ?_)
  obtain ⟨r, ⟨hri, hrP⟩, hrU, hrc⟩ := (((𝓡∂ 2).dense_interior (M := S)).sdiff_finite
    hP).inter_nhds_nonempty (inter_mem hU
      ((BorderedRiemannSurface.isOpen_connectedComponent p).mem_nhds hq))
  exact ⟨r, hrU, (hint ⟨hrc, hri⟩).self_of_nhds hrP⟩

end BareCurves
