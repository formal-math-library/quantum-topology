/-
The image of a smooth form under a kernel smooth on the two-point space is smooth.
-/
import Canon.Lemmas.Analysis.ParametricSetIntegral
import Canon.Lemmas.Analysis.PolarMeasure
import Canon.Lemmas.FieldTheory.BVBFV.GaugeLagrangian.KernelImage
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SeamFibreBoundary

/-!
# The image of a form under a kernel is smooth

Let `η` be smooth on the two-point space of a manifold with boundary and `a` a smooth form which
lives in a ball of interior points.  Away from this ball the image is an integral of forms smooth
in the first point, up to the boundary; near it polar coordinates about the first point make the
integrand smooth.

## Main results

* `BVBFV.isSmoothForm_kernelImage`: the image is smooth.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Metric Set Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- A parametric integral over a compact set, the parameters in a half-space with its boundary. -/
theorem contDiffOn_setIntegral_halfSpace {X Y W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] (ℓ : X →L[ℝ] ℝ) {e : X}
    (he : ℓ e = 1) {O : Set X} (hO : IsOpen O) {S K : Set Y} (hS : IsOpen S) (hK : IsCompact K)
    (hKS : K ⊆ S) {f : X × Y → W} (hf : ContDiffOn ℝ ∞ f ((O ∩ {x | 0 ≤ ℓ x}) ×ˢ S)) :
    ContDiffOn ℝ ∞ (fun x => ∫ y in K, f (x, y) ∂μ) (O ∩ {x | 0 ≤ ℓ x}) := by
  obtain ⟨g, hg, hgf⟩ := QuantisationTheory.BVBFV.exists_contDiffOn_extension_halfSpace_of_isOpen
    (ℓ.comp (ContinuousLinearMap.fst ℝ X Y)) (e := (e, 0)) he (hO.prod hS)
    (hf.mono fun z hz => ⟨⟨hz.1.1, hz.2⟩, hz.1.2⟩)
  have hint := ParametricSetIntegral.contDiffOn_setIntegral (μ := μ) (w := fun _ => 1) hO
    hS.uniqueDiffOn hK hKS continuousOn_const hg
  refine (hint.mono inter_subset_left).congr fun x hx => ?_
  refine setIntegral_congr_fun hK.measurableSet fun y hy => ?_
  exact (hgf ⟨⟨hx.1, hKS hy⟩, hx.2⟩).symm.trans (one_smul ℝ _).symm

variable {n : ℕ} {P : PolarisedManifold n} {r : ℕ} {η : P.PairForm n} {a : P.PointForm r} {c : P.M}
  {δ : ℝ}

/-- Away from the support the image is smooth, up to the boundary. -/
theorem contDiffWithinAt_kernelImage_far (hη : IsSmoothOnTwoPoints P η)
    (ha : IsSmoothForm (𝓡∂ (n + 1)) a) (hδ : 0 < δ)
    (hball : closedBall (extChartAt (𝓡∂ (n + 1)) c c) (2 * δ) ⊆ (extChartAt (𝓡∂ (n + 1)) c).target)
    (p : ℕ) {x₀ : P.M}
    (hx₀ : x₀ ∉ (extChartAt (𝓡∂ (n + 1)) c).symm ''
      closedBall (extChartAt (𝓡∂ (n + 1)) c c) (2 * δ)) :
    ContDiffWithinAt ℝ ∞ (formInChartB (𝓡∂ (n + 1)) x₀ (kernelImage η p a c δ))
      (range (𝓡∂ (n + 1))) (extChartAt (𝓡∂ (n + 1)) x₀ x₀) := by
  set φ := extChartAt (𝓡∂ (n + 1)) c
  set ψ := extChartAt (𝓡∂ (n + 1)) x₀
  set C := φ.symm '' closedBall (φ c) (2 * δ)
  have hC : IsClosed C := ((isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_extChartAt_symm c).mono hball)).isClosed
  have hrange : range (𝓡∂ (n + 1)) = {y : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ y 0} :=
    range_modelWithCornersEuclideanHalfSpace (n + 1)
  -- a neighbourhood of first points off the support
  have hN : ψ.target ∩ ψ.symm ⁻¹' Cᶜ ∈ 𝓝[range (𝓡∂ (n + 1))] ψ x₀ :=
    inter_mem (extChartAt_target_mem_nhdsWithin x₀)
      (mem_nhdsWithin_of_mem_nhds ((continuousAt_extChartAt_symm x₀).preimage_mem_nhds
        (by rw [ψ.left_inv (mem_extChartAt_source x₀)]; exact hC.isOpen_compl.mem_nhds hx₀)))
  obtain ⟨O, hO, hxO, hOsub⟩ := mem_nhdsWithin.1 hN
  rw [hrange] at hOsub ⊢
  have hint := contDiffOn_setIntegral_halfSpace (μ := volume)
    (EuclideanSpace.proj (0 : Fin (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)
    (e := EuclideanSpace.single 0 1) (by simp) hO (isOpen_ball (x := φ c) (ε := 2 * δ))
    (isCompact_closedBall (φ c) δ) (closedBall_subset_ball (by linarith))
    (f := fun z => sliceContraction p
      (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, c) η z)
      (formInChartB (𝓡∂ (n + 1)) c a z.2)) ?_
  · have hmem : ψ x₀ ∈ {y : EuclideanSpace ℝ (Fin (n + 1)) | 0 ≤ y 0} :=
      hrange ▸ mem_range_self _
    refine ((hint (ψ x₀) ⟨hxO, hmem⟩).congr (fun u hu => ?_) ?_).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO)) self_mem_nhdsWithin)
    · exact formInChartB_kernelImage η p a c δ (hOsub hu).1
        ((closedBall_subset_closedBall (by linarith)).trans hball)
    · exact formInChartB_kernelImage η p a c δ (hOsub ⟨hxO, hmem⟩).1
        ((closedBall_subset_closedBall (by linarith)).trans hball)
  · refine contDiffOn_sliceContraction ((hη.1 (x₀, c)).mono fun z hz => ?_)
      ((ha c).comp contDiffOn_snd fun z hz => hball (ball_subset_closedBall hz.2))
    obtain ⟨h1, h2⟩ := hOsub hz.1
    have h3 := ball_subset_closedBall hz.2
    refine ⟨by rw [extChartAt_prod]; exact ⟨h1, hball h3⟩, fun h => h2 ?_⟩
    rw [extChartAt_prod] at h
    exact ⟨z.2, h3, h.symm⟩

/-- A pair of velocities as the velocity of nearby points at the separation `t`. -/
def separationLift (n : ℕ) (t : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] NearbyPair n :=
  (0 : _ →L[ℝ] EuclideanSpace ℝ (Fin n)).prod ((0 : _ →L[ℝ] ℝ).prod
    ((t • ContinuousLinearMap.fst ℝ _ _).prod ((0 : _ →L[ℝ] ℝ).prod
      (ContinuousLinearMap.snd ℝ _ _ - ContinuousLinearMap.fst ℝ _ _))))

/-- The extension of a kernel at a point and at the distance `y.2` in the direction `y.1`, times a
power of the distance. -/
def scaledKernel (F : NearbyPair n → NearbyPair n [⋀^Fin n]→L[ℝ] ℝ)
    (z : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) × ℝ) :
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ :=
  (F (0, 1, z.1, z.2.2, z.2.1)).compContinuousLinearMap (separationLift n z.2.2)

/-- The points of a nearby pair at the scale one. -/
theorem nearbyPairMap_one (u w : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    nearbyPairMap ((0, 1, u, t, w) : NearbyPair n) = (u, u + t • w) := by
  rw [nearbyPairMap_eq]
  simp

/-- At positive distances the scaled kernel is the kernel times a power of the distance. -/
theorem scaledKernel_eq {F : NearbyPair n → NearbyPair n [⋀^Fin n]→L[ℝ] ℝ}
    (hF : IsNearbyExtension P c η F) {u w : EuclideanSpace ℝ (Fin (n + 1))} {t : ℝ}
    (hmem : ((0, 1, u, t, w) : NearbyPair n) ∈ nearbyPairDomain P c) (ht : 0 < t) :
    scaledKernel F (u, w, t) =
      t ^ n • formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (c, c) η (u, u + t • w) := by
  ext z
  rw [scaledKernel, hF.2 _ hmem one_pos ht, nearbyPairMap_one]
  have h : ∀ i, fderiv ℝ nearbyPairMap ((0, 1, u, t, w) : NearbyPair n) (separationLift n t (z i)) =
      t • z i := fun i => by
    rw [fderiv_nearbyPairMap]
    refine Prod.ext ?_ ?_
    · simp [separationLift]
    · simp [separationLift, smul_sub]
  refine Eq.trans ?_ (((formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (c, c) η
    (u, u + t • w)).toMultilinearMap.map_smul_univ (fun _ => t) z).trans ?_)
  · exact congrArg (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (c, c) η (u, u + t • w))
      (funext h)
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl

/-- The scaled kernel is smooth down to the distance zero. -/
theorem contDiffOn_scaledKernel {F : NearbyPair n → NearbyPair n [⋀^Fin n]→L[ℝ] ℝ}
    (hF : IsNearbyExtension P c η F)
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) × ℝ)}
    (hs : ∀ z ∈ s, ((0, 1, z.1, z.2.2, z.2.1) : NearbyPair n) ∈ nearbyPairDomain P c) :
    ContDiffOn ℝ ∞ (scaledKernel F) s := by
  have h1 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1)) × ℝ => ((0, 1, z.1, z.2.2, z.2.1) : NearbyPair n) := by
    fun_prop
  have h2 : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1)) × ℝ => separationLift n z.2.2 :=
    contDiff_clm_apply_iff.2 fun w => by
      show ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ×
        ℝ => ((0, 0, z.2.2 • w.1, 0, w.2 - w.1) : NearbyPair n)
      fun_prop
  exact contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
    ((hF.1.comp h1.contDiffOn hs).prodMk h2.contDiffOn)

/-- In polar coordinates about a first point near the support the integrand is smooth. -/
theorem exists_polarIntegrand (hη : IsSmoothOnTwoPoints P η)
    (ha : IsSmoothForm (𝓡∂ (n + 1)) a) (hδ : 0 < δ)
    (hball : ∀ v ∈ ball (extChartAt (𝓡∂ (n + 1)) c c) (13 * δ),
      v ∈ (extChartAt (𝓡∂ (n + 1)) c).target ∧ 0 < v 0)
    (hsupp : ∀ v ∈ ball (extChartAt (𝓡∂ (n + 1)) c c) (13 * δ),
      v ∉ closedBall (extChartAt (𝓡∂ (n + 1)) c c) δ → formInChartB (𝓡∂ (n + 1)) c a v = 0)
    (p : ℕ) :
    ∃ (S K : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ))
      (h : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) × ℝ →
        EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ),
      UniqueDiffOn ℝ S ∧ IsCompact K ∧ K ⊆ S ∧
      ContDiffOn ℝ ∞ h (ball (extChartAt (𝓡∂ (n + 1)) c c) (3 * δ) ×ˢ S) ∧
      ∀ u ∈ ball (extChartAt (𝓡∂ (n + 1)) c c) (3 * δ),
        (fun y => y.2 ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1) •
          (closedBall (extChartAt (𝓡∂ (n + 1)) c c) δ).indicator (fun v => sliceContraction p
            (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (c, c) η (u, v))
            (formInChartB (𝓡∂ (n + 1)) c a v)) (u + y.2 • y.1))
          =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).polar]
            K.indicator fun y => h (u, y) := by
  set φ := extChartAt (𝓡∂ (n + 1)) c
  set g := formInChartB (𝓡∂ (n + 1)) c a
  obtain ⟨F, hF⟩ := hη.2 c
  change IsNearbyExtension P c η F at hF
  let S : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) := (ball 0 2 ∩ {0}ᶜ) ×ˢ Ico 0 (5 * δ)
  let K : Set (EuclideanSpace ℝ (Fin (n + 1)) × ℝ) := sphere 0 1 ×ˢ Icc 0 (4 * δ)
  have hKS : K ⊆ S := fun y hy => ⟨⟨by simp [mem_sphere_zero_iff_norm.1 hy.1],
    ne_zero_of_mem_sphere one_ne_zero ⟨y.1, hy.1⟩⟩, hy.2.1, hy.2.2.trans_lt (by linarith)⟩
  have hmem : ∀ u ∈ ball (φ c) (3 * δ), ∀ y ∈ S, u + y.2 • y.1 ∈ ball (φ c) (13 * δ) := by
    intro u hu y hy
    rw [mem_ball_iff_norm] at hu ⊢
    have h1 : ‖y.1‖ < 2 := mem_ball_zero_iff.1 hy.1.1
    have h2 : ‖y.2 • y.1‖ ≤ y.2 * 2 := by
      rw [norm_smul, Real.norm_of_nonneg hy.2.1]
      exact mul_le_mul_of_nonneg_left h1.le hy.2.1
    calc ‖u + y.2 • y.1 - φ c‖ = ‖(u - φ c) + y.2 • y.1‖ := by congr 1; abel
      _ ≤ ‖u - φ c‖ + ‖y.2 • y.1‖ := norm_add_le _ _
      _ < 13 * δ := by linarith [hy.2.2]
  have hdom : ∀ z ∈ ball (φ c) (3 * δ) ×ˢ S,
      ((0, 1, z.1, z.2.2, z.2.1) : NearbyPair n) ∈ nearbyPairDomain P c := by
    rintro ⟨u, w, t⟩ ⟨hu, hy⟩
    have h1 := hball u (ball_subset_ball (by linarith) hu)
    have h2 := hball _ (hmem u hu _ hy)
    refine ⟨zero_le_one, hy.2.1, hy.1.2, h1.2.le, h2.2.le, Or.inl h1.2, ?_, ?_⟩
    · rw [nearbyPairMap_one]; exact h1.1
    · rw [nearbyPairMap_one]; exact h2.1
  refine ⟨S, K, fun z => sliceContraction p (scaledKernel F z) (g (z.1 + z.2.2 • z.2.1)),
    (isOpen_ball.inter isOpen_compl_singleton).uniqueDiffOn.prod (uniqueDiffOn_Ico 0 (5 * δ)),
    (isCompact_sphere 0 1).prod isCompact_Icc, hKS,
    contDiffOn_sliceContraction (contDiffOn_scaledKernel hF hdom)
      ((ha c).comp (by fun_prop) fun z hz => (hball _ (hmem z.1 hz.1 _ hz.2)).1),
    fun u hu => (ae_polar volume).mono fun y hy => ?_⟩
  have hy1 : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.1 hy.1
  simp only [finrank_euclideanSpace_fin, Nat.add_sub_cancel]
  by_cases hyK : y ∈ K
  · have hv := hmem u hu y (hKS hyK)
    rw [indicator_of_mem hyK,
      show ((u, y) : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) × ℝ) =
        (u, y.1, y.2) from rfl, scaledKernel_eq hF (hdom (u, y) ⟨hu, hKS hyK⟩) hy.2,
      sliceContraction_smul]
    by_cases hvδ : u + y.2 • y.1 ∈ closedBall (φ c) δ
    · rw [indicator_of_mem hvδ]
    · rw [indicator_of_notMem hvδ, hsupp _ hv hvδ, sliceContraction_zero]
  · rw [indicator_of_notMem hyK, indicator_of_notMem, smul_zero]
    intro hv
    refine hyK ⟨hy.1, hy.2.le, ?_⟩
    rw [mem_closedBall_iff_norm] at hv
    rw [mem_ball_iff_norm] at hu
    have h : y.2 = ‖y.2 • y.1‖ := by rw [norm_smul, hy1, mul_one, Real.norm_of_nonneg hy.2.le]
    rw [h]
    calc ‖y.2 • y.1‖ = ‖(u + y.2 • y.1 - φ c) - (u - φ c)‖ := by congr 1; abel
      _ ≤ ‖u + y.2 • y.1 - φ c‖ + ‖u - φ c‖ := norm_sub_le _ _
      _ ≤ 4 * δ := by linarith

/-- Near the support the image is smooth. -/
theorem contDiffOn_kernelImage_near (hη : IsSmoothOnTwoPoints P η)
    (ha : IsSmoothForm (𝓡∂ (n + 1)) a) (hδ : 0 < δ)
    (hball : ∀ v ∈ ball (extChartAt (𝓡∂ (n + 1)) c c) (13 * δ),
      v ∈ (extChartAt (𝓡∂ (n + 1)) c).target ∧ 0 < v 0)
    (hsupp : ∀ v ∈ ball (extChartAt (𝓡∂ (n + 1)) c c) (13 * δ),
      v ∉ closedBall (extChartAt (𝓡∂ (n + 1)) c c) δ → formInChartB (𝓡∂ (n + 1)) c a v = 0)
    (p : ℕ) :
    ContDiffOn ℝ ∞ (formInChartB (𝓡∂ (n + 1)) c (kernelImage η p a c δ))
      (ball (extChartAt (𝓡∂ (n + 1)) c c) (3 * δ)) := by
  obtain ⟨S, K, h, hS, hK, hKS, hh, hae⟩ := exists_polarIntegrand hη ha hδ hball hsupp p
  have hint := ParametricSetIntegral.contDiffOn_setIntegral
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).polar) (w := fun _ => 1)
    (isOpen_ball (x := extChartAt (𝓡∂ (n + 1)) c c) (ε := 3 * δ)) hS hK hKS continuousOn_const hh
  refine hint.congr fun u hu => ?_
  rw [formInChartB_kernelImage η p a c δ (hball u (ball_subset_ball (by linarith) hu)).1
    fun v hv => (hball v (closedBall_subset_ball (by linarith) hv)).1,
    ← integral_indicator isClosed_closedBall.measurableSet, integral_eq_integral_polar _ _ u,
    integral_congr_ae (hae u hu), integral_indicator hK.measurableSet]
  exact setIntegral_congr_fun hK.measurableSet fun y _ => (one_smul ℝ _).symm

/-- Near the support the integral converges absolutely. -/
theorem integrableOn_sliceContraction_near (hη : IsSmoothOnTwoPoints P η)
    (ha : IsSmoothForm (𝓡∂ (n + 1)) a) (hδ : 0 < δ)
    (hball : ∀ v ∈ ball (extChartAt (𝓡∂ (n + 1)) c c) (13 * δ),
      v ∈ (extChartAt (𝓡∂ (n + 1)) c).target ∧ 0 < v 0)
    (hsupp : ∀ v ∈ ball (extChartAt (𝓡∂ (n + 1)) c c) (13 * δ),
      v ∉ closedBall (extChartAt (𝓡∂ (n + 1)) c c) δ → formInChartB (𝓡∂ (n + 1)) c a v = 0)
    (p : ℕ) {u : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : u ∈ ball (extChartAt (𝓡∂ (n + 1)) c c) (3 * δ)) :
    IntegrableOn (fun v => sliceContraction p
      (formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (c, c) η (u, v))
      (formInChartB (𝓡∂ (n + 1)) c a v)) (closedBall (extChartAt (𝓡∂ (n + 1)) c c) δ) := by
  obtain ⟨S, K, h, -, hK, hKS, hh, hae⟩ := exists_polarIntegrand hη ha hδ hball hsupp p
  have hc : ContinuousOn (fun y => h (u, y)) K :=
    hh.continuousOn.comp (Continuous.prodMk_right u).continuousOn fun y hy => ⟨hu, hKS hy⟩
  have hint := hc.integrableOn_compact
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).polar) hK
  rw [← integrable_indicator_iff isClosed_closedBall.measurableSet,
    integrable_iff_integrable_polar _ _ u, integrable_congr (hae u hu),
    integrable_indicator_iff hK.measurableSet]
  exact hint

/-- A form smooth at a point in one chart is smooth there in the chart at the point. -/
theorem contDiffWithinAt_formInChartB_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ} {α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    {b x : M} (hb : x ∈ (extChartAt I b).source)
    (h : ContDiffWithinAt ℝ ∞ (formInChartB I b α) (range I) (extChartAt I b x)) :
    ContDiffWithinAt ℝ ∞ (formInChartB I x α) (range I) (extChartAt I x x) := by
  set z := extChartAt I x x
  have hz : z ∈ (extChartAt I x).target := mem_extChartAt_target x
  have hzr : z ∈ range I := extChartAt_target_subset_range x hz
  have hxz : (extChartAt I x).symm z = x := extChartAt_to_inv x
  have hN : (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (extChartAt I b).source ∈
      𝓝[range I] z :=
    inter_mem (extChartAt_target_mem_nhdsWithin x)
      (mem_nhdsWithin_of_mem_nhds ((continuousAt_extChartAt_symm x).preimage_mem_nhds
        (by rw [hxz]; exact (isOpen_extChartAt_source b).mem_nhds hb)))
  have heq : formInChartB I x α =ᶠ[𝓝[range I] z] fun z' =>
      (formInChartB I b α ((extChartAt I b ∘ (extChartAt I x).symm) z')).compContinuousLinearMap
        (fderivWithin ℝ (extChartAt I b ∘ (extChartAt I x).symm) (range I) z') := by
    filter_upwards [hN] with z' hz'
    have hps := (extChartAt I x).map_target hz'.1
    have e1 : (extChartAt I b).symm ((extChartAt I b ∘ (extChartAt I x).symm) z') =
        (extChartAt I x).symm z' := (extChartAt I b).left_inv hz'.2
    have e2 : fderivWithin ℝ (extChartAt I b ∘ (extChartAt I x).symm) (range I) z' =
        tangentCoordChange I x b ((extChartAt I x).symm z') := by
      rw [tangentCoordChange_def, (extChartAt I x).right_inv hz'.1]
    ext v
    simp only [formInChart_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rw [e1, e2]
    exact congrArg _ (funext fun i => (tangentCoordChange_comp
      ⟨⟨hps, hz'.2⟩, mem_extChartAt_source ((extChartAt I x).symm z')⟩).symm)
  refine ContDiffWithinAt.congr_of_eventuallyEq ?_ heq (heq.self_of_nhdsWithin hzr)
  have hsrc : z ∈ ((extChartAt I x).symm ≫ extChartAt I b).source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    exact ⟨hz, by rw [mem_preimage, hxz]; exact hb⟩
  have hφ : ContDiffWithinAt ℝ ∞ (extChartAt I b ∘ (extChartAt I x).symm) (range I) z :=
    contDiffWithinAt_ext_coord_change _ _ hsrc
  have h1 : ContDiffWithinAt ℝ ∞ (fun z' => formInChartB I b α
      ((extChartAt I b ∘ (extChartAt I x).symm) z')) (range I) z :=
    ContDiffWithinAt.comp (g := formInChartB I b α) (t := range I) z
      (by rw [Function.comp_apply, hxz]; exact h) hφ fun _ _ => mem_range_self _
  exact contDiff_alternating_compContinuousLinearMap.comp_contDiffWithinAt
    (h1.prodMk (hφ.fderivWithin_right I.uniqueDiffOn (by simp) hzr))

/-- **The image of a form which lives in a ball of interior points is smooth.** -/
theorem isSmoothForm_kernelImage (hη : IsSmoothOnTwoPoints P η) (ha : IsSmoothForm (𝓡∂ (n + 1)) a)
    (hδ : 0 < δ)
    (hball : ∀ v ∈ ball (extChartAt (𝓡∂ (n + 1)) c c) (13 * δ),
      v ∈ (extChartAt (𝓡∂ (n + 1)) c).target ∧ 0 < v 0)
    (hsupp : ∀ v ∈ ball (extChartAt (𝓡∂ (n + 1)) c c) (13 * δ),
      v ∉ closedBall (extChartAt (𝓡∂ (n + 1)) c c) δ → formInChartB (𝓡∂ (n + 1)) c a v = 0)
    (p : ℕ) : IsSmoothForm (𝓡∂ (n + 1)) (kernelImage η p a c δ) := by
  have hsub : closedBall (extChartAt (𝓡∂ (n + 1)) c c) (2 * δ) ⊆
      (extChartAt (𝓡∂ (n + 1)) c).target :=
    fun v hv => (hball v (closedBall_subset_ball (by linarith) hv)).1
  refine isSmoothForm_of_forall_contDiffWithinAt fun x => ?_
  by_cases hx : x ∈ (extChartAt (𝓡∂ (n + 1)) c).symm ''
      closedBall (extChartAt (𝓡∂ (n + 1)) c c) (2 * δ)
  · obtain ⟨v, hv, rfl⟩ := hx
    have hvb := closedBall_subset_ball (by linarith : 2 * δ < 3 * δ) hv
    refine contDiffWithinAt_formInChartB_self ((extChartAt (𝓡∂ (n + 1)) c).map_target (hsub hv)) ?_
    rw [(extChartAt (𝓡∂ (n + 1)) c).right_inv (hsub hv)]
    exact ((contDiffOn_kernelImage_near hη ha hδ hball hsupp p).contDiffAt
      (isOpen_ball.mem_nhds hvb)).contDiffWithinAt
  · exact contDiffWithinAt_kernelImage_far hη ha hδ hsub p hx

end BVBFV
