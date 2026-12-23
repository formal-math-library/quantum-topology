/-
Smooth forms on pairs of points, as forms on the blown-up two-point space.
-/
import Canon.FieldTheory.BVBFV.GaugeFixing
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.PairSmooth
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Basic
import Canon.Lemmas.Manifold.BoundaryKernel.Puncture
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold.Integral.SupportParametrization

/-!
# Smooth corrections of a kernel

A smooth form on pairs of points is smooth on the blown-up two-point space and its integrals over
small spheres tend to zero, so that subtracting it from a kernel keeps smoothness and normalisation.

## Main results

* `BVBFV.isSmoothOnTwoPoints_of_isSmoothForm`: smooth forms are smooth on two points.
* `BVBFV.IsSmoothOnTwoPoints.sub`: differences.
* `BVBFV.tendsto_integral_spherePair_zero`: the integrals of a smooth form over small spheres.
* `BVBFV.tendsto_integral_spherePair_sub`: the normalisation of a corrected kernel.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- A smooth form on pairs is smooth on the blown-up two-point space. -/
theorem isSmoothOnTwoPoints_of_isSmoothForm {q : ℕ} {γ : P.PairForm q}
    (hγ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ) :
    IsSmoothOnTwoPoints P γ := by
  refine ⟨fun x₀ => (hγ x₀).mono inter_subset_left, fun x₀ => ⟨fun c =>
    (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀) γ
      (nearbyPairMap c)).compContinuousLinearMap (fderiv ℝ nearbyPairMap c), ?_,
    fun c _ _ _ => rfl⟩⟩
  have hmaps : MapsTo nearbyPairMap (nearbyPairDomain P x₀)
      (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x₀, x₀)).target := by
    rintro c ⟨-, -, -, -, -, -, h1, h2⟩
    rw [extChartAt_prod]
    exact ⟨h1, h2⟩
  exact Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
    (((hγ (x₀, x₀)).comp contDiff_nearbyPairMap.contDiffOn hmaps).prodMk
      (contDiff_nearbyPairMap.fderiv_right (by simp)).contDiffOn)

/-- Differences of forms smooth on the blown-up two-point space. -/
theorem IsSmoothOnTwoPoints.sub {q : ℕ} {η η' : P.PairForm q} (h : IsSmoothOnTwoPoints P η)
    (h' : IsSmoothOnTwoPoints P η') : IsSmoothOnTwoPoints P (η - η') := by
  refine ⟨fun x₀ => ?_, fun x₀ => ?_⟩
  · rw [Manifold.formInChart_sub]
    exact (h.1 x₀).sub (h'.1 x₀)
  · obtain ⟨F, hF, hFe⟩ := h.2 x₀
    obtain ⟨F', hF', hFe'⟩ := h'.2 x₀
    refine ⟨F - F', hF.sub hF', fun c hc ht hr => ?_⟩
    rw [Manifold.formInChart_sub, Pi.sub_apply, hFe c hc ht hr, hFe' c hc ht hr]
    ext v
    rfl

/-- About an interior point there is a ball in the interior of the chart. -/
theorem exists_closedBall_subset_interior_target {y : P.M}
    (hy : (𝓡∂ (n + 1)).IsInteriorPoint y) :
    ∃ R > 0, Metric.closedBall (extChartAt (𝓡∂ (n + 1)) y y) R ⊆
      interior (extChartAt (𝓡∂ (n + 1)) y).target := by
  have h1 : range (𝓡∂ (n + 1)) ∈ 𝓝 (extChartAt (𝓡∂ (n + 1)) y y) :=
    mem_interior_iff_mem_nhds.1 hy
  have h2 : (extChartAt (𝓡∂ (n + 1)) y).target ∈ 𝓝 (extChartAt (𝓡∂ (n + 1)) y y) := by
    have := extChartAt_target_mem_nhdsWithin (I := 𝓡∂ (n + 1)) y
    rwa [nhdsWithin_eq_nhds.2 h1] at this
  exact Metric.nhds_basis_closedBall.mem_iff.1 (interior_mem_nhds.2 h2)

/-- The small spheres of first points are smooth and avoid the diagonal. -/
theorem eventually_contMDiff_spherePair {y : P.M} (hy : (𝓡∂ (n + 1)).IsInteriorPoint y) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ContMDiff (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞ (spherePair P y r) ∧
        ∀ u, (spherePair P y r u).1 ≠ (spherePair P y r u).2 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  obtain ⟨R, hR, hball⟩ := exists_closedBall_subset_interior_target hy
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  set e := extChartAt (𝓡∂ (n + 1)) y
  have hmem : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      e y + r • (u : EuclideanSpace ℝ (Fin (n + 1))) ∈ e.target := fun u =>
    interior_subset (hball (by
      simp [e, norm_smul, abs_of_pos hr.1, hr.2.le, norm_eq_of_mem_sphere u]))
  refine ⟨((contMDiffOn_extChartAt_symm y).comp_contMDiff
    ((contDiff_const.add (contDiff_id.const_smul r)).contMDiff.comp contMDiff_coe_sphere)
      hmem).prodMk contMDiff_const, fun u h => ?_⟩
  have h' := congrArg e h
  rw [show (spherePair P y r u).1 =
      e.symm (e y + r • (u : EuclideanSpace ℝ (Fin (n + 1)))) from rfl,
    e.right_inv (hmem u), show (spherePair P y r u).2 = y from rfl, add_eq_left,
    smul_eq_zero] at h'
  exact ne_zero_of_mem_unit_sphere u (h'.resolve_left hr.1.ne')

/-- The integrals of a smooth form over small spheres of first points tend to zero. -/
theorem tendsto_integral_spherePair_zero {γ : P.PairForm n}
    (hγ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ) {y : P.M}
    (hy : (𝓡∂ (n + 1)).IsInteriorPoint y) :
    Tendsto (fun r => chartSign P y * Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
      (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) γ))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨R, hR, hball⟩ := exists_closedBall_subset_interior_target hy
  have hι : ContMDiff (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ∞
      fun x : P.M => (x, y) := contMDiff_id.prodMk contMDiff_const
  have h := (Manifold.BoundaryKernel.tendsto_integral_sphere hR hball
    (hγ.pullback hι)).const_mul (chartSign P y)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_contMDiff_spherePair hy] with r hr
  refine congrArg (chartSign P y * Manifold.integral (𝓡 n) (Manifold.sphereOrientation n) ·) ?_
  funext u
  refine ContinuousAlternatingMap.ext fun w => ?_
  have hg := (contMDiff_fst.comp hr.1).mdifferentiableAt (x := u) (by simp)
  exact (DFunLike.congr_fun (Manifold.BoundaryKernel.pullback_comp_apply
    (hι.mdifferentiableAt (by simp)) hg γ) w).symm

/-- Subtracting a smooth form keeps the normalisation on small spheres. -/
theorem tendsto_integral_spherePair_sub {η γ : P.PairForm n} (hη : IsSmoothOnTwoPoints P η)
    (hγ : Manifold.IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ) {y : P.M}
    (hy : (𝓡∂ (n + 1)).IsInteriorPoint y)
    (h : Tendsto (fun r => chartSign P y * Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
      (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) η))
      (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun r => chartSign P y * Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
      (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P y r) (η - γ)))
      (𝓝[>] 0) (𝓝 1) := by
  have h2 := h.sub (tendsto_integral_spherePair_zero hγ hy)
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_contMDiff_spherePair hy] with r hr
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set g := spherePair P y r
  have hA : Manifold.IsSmoothForm (𝓡 n) (Manifold.pullback (𝓡 n) II g η) :=
    Manifold.isSmoothForm_of_forall_contDiffWithinAt fun u =>
      Manifold.contDiffWithinAt_formInChart_pullback (Eventually.of_forall fun u' => hr.1 u')
        (hη.contDiffWithinAt _ (hr.2 u))
  have hd : ∀ u, Manifold.pullback (𝓡 n) II g η u =
      Manifold.pullback (𝓡 n) II g (η - γ) u + Manifold.pullback (𝓡 n) II g γ u := fun u => by
    ext w
    simp [Manifold.pullback_apply]
  have hB : Manifold.IsSmoothForm (𝓡 n) (Manifold.pullback (𝓡 n) II g (η - γ)) := by
    have := hA.sub (hγ.pullback hr.1)
    convert this using 1
    funext u
    rw [Pi.sub_apply, hd u, add_sub_cancel_right]
  have hadd := Manifold.integral_add_of_continuousInCharts (I := 𝓡 n)
    (Manifold.sphereOrientation n) hB.continuousInCharts (hγ.pullback hr.1).continuousInCharts
    finrank_euclideanSpace_fin.symm
  rw [show Manifold.pullback (𝓡 n) II g η = fun u => Manifold.pullback (𝓡 n) II g (η - γ) u +
    Manifold.pullback (𝓡 n) II g γ u from funext hd, hadd]
  ring

end BVBFV
