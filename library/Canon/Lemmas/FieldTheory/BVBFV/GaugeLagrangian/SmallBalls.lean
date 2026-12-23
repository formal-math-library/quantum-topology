/-
Small balls in charts, and the image of a form at the boundary.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GaugeLagrangian.KernelCoefficient
import Canon.Lemmas.FieldTheory.BVBFV.CohomologyPairing

/-!
# The image under a kernel of a form in a small ball

Every interior point has a ball in its chart which is small enough for the image of a form under a
kernel to be smooth, and the image vanishes on a part of the boundary if the kernel does.

## Main results

* `BVBFV.pullback_kernelImage_eq_zero`: the image vanishes on the part of the boundary where the
  kernel vanishes in its first point.
* `BVBFV.exists_chartBall`: the small balls.
-/

open MeasureTheory Metric Set Filter Module Manifold
open QuantisationTheory.BVBFV (frameSign_chartBasis_eventuallyEq standardFrame standardFrame_apply)
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {η : P.PairForm n} {r p : ℕ} {a : P.PointForm r}
  {c : P.M} {δ : ℝ}

/-- The image vanishes on the part of the boundary where the kernel vanishes in its first point. -/
theorem pullback_kernelImage_eq_zero {z : P.N}
    (hη : ∀ y : P.M, P.incl z ≠ y → ∀ (u : Fin n → TangentSpace (𝓡 n) z)
      (w : Fin n → TangentSpace (𝓡∂ (n + 1)) y),
      η (P.incl z, y) (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i), w i)) = 0)
    (hball : ∀ v ∈ closedBall (extChartAt (𝓡∂ (n + 1)) c c) δ,
      v ∈ (extChartAt (𝓡∂ (n + 1)) c).target ∧ 0 < v 0) :
    pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (kernelImage η p a c δ) z = 0 := by
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z
  set f := fun v => sliceContraction p (kernelReading η c (P.incl z) v)
    (formInChartB (𝓡∂ (n + 1)) c a v)
  refine ContinuousAlternatingMap.ext fun w => ?_
  show (∫ v in closedBall (extChartAt (𝓡∂ (n + 1)) c c) δ ∩ (extChartAt (𝓡∂ (n + 1)) c).target,
    f v) (⇑L ∘ w) = 0
  rw [inter_eq_left.2 fun v hv => (hball v hv).1]
  by_cases hf : IntegrableOn f (closedBall (extChartAt (𝓡∂ (n + 1)) c c) δ)
  swap
  · rw [integral_undef hf]
    rfl
  refine ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin (n + 1))) ℝ
    (⇑L ∘ w)).integral_comp_comm hf).symm.trans ?_
  refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
  have hne : P.incl z ≠ (extChartAt (𝓡∂ (n + 1)) c).symm v := fun h => by
    have h1 := isInteriorPoint_symm_of_pos (hball v hv).1 (hball v hv).2
    rw [← h] at h1
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 h1
      (P.isBoundary.2.2.1.le (mem_range_self z))
  have h0 : (kernelReading η c (P.incl z) v).compContinuousLinearMap
      (L.prodMap (ContinuousLinearMap.id ℝ _)) = 0 :=
    ContinuousAlternatingMap.ext fun w => hη _ hne (fun i => (w i).1) fun i =>
      tangentCoordChange (𝓡∂ (n + 1)) c ((extChartAt (𝓡∂ (n + 1)) c).symm v)
        ((extChartAt (𝓡∂ (n + 1)) c).symm v) (w i).2
  have h1 := sliceContraction_comp_fst (p := p) (kernelReading η c (P.incl z) v)
    (formInChartB (𝓡∂ (n + 1)) c a v) L
  rw [h0, ← zero_smul ℝ (0 : _ [⋀^Fin n]→L[ℝ] ℝ), sliceContraction_smul, zero_smul] at h1
  exact DFunLike.congr_fun h1 w

variable (P) in
/-- **Small balls.** A ball about an interior point lies in the chart, off the boundary, and the
frame of the chart has one sign there. -/
theorem exists_chartBall (hc : (𝓡∂ (n + 1)).IsInteriorPoint c) :
    ∃ δ > 0, (∀ v ∈ ball (extChartAt (𝓡∂ (n + 1)) c c) (13 * δ),
        v ∈ (extChartAt (𝓡∂ (n + 1)) c).target ∧ 0 < v 0) ∧
      ∀ v ∈ closedBall (extChartAt (𝓡∂ (n + 1)) c c) δ,
        frameSignAt P c v = frameSignAt P c (extChartAt (𝓡∂ (n + 1)) c c) := by
  set φ := extChartAt (𝓡∂ (n + 1)) c
  have h1 : ∀ᶠ v in 𝓝 (φ c), v ∈ φ.target ∧ 0 < v 0 := by
    filter_upwards [isOpen_interior.mem_nhds (ModelWithCorners.isInteriorPoint_iff.1 hc)] with v hv
    refine ⟨interior_subset hv, ?_⟩
    have := interior_mono (extChartAt_target_subset_range c) hv
    rwa [interior_range_modelWithCornersEuclideanHalfSpace] at this
  have h2 : ∀ᶠ v in 𝓝 (φ c), frameSignAt P c v = frameSignAt P c (φ c) := by
    have h := frameSign_chartBasis_eventuallyEq P.orientation (standardFrame n)
      (φ.map_target (mem_extChartAt_target c))
    simp only [standardFrame_apply] at h
    exact (continuousAt_extChartAt_symm c).eventually h
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  refine ⟨ε / 13, by positivity, fun v hv => (h v (by convert hv using 2; ring)).1, fun v hv =>
    (h v (closedBall_subset_ball (by linarith) hv)).2⟩

end BVBFV
