/-
Critical points and second derivatives under local diffeomorphisms.
-/
import Canon.Bridge.Proofs.Sutured.InteriorMorseTransfer
import Canon.Lemmas.Analysis.SecondDerivative
import Canon.Lemmas.Manifold.MorseInvariance

/-!
# Critical points under local diffeomorphisms

A function on a manifold, read through a local diffeomorphism, has its critical points at the points
that go to critical points, and its second derivative there is the second derivative of the function
at the images of the vectors.

## Main results

* `MorseTransfer.isCriticalPoint_comp_iff`: the critical points;
* `MorseTransfer.chartHessian_comp`: the second derivative in charts.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace MorseTransfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {φ : M → N} {g : N → ℝ} {x : M}

/-- Critical points correspond under a local diffeomorphism. -/
theorem isCriticalPoint_comp_iff (hφ : IsLocalDiffeomorphAt I J ∞ φ x)
    (hg : MDifferentiableAt J 𝓘(ℝ, ℝ) g (φ x)) :
    Canon.IsCriticalPoint I (g ∘ φ) x ↔ Canon.IsCriticalPoint J g (φ x) := by
  have hd : MDifferentiableAt I J φ x := hφ.mdifferentiableAt (by simp)
  rw [Canon.IsCriticalPoint, Canon.IsCriticalPoint, mfderiv_comp x hg hd]
  refine ⟨fun h => ⟨hg, ContinuousLinearMap.ext fun w => ?_⟩, fun h => ⟨hg.comp x hd, ?_⟩⟩
  · obtain ⟨u, rfl⟩ := (hφ.mfderivToContinuousLinearEquiv (by simp)).surjective w
    exact DFunLike.congr_fun h.2 u
  · rw [h.2]
    exact ContinuousLinearMap.zero_comp _

/-- At an interior critical point the second derivative is carried by the differential. -/
theorem chartHessian_comp (hφ : IsLocalDiffeomorphAt I J ∞ φ x) (hx : J.IsInteriorPoint (φ x))
    (hg : ContMDiffAt J 𝓘(ℝ, ℝ) 2 g (φ x)) (hc : Canon.IsCriticalPoint J g (φ x)) (u v : E) :
    Canon.chartHessian I (g ∘ φ) x u v =
      Canon.chartHessian J g (φ x) (mfderiv I J φ x u) (mfderiv I J φ x v) := by
  have hI := Manifold.range_mem_nhds_of_isInteriorPoint ((hφ.isInteriorPoint_iff (by simp)).2 hx)
  have hJ := Manifold.range_mem_nhds_of_isInteriorPoint hx
  have hp : writtenInExtChartAt I J x φ (extChartAt I x x) = extChartAt J (φ x) (φ x) := by
    simp [writtenInExtChartAt]
  have hφ' : ContDiffAt ℝ 2 (writtenInExtChartAt I J x φ) (extChartAt I x x) :=
    ((contMDiffAt_iff.1 hφ.contMDiffAt).2.contDiffAt hI).of_le (by norm_cast)
  have hg' : ContDiffAt ℝ 2 (g ∘ (extChartAt J (φ x)).symm) (extChartAt J (φ x) (φ x)) :=
    (contMDiffAt_iff.1 hg).2.contDiffAt hJ
  have h0 : fderiv ℝ (g ∘ (extChartAt J (φ x)).symm) (extChartAt J (φ x) (φ x)) = 0 := by
    rw [← fderivWithin_of_mem_nhds hJ]
    exact (hc.1.mfderiv).symm.trans hc.2
  have hd : fderiv ℝ (writtenInExtChartAt I J x φ) (extChartAt I x x) = mfderiv I J φ x := by
    rw [← fderivWithin_of_mem_nhds hI]
    exact (hφ.mdifferentiableAt (by simp)).mfderiv.symm
  have hcomp : (g ∘ φ) ∘ (extChartAt I x).symm =ᶠ[𝓝 (extChartAt I x x)]
      (g ∘ (extChartAt J (φ x)).symm) ∘ writtenInExtChartAt I J x φ := by
    have h := (Manifold.tendsto_extChartAt_symm (I := I) x).eventually
      (hφ.contMDiffAt.continuousAt.eventually (extChartAt_source_mem_nhds (I := J) (φ x)))
    filter_upwards [h] with y hy
    simp only [Function.comp_apply, writtenInExtChartAt]
    rw [(extChartAt J (φ x)).left_inv hy]
  have key := SecondDerivative.fderiv_fderiv_comp hφ' (hp ▸ hg') (hp ▸ h0) u v
  rw [hp, hd] at key
  exact (DFunLike.congr_fun (DFunLike.congr_fun hcomp.fderiv.fderiv_eq u) v).trans key

end MorseTransfer
