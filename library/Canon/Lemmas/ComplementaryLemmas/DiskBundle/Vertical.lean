import Canon.Lemmas.ComplementaryLemmas.DiskBundle.TotalSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Vertical tangent vectors of a disk bundle

In the local trivialisation chosen at a point `w` of the total space of a disk bundle, a tangent
vector at `w` has the coordinates `(a, ξ)`. It is vertical exactly if `a = 0`.

## Main results

* `ComplementaryLemmas.DiskBundle.mem_verticalTangentBundle_iff`: the vertical tangent vectors.
-/

open Set Filter Metric Bundle Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.DiskBundle

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {J : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {d : ℕ}
  [IsManifold J ∞ B] {Z : _root_.DiskBundle J B d} (w : Z.toFiberBundleCore.TotalSpace)

/-- The derivative of the fibre coordinate of the local trivialisation chosen at `w`. -/
theorem hasMFDerivAt_snd_localTriv : HasMFDerivAt (J.prod (𝓡 d)) (𝓡 d)
    (fun x ↦ (Z.toFiberBundleCore.localTriv (Z.indexAt w.proj) x).2) w
    (ContinuousLinearMap.snd ℝ EB (EuclideanSpace ℝ (Fin d))) := by
  have h := ((ContinuousLinearMap.snd ℝ EB (EuclideanSpace ℝ (Fin d))).hasFDerivAt.hasMFDerivAt.comp
    w (mdifferentiableAt_extChartAt (I := J.prod (𝓡 d)) (mem_chart_source _ w)).hasMFDerivAt)
  rw [mfderiv_extChartAt_self] at h
  exact h

/-- The derivative of the projection. -/
theorem hasMFDerivAt_bundleProj : HasMFDerivAt (J.prod (𝓡 d)) J
    (fun x : Z.toFiberBundleCore.TotalSpace ↦ x.proj) w
    (ContinuousLinearMap.fst ℝ EB (EuclideanSpace ℝ (Fin d))) := by
  have h0 : HasMFDerivAt (J.prod (𝓡 d)) J (fun x : Z.toFiberBundleCore.TotalSpace ↦ x.proj) w
      (mfderiv (J.prod (𝓡 d)) J (fun x : Z.toFiberBundleCore.TotalSpace ↦ x.proj) w) :=
    ((Bundle.contMDiff_proj (n := 1) _ w).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h1 := ((ContinuousLinearMap.fst ℝ EB (EuclideanSpace ℝ (Fin d))).hasFDerivAt.hasMFDerivAt.comp
    w (mdifferentiableAt_extChartAt (I := J.prod (𝓡 d)) (mem_chart_source _ w)).hasMFDerivAt)
  have h2 := (mdifferentiableAt_extChartAt (I := J) (mem_chart_source _ w.proj)).hasMFDerivAt.comp w h0
  rw [mfderiv_extChartAt_self] at h1 h2
  have h3 := hasMFDerivAt_unique h2 h1
  exact (show mfderiv (J.prod (𝓡 d)) J (fun x : Z.toFiberBundleCore.TotalSpace ↦ x.proj) w =
    ContinuousLinearMap.fst ℝ EB (EuclideanSpace ℝ (Fin d)) from h3) ▸ h0

/-- A tangent vector of a disk bundle is vertical exactly if its first coordinate is zero. -/
theorem mem_verticalTangentBundle_iff
    {v : TangentBundle (J.prod (𝓡 d)) Z.toFiberBundleCore.TotalSpace} :
    v ∈ verticalTangentBundle (J.prod (𝓡 d)) Z.toFiberBundleCore.TotalSpace J (fun x ↦ x.proj) ↔
      (show EB × EuclideanSpace ℝ (Fin d) from v.2).1 = 0 := by
  rw [verticalTangentBundle, mem_ofPred_eq, (hasMFDerivAt_bundleProj v.proj).mfderiv]
  rfl

/-- A smooth map from a vector space moves a constant vector field to a continuous family of tangent
vectors. -/
theorem continuous_tangentMap_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : V → Z.toFiberBundleCore.TotalSpace} (hG : ContMDiff 𝓘(ℝ, V) (J.prod (𝓡 d)) ∞ G) (e : V) :
    Continuous fun v : V ↦ tangentMap 𝓘(ℝ, V) (J.prod (𝓡 d)) G ⟨v, e⟩ := by
  have h := hG.continuous_tangentMap (by simp)
  refine h.comp ?_
  exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).symm.continuous.comp
    (continuous_id.prodMk continuous_const)

end ComplementaryLemmas.DiskBundle
