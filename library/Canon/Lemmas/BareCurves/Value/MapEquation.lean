/-
The linearised equation of a holomorphic curve and complex linear maps.
-/
import Canon.Lemmas.BareCurves.Linear.LinearisedEquation

/-!
# The linearised equation of the image of a curve

A map between almost complex manifolds whose differential is complex linear carries holomorphic
curves to holomorphic curves, and the linearised equation of a curve to that of its image.

## Main result

* `BareCurves.mfderiv_linearisedEquation`
-/

open Filter Set SkeinCount
open scoped Manifold ContDiff Topology

noncomputable section

namespace BareCurves

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {X' : Type*} [TopologicalSpace X']
  [ChartedSpace E' X'] [IsManifold 𝓘(ℝ, E') ∞ X'] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {φ : X' → X}

/-- A smooth map in the charts at the point `x` and at its image. -/
private def inCharts (φ : X' → X) (x : X') (z : E') : E :=
  extChartAt 𝓘(ℝ, E) (φ x) (φ ((extChartAt 𝓘(ℝ, E') x).symm z))

/-- The differential of a map. -/
private def mapDeriv (φ : X' → X) (x : X') : E' →L[ℝ] E :=
  mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x

/-- The differential of a map in charts. -/
private theorem hasFDerivAt_inCharts (hφ : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ φ) {x : X'} {z : E'}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E') x).target)
    (hz' : φ ((extChartAt 𝓘(ℝ, E') x).symm z) ∈ (extChartAt 𝓘(ℝ, E) (φ x)).source) :
    let q := (extChartAt 𝓘(ℝ, E') x).symm z
    HasFDerivAt (inCharts (E := E) φ x) ((tangentCoordChange 𝓘(ℝ, E) (φ q) (φ x) (φ q)).comp
      ((mapDeriv φ q).comp (tangentCoordChange 𝓘(ℝ, E') x q q))) z := by
  intro q
  have hq := (extChartAt 𝓘(ℝ, E') x).map_target hz
  have h1 := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, E')) (x := x) (y := q) (z := q)
    ⟨hq, mem_extChartAt_source q⟩
  have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, E') 𝓘(ℝ, E) q φ) (mapDeriv φ q)
      (range 𝓘(ℝ, E')) (extChartAt 𝓘(ℝ, E') q q) :=
    ((hφ q).mdifferentiableAt (by simp)).hasMFDerivAt.2
  have h3 := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, E)) (x := φ q) (y := φ x) (z := φ q)
    ⟨mem_extChartAt_source (φ q), hz'⟩
  rw [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h1 h2 h3
  rw [(extChartAt 𝓘(ℝ, E') x).right_inv hz] at h1
  have h4 : (extChartAt 𝓘(ℝ, E') q ∘ (extChartAt 𝓘(ℝ, E') x).symm) z = extChartAt 𝓘(ℝ, E') q q :=
    rfl
  have h5 : writtenInExtChartAt 𝓘(ℝ, E') 𝓘(ℝ, E) q φ (extChartAt 𝓘(ℝ, E') q q) =
      extChartAt 𝓘(ℝ, E) (φ q) (φ q) := by simp [writtenInExtChartAt]
  have h6 := (HasFDerivAt.comp (extChartAt 𝓘(ℝ, E') q q) (h5 ▸ h3) h2).comp z h1
  refine h6.congr_of_eventuallyEq ?_
  have h7 : ContinuousAt (extChartAt 𝓘(ℝ, E') x).symm z := continuousAt_extChartAt_symm'' hz
  filter_upwards [h7.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E')) q),
    (hφ.continuous.continuousAt.comp h7).preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (φ q))] with y hy hy'
  simp only [Function.comp_apply, writtenInExtChartAt, inCharts]
  rw [(extChartAt 𝓘(ℝ, E') q).left_inv hy]
  exact congrArg _ ((extChartAt 𝓘(ℝ, E) (φ q)).left_inv hy').symm

variable {J' : ∀ x : X', TangentSpace 𝓘(ℝ, E') x →L[ℝ] TangentSpace 𝓘(ℝ, E') x}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {u : S → X'} {w : S → E'}

/-- **The linearised equation of the image of a curve.** A map whose differential is complex linear
carries the linearised equation of a holomorphic curve to that of its image. -/
theorem mfderiv_linearisedEquation (hφ : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ φ)
    (hJ' : IsAlmostComplexStructure J') (hJ : IsAlmostComplexStructure J)
    (h : ∀ x v, mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x (J' x v) = J (φ x) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ x v))
    (hu : ∀ p v, curveDeriv (E := E') u p (turn v) = structureAt J' (u p) (curveDeriv u p v))
    (hw : IsSmoothAlong u w) (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ (u p) (linearisedEquation J' u w p v) : E) =
      linearisedEquation J (φ ∘ u) (fun q => mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) φ (u q) (w q)) p v := by
  have hx := mem_extChartAt_source (I := 𝓘(ℝ, E')) (u p)
  have hx₀ := mem_extChartAt_source (I := 𝓘(ℝ, E)) (φ (u p))
  set y := extChartAt 𝓘(ℝ, E') (u p) (u p) with hy
  set F : E' → E := inCharts φ (u p)
  set H : E' →L[ℝ] E' →L[ℝ] E := fderiv ℝ (fderiv ℝ F) y
  set N := structureInChart J' (u p) with hN
  set N₀ := structureInChart J (φ (u p)) with hN₀
  have hFs : ContDiffAt ℝ ∞ F y := by
    have h1 := (contMDiffAt_iff.1 (hφ (u p))).2
    rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h1
    exact h1
  have hFe : ∀ᶠ z in 𝓝 y, z ∈ (extChartAt 𝓘(ℝ, E') (u p)).target ∧
      φ ((extChartAt 𝓘(ℝ, E') (u p)).symm z) ∈ (extChartAt 𝓘(ℝ, E) (φ (u p))).source := by
    have h1 : φ ((extChartAt 𝓘(ℝ, E') (u p)).symm y) = φ (u p) :=
      congrArg φ ((extChartAt 𝓘(ℝ, E') (u p)).left_inv hx)
    have h3 : (extChartAt 𝓘(ℝ, E) (φ (u p))).source ∈
        𝓝 (φ ((extChartAt 𝓘(ℝ, E') (u p)).symm y)) := by
      rw [h1]
      exact extChartAt_source_mem_nhds (φ (u p))
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, E')) (u p),
      (hφ.continuous.continuousAt.comp (continuousAt_extChartAt_symm (u p))).preimage_mem_nhds
        h3] with z hz hz'
    exact ⟨hz, hz'⟩
  have hFd : HasFDerivAt F (fderiv ℝ F y) y := (hFs.differentiableAt (by simp)).hasFDerivAt
  have hFy : F y = extChartAt 𝓘(ℝ, E) (φ (u p)) (φ (u p)) :=
    congrArg (fun x => extChartAt 𝓘(ℝ, E) (φ (u p)) (φ x)) ((extChartAt 𝓘(ℝ, E') (u p)).left_inv hx)
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := by norm_cast
  have hsymm (a b) : H a b = H b a :=
    (hFs.isSymmSndFDerivAt (by simpa [minSmoothness_of_isRCLikeNormedField] using h2)).eq a b
  have hdF : HasFDerivAt (fderiv ℝ F) H y :=
    ((hFs.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by norm_num)).hasFDerivAt
  have hNd : HasFDerivAt N (fderiv ℝ N y) y :=
    ((contDiffAt_structureInChart hJ' hx).differentiableAt (by simp)).hasFDerivAt
  have hN₀d : HasFDerivAt N₀ (fderiv ℝ N₀ (F y)) (F y) := by
    rw [hFy]
    exact ((contDiffAt_structureInChart hJ hx₀).differentiableAt (by simp)).hasFDerivAt
  -- the differential in charts is complex linear
  have hlin {z : E'} (hz : z ∈ (extChartAt 𝓘(ℝ, E') (u p)).target ∧
      φ ((extChartAt 𝓘(ℝ, E') (u p)).symm z) ∈ (extChartAt 𝓘(ℝ, E) (φ (u p))).source) (b : E') :
      fderiv ℝ F z (N z b) = N₀ (F z) (fderiv ℝ F z b) := by
    obtain ⟨hz, hz'⟩ := hz
    have h1 := mem_extChartAt_source (I := 𝓘(ℝ, E')) ((extChartAt 𝓘(ℝ, E') (u p)).symm z)
    have h3 := mem_extChartAt_source (I := 𝓘(ℝ, E)) (φ ((extChartAt 𝓘(ℝ, E') (u p)).symm z))
    have h4 := (extChartAt 𝓘(ℝ, E') (u p)).map_target hz
    have h5 : (extChartAt 𝓘(ℝ, E) (φ (u p))).symm (F z) =
      φ ((extChartAt 𝓘(ℝ, E') (u p)).symm z) := (extChartAt 𝓘(ℝ, E) (φ (u p))).left_inv hz'
    rw [(hasFDerivAt_inCharts hφ hz hz').fderiv]
    simp only [hN, hN₀, structureInChart, h5, ContinuousLinearMap.comp_apply]
    rw [tangentCoordChange_comp ⟨⟨h1, h4⟩, h1⟩, tangentCoordChange_self h1,
      tangentCoordChange_comp ⟨⟨h3, hz'⟩, h3⟩, tangentCoordChange_self h3]
    exact congrArg _ (h _ _)
  -- this is differentiated
  have key (a b : E') : fderiv ℝ F y (fderiv ℝ N y a b) + H a (N y b) =
      N₀ (F y) (H a b) + fderiv ℝ N₀ (F y) (fderiv ℝ F y a) (fderiv ℝ F y b) := by
    have h3 := hdF.clm_apply (hNd.clm_apply (hasFDerivAt_const b y))
    have h4 := (hN₀d.comp y hFd).clm_apply (hdF.clm_apply (hasFDerivAt_const b y))
    have h5 : (fun z => fderiv ℝ F z (N z b)) =ᶠ[𝓝 y] fun z => N₀ (F z) (fderiv ℝ F z b) :=
      hFe.mono fun z hz => hlin hz b
    simpa using congrArg (fun L : E' →L[ℝ] E => L a) (h3.unique (h4.congr_of_eventuallyEq h5))
  -- the curve and the field in the charts
  have hus := (contMDiff_field_iff.1 hw p).1.mdifferentiableAt (by simp)
  have hc : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, E') (fun q => extChartAt 𝓘(ℝ, E') (u p) (u q)) p
      (curveDeriv (E := E') u p) := by
    have h3 := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E'))
      (mem_chart_source _ (u p))).hasMFDerivAt.comp p hus.hasMFDerivAt
    rw [mfderiv_extChartAt_self] at h3
    exact h3
  have hs := FurtherProofs.OoguriVafa.hasMFDerivAt_fderiv_apply hc
    ((contMDiff_field_iff.1 hw p).2.mdifferentiableAt (by simp)).hasMFDerivAt hdF
  have hQ (a : E') : fderiv ℝ F y a = mapDeriv φ (u p) a := by
    have h3 := hFe.self_of_nhds
    rw [(hasFDerivAt_inCharts hφ h3.1 h3.2).fderiv]
    simp only [ContinuousLinearMap.comp_apply, hy, (extChartAt 𝓘(ℝ, E') (u p)).left_inv hx,
      tangentCoordChange_self hx, tangentCoordChange_self hx₀]
  have hDs : alongDeriv (E := E) (φ ∘ u) (fun q => mapDeriv φ (u q) (w q)) p =
      (fderiv ℝ F y).comp (alongDeriv u w p) + (H.comp (curveDeriv (E := E') u p)).flip
        (tangentCoordChange 𝓘(ℝ, E') (u p) (u p) (u p) (w p)) := by
    refine (hs.congr_of_eventuallyEq ?_).mfderiv
    filter_upwards [hus.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (u p)).mem_nhds hx), hc.1.eventually hFe] with q hq hq'
    have h3 := mem_extChartAt_source (I := 𝓘(ℝ, E')) (u q)
    rw [(hasFDerivAt_inCharts hφ hq'.1 hq'.2).fderiv]
    simp only [ContinuousLinearMap.comp_apply, (extChartAt 𝓘(ℝ, E') (u p)).left_inv hq,
      Function.comp_apply]
    rw [tangentCoordChange_comp ⟨⟨h3, hq⟩, h3⟩, tangentCoordChange_self h3]
  have hDc : curveDeriv (E := E) (φ ∘ u) p = (mapDeriv φ (u p)).comp (curveDeriv u p) :=
    mfderiv_comp p ((hφ (u p)).mdifferentiableAt (by simp)) hus
  have hN0 : N y = structureAt J' (u p) := structureInChart_self _
  have hN₀0 : N₀ (F y) = structureAt J (φ (u p)) := by
    rw [hFy]
    exact structureInChart_self _
  have hk := key (w p) (curveDeriv u p (turn v))
  have hJJ : N y (curveDeriv u p (turn v)) = -curveDeriv u p v := by
    rw [hN0, hu]
    exact congrArg (fun L : E' →L[ℝ] E' => L (curveDeriv u p v)) (hJ'.comp_self (u p))
  rw [hJJ, map_neg, hFy] at hk
  have hlin0 := hlin hFe.self_of_nhds
  rw [hFy] at hlin0
  change mapDeriv φ (u p) (linearisedEquation J' u w p v) =
    linearisedEquation J (φ ∘ u) (fun q => mapDeriv φ (u q) (w q)) p v
  rw [← hQ, linearisedEquation, linearisedEquation, hDs, hDc, Function.comp_apply, ← hN, ← hN₀,
    ← hy, ← hN0, ← hN₀0, hFy]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, map_add,
    tangentCoordChange_self hx, ← hQ, hsymm _ (w p), ← hlin0]
  linear_combination (norm := abel) hk

end BareCurves
