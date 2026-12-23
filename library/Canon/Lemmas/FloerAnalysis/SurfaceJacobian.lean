/-
The sign of the Jacobian determinant of smooth maps between Riemann surfaces.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# The sign of the Jacobian determinant on Riemann surfaces

A smooth map between Riemann surfaces preserves orientation at a point when its real derivative,
read in the complex charts there, has positive determinant.  The complex charts preserve
orientation in this sense, so the condition may be checked in any of them; it passes to
composites and to inverses, and it is open.

## Main results

* `FloerAnalysis.det_mfderiv_chartAt_pos`, `FloerAnalysis.det_mfderiv_chartAt_symm_pos`: charts
  preserve orientation.
* `FloerAnalysis.det_mfderiv_comp`: the chain rule for the determinant.
* `FloerAnalysis.det_mfderiv_pos_of_leftInverse`: an inverse preserves orientation.
* `FloerAnalysis.eventually_det_mfderiv_pos`: preserving orientation is an open condition.
* `FloerAnalysis.exists_openPartialHomeomorph_of_det_pos`: an injective orientation preserving
  map of an open set is a diffeomorphism onto an open set.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-- An injective complex linear map of the plane has positive real determinant. -/
theorem det_restrictScalars_pos (L : ℂ →L[ℂ] ℂ) (h : L 1 ≠ 0) :
    0 < (L.restrictScalars ℝ).det := by
  show 0 < LinearMap.det (L.toLinearMap.restrictScalars ℝ)
  rw [LinearMap.det_restrictScalars, LinearMap.det_ring, Algebra.norm_complex_apply,
    Complex.normSq_pos]
  exact h

/-- The determinant of a composite of endomorphisms of the plane is the product. -/
theorem det_comp_clm (L L' : ℂ →L[ℝ] ℂ) : (L.comp L').det = L.det * L'.det :=
  LinearMap.det_comp _ _

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
  {S'' : Type*} [TopologicalSpace S''] [ChartedSpace ℂ S''] [RiemannSurface S'']

/-- A change of complex coordinates has positive real determinant. -/
theorem det_tangentCoordChange_pos {x y z : S}
    (hx : z ∈ (extChartAt 𝓘(ℝ, ℂ) x).source) (hy : z ∈ (extChartAt 𝓘(ℝ, ℂ) y).source) :
    0 < (tangentCoordChange 𝓘(ℝ, ℂ) x y z).det := by
  have hℝ := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, ℂ)) (x := x) (y := y) (z := z)
    ⟨hx, hy⟩
  have hx' : z ∈ (extChartAt 𝓘(ℂ) x).source := by simpa using hx
  have hy' : z ∈ (extChartAt 𝓘(ℂ) y).source := by simpa using hy
  have hℂ := (hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ))
    (x := x) (y := y) (z := z) ⟨hx', hy'⟩).restrictScalars ℝ
  simp only [modelWithCornersSelf_coe, Set.range_id, hasFDerivWithinAt_univ] at hℝ hℂ
  rw [hℝ.unique hℂ]
  refine det_restrictScalars_pos _ fun h => ?_
  have h1 := tangentCoordChange_comp (I := 𝓘(ℂ)) (w := x) (x := y) (y := x) (z := z) (v := (1 : ℂ))
    ⟨⟨hx', hy'⟩, hx'⟩
  rw [h, map_zero, tangentCoordChange_self hx'] at h1
  exact one_ne_zero h1.symm

/-- The charts of a Riemann surface preserve orientation. -/
theorem det_mfderiv_chartAt_pos {y q : S} (hq : q ∈ (chartAt ℂ y).source) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ y) q : ℂ →L[ℝ] ℂ).det := by
  rw [mfderiv_chartAt_eq_tangentCoordChange hq]
  exact det_tangentCoordChange_pos (mem_extChartAt_source q) (by simpa using hq)

omit [RiemannSurface S] [RiemannSurface S'] [RiemannSurface S''] in
/-- **The chain rule for the determinant.** -/
theorem det_mfderiv_comp {g : S' → S''} {f : S → S'} {x : S}
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (f x))
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g ∘ f) x : ℂ →L[ℝ] ℂ).det =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (f x) : ℂ →L[ℝ] ℂ).det *
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det := by
  rw [mfderiv_comp x hg hf]
  exact det_comp_clm _ _

/-- The inverses of the charts of a Riemann surface preserve orientation. -/
theorem det_mfderiv_chartAt_symm_pos {y : S} {z : ℂ} (hz : z ∈ (chartAt ℂ y).target) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ y).symm z : ℂ →L[ℝ] ℂ).det := by
  set φ := chartAt ℂ y with hφ
  have h := det_mfderiv_comp (g := φ) (f := φ.symm) (x := z)
    (mdifferentiableAt_atlas (chart_mem_atlas ℂ y) (φ.map_target hz))
    (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ y) hz)
  have he : φ ∘ φ.symm =ᶠ[𝓝 z] id :=
    eventually_of_mem (φ.open_target.mem_nhds hz) fun w hw => φ.right_inv hw
  rw [he.mfderiv_eq, mfderiv_id] at h
  have h1 : (ContinuousLinearMap.id ℝ ℂ).det = 1 := by simp [ContinuousLinearMap.det]
  have h2 : (1 : ℝ) = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm z) : ℂ →L[ℝ] ℂ).det *
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm z : ℂ →L[ℝ] ℂ).det := h1.symm.trans h
  exact pos_of_mul_pos_right (h2 ▸ one_pos) (det_mfderiv_chartAt_pos (φ.map_target hz)).le

omit [RiemannSurface S] [RiemannSurface S'] in
/-- A left inverse near a point of a map that preserves orientation there preserves it at the
image. -/
theorem det_mfderiv_pos_of_leftInverse {g : S' → S} {f : S → S'} {x : S}
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (f x))
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) (he : g ∘ f =ᶠ[𝓝 x] id)
    (hd : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (f x) : ℂ →L[ℝ] ℂ).det := by
  have h := det_mfderiv_comp hg hf
  rw [he.mfderiv_eq, mfderiv_id] at h
  have h1 : (ContinuousLinearMap.id ℝ ℂ).det = 1 := by simp [ContinuousLinearMap.det]
  have h2 : (1 : ℝ) = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (f x) : ℂ →L[ℝ] ℂ).det *
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det := h1.symm.trans h
  exact pos_of_mul_pos_left (h2 ▸ one_pos) hd.le

/-- Preserving orientation is an open condition. -/
theorem eventually_det_mfderiv_pos {f : S → S'} {x : S}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f y)
    (hd : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det) :
    ∀ᶠ y in 𝓝 x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f y : ℂ →L[ℝ] ℂ).det := by
  set φ := chartAt ℂ x with hφ
  set ψ := chartAt ℂ (f x) with hψ
  set F : ℂ → ℂ := ψ ∘ f ∘ φ.symm with hF
  have hx : x ∈ φ.source := mem_chart_source ℂ x
  have h0 := hf.self_of_nhds
  have hFc : ContDiffAt ℝ ∞ F (φ x) := by
    have h := (contMDiffAt_iff.1 h0).2
    simpa [contDiffWithinAt_univ, hF, hφ, hψ, comp_assoc] using h
  have hF0 : fderiv ℝ F (φ x) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x := by
    rw [(h0.mdifferentiableAt (by simp)).mfderiv]
    simp [writtenInExtChartAt, hF, hφ, hψ]
  have hcont : ContinuousAt (fun z => (fderiv ℝ F z).det) (φ x) :=
    ContinuousLinearMap.continuous_det.continuousAt.comp (hFc.continuousAt_fderiv (by simp))
  have hpos : ∀ᶠ z in 𝓝 (φ x), 0 < (fderiv ℝ F z).det :=
    hcont.eventually (eventually_gt_nhds (by simp only; rw [hF0]; exact hd))
  filter_upwards [(φ.continuousAt hx).eventually hpos, hf, φ.open_source.mem_nhds hx,
    h0.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds (mem_chart_source ℂ (f x)))]
    with y hy hfy hys hyt
  have hs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ y) :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) (φ.map_source hys)
  have hfs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (φ.symm (φ y)) := by
    rw [φ.left_inv hys]; exact hfy.mdifferentiableAt (by simp)
  have hψd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ ((f ∘ φ.symm) (φ y)) := by
    rw [comp_apply, φ.left_inv hys]
    exact mdifferentiableAt_atlas (chart_mem_atlas ℂ (f x)) hyt
  have hprod := det_mfderiv_comp hψd (hfs.comp _ hs)
  rw [det_mfderiv_comp hfs hs, mfderiv_eq_fderiv, comp_apply, φ.left_inv hys] at hprod
  have h1 := det_mfderiv_chartAt_pos hyt
  have h2 := det_mfderiv_chartAt_symm_pos (φ.map_source hys)
  exact pos_of_mul_pos_left (pos_of_mul_pos_right (hprod ▸ hy) h1.le) h2.le

/-- An injective smooth map of an open set that preserves orientation is a diffeomorphism of it
onto an open set, whose inverse preserves orientation too. -/
theorem exists_openPartialHomeomorph_of_det_pos [Nonempty S] {U : Set S} (hU : IsOpen U)
    {f : S → S'} (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f U) (hinj : InjOn f U)
    (hd : ∀ x ∈ U, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det) :
    ∃ e : OpenPartialHomeomorph S S', e.source = U ∧ ⇑e = f ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target ∧
      ∀ y ∈ e.target, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm y : ℂ →L[ℝ] ℂ).det := by
  have hloc : ∀ x ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f x := fun x hx =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (hU.mem_nhds hx) fun y hy => hf.contMDiffAt (hU.mem_nhds hy))
      ((fun (L : ℂ →L[ℝ] ℂ) (h : L.det ≠ 0) =>
        (L.toContinuousLinearEquivOfDetNeZero h).bijective) _ (hd x hx).ne')
  have hopen : ∀ W ⊆ U, IsOpen W → IsOpen (f '' W) := fun W hWU hW => by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Φ, hxΦ, hΦ⟩ := hloc x (hWU hx)
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (Φ.open_source.inter hW) inter_subset_left).mem_nhds ⟨x, ⟨hxΦ, hx⟩, (hΦ hxΦ).symm⟩) ?_
    rintro _ ⟨y, ⟨hy, hyW⟩, rfl⟩
    exact ⟨y, hyW, hΦ hy⟩
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv f U)
    hf.continuousOn (fun V hV => ?_) hU, rfl, rfl, ?_, ?_⟩
  · rw [show (hinj.toPartialEquiv f U).source.domRestrict (hinj.toPartialEquiv f U) '' V =
      f '' (Subtype.val '' V) from (image_image f Subtype.val V).symm]
    exact hopen _ (by rintro _ ⟨v, -, rfl⟩; exact v.2) (hU.isOpenMap_subtype_val _ hV)
  all_goals intro y hy
  all_goals obtain ⟨x, hx, rfl⟩ := hy
  all_goals
    obtain ⟨Φ, hxΦ, hΦ⟩ := hloc x hx
    have hO : Φ '' (Φ.source ∩ U) ∈ 𝓝 (f x) :=
      (Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (Φ.open_source.inter hU)
        inter_subset_left).mem_nhds ⟨x, ⟨hxΦ, hx⟩, (hΦ hxΦ).symm⟩
    have he : ((hinj.toPartialEquiv f U).symm : S' → S) =ᶠ[𝓝 (f x)] Φ.symm.toPartialEquiv := by
      filter_upwards [hO] with y hy
      obtain ⟨z, ⟨hz, hzU⟩, rfl⟩ := hy
      refine Eq.trans ?_ (Φ.left_inv' hz).symm
      show (hinj.toPartialEquiv f U).symm (Φ.toPartialEquiv z) = z
      rw [← hΦ hz]
      exact (hinj.toPartialEquiv f U).left_inv hzU
    have hs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (hinj.toPartialEquiv f U).symm (f x) :=
      (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds (by
        rw [hΦ hxΦ]; exact Φ.map_source' hxΦ))).congr_of_eventuallyEq he
  · exact hs.contMDiffWithinAt
  · exact det_mfderiv_pos_of_leftInverse (hs.mdifferentiableAt (by simp))
      ((hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
      (eventually_of_mem (hU.mem_nhds hx) fun z hz => (hinj.toPartialEquiv f U).left_inv hz)
      (hd x hx)

end FloerAnalysis
