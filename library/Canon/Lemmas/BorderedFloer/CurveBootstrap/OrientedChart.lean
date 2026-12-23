/-
Centred charts of a Riemann surface that keep the orientation.
-/
import Canon.Lemmas.BorderedFloer.CurveBootstrap.ChartCoefficients
import Canon.Lemmas.HeegaardFloer.ModuliTransport
import Canon.Lemmas.SymmetricProduct.Atlas
import Canon.Geometry.Manifold.RiemannSurface

/-!
# Oriented centred charts

A chart of the underlying smooth surface of a Riemann surface becomes, after a translation and,
if necessary, a complex conjugation, a chart centred at a given point that keeps the orientation
near it.  Both changes keep horizontal lines horizontal.

## Main results

* `BorderedFloer.CurveBootstrap.planeDet_mfderiv_chartAt_nonneg`: holomorphic charts keep the
  orientation.
* `BorderedFloer.CurveBootstrap.exists_orientedChart`: the chart.
-/

open Set Metric Filter FloerAnalysis FloerAnalysis.CPT
open scoped Manifold ContDiff Topology

noncomputable section

namespace BorderedFloer.CurveBootstrap

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S]

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- The holomorphic charts of a Riemann surface keep the orientation. -/
theorem planeDet_mfderiv_chartAt_nonneg {p q : S} (hq : q ∈ (chartAt ℂ p).source) :
    0 ≤ planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p) q) := by
  set D : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p) q
  have h : D (Complex.I * 1) = Complex.I * D 1 :=
    HeegaardFloer.ModuliTransport.mfderiv_real_smul_I
      (mdifferentiableAt_atlas (I := 𝓘(ℂ)) (chart_mem_atlas ℂ p) hq) (1 : ℂ)
  rw [mul_one] at h
  simp only [planeDet, h, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  nlinarith [sq_nonneg (D 1).re, sq_nonneg (D 1).im]

/-- **Oriented centred charts.**  The coordinate change `L` keeps the real line. -/
theorem exists_orientedChart {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) {p : S} (hp : p ∈ φ.source) :
    ∃ (L : ℂ ≃L[ℝ] ℂ) (φ' : OpenPartialHomeomorph S ℂ) (R : ℝ), 0 < R ∧
      φ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S ∧ φ'.source = φ.source ∧
      (∀ a, φ' a = L (φ a - φ p)) ∧ (∀ w : ℂ, w.im = 0 → (L w).im = 0) ∧
      closedBall 0 R ⊆ φ'.target ∧
      ∀ y ∈ closedBall (0 : ℂ) R,
        0 ≤ planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ' (φ'.symm y)) := by
  set ψ := chartAt ℂ p with hψ
  have hψa : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S := IsManifold.chart_mem_maximalAtlas p
  have hpψ : p ∈ ψ.source := mem_chart_source ℂ p
  -- the determinant of the coordinate change does not vanish
  have hdφ : DifferentiableAt ℝ (φ ∘ ψ.symm) (ψ p) :=
    ((contDiffOn_chartChange hψa hφ).differentiableOn (by simp)).differentiableAt
      ((isOpen_chartOverlap ψ φ).mem_nhds ⟨ψ.map_source hpψ, by simpa [hpψ] using hp⟩)
  have hd0 : planeDet (fderiv ℝ (φ ∘ ψ.symm) (ψ p)) ≠ 0 := by
    have hdψ : DifferentiableAt ℝ (ψ ∘ φ.symm) (φ p) :=
      ((contDiffOn_chartChange hφ hψa).differentiableOn (by simp)).differentiableAt
        ((isOpen_chartOverlap φ ψ).mem_nhds ⟨φ.map_source hp, by simpa [hp] using hpψ⟩)
    have he : (φ ∘ ψ.symm) ∘ (ψ ∘ φ.symm) =ᶠ[𝓝 (φ p)] id := by
      have h1 : ∀ᶠ y in 𝓝 (φ p), φ.symm y ∈ ψ.source :=
        (φ.symm.continuousAt (φ.map_source hp)).eventually
          (ψ.open_source.mem_nhds (by simpa [hp] using hpψ))
      filter_upwards [h1, φ.open_target.mem_nhds (φ.map_source hp)] with y hy hyt
      simp [hy, hyt]
    have hpp : (ψ ∘ φ.symm) (φ p) = ψ p := by simp [hp]
    have hc := fderiv_comp (φ p) (g := φ ∘ ψ.symm) (f := ψ ∘ φ.symm) (hpp ▸ hdφ) hdψ
    rw [he.fderiv_eq, fderiv_id, hpp] at hc
    intro h0
    have := congrArg planeDet hc
    rw [planeDet_id, planeDet_comp, h0, zero_mul] at this
    exact one_ne_zero this
  obtain ⟨L, hLim, hLpos⟩ : ∃ L : ℂ ≃L[ℝ] ℂ, (∀ w : ℂ, w.im = 0 → (L w).im = 0) ∧
      0 < planeDet (L : ℂ →L[ℝ] ℂ) * planeDet (fderiv ℝ (φ ∘ ψ.symm) (ψ p)) := by
    rcases lt_or_gt_of_ne hd0 with h | h
    · exact ⟨Complex.conjCLE, fun w hw => by simp [hw], by simpa [planeDet] using h⟩
    · exact ⟨ContinuousLinearEquiv.refl ℝ ℂ, fun w hw => hw, by simpa [planeDet] using h⟩
  set T : ℂ ≃ₜ ℂ := (Homeomorph.addRight (-φ p)).trans L.toHomeomorph with hT
  have hTv : ∀ w, T w = L (w - φ p) := fun w => by simp [hT, sub_eq_add_neg]
  set φ' := φ.transHomeomorph T with hφ'def
  have hTs : ContDiff ℝ ∞ T := by
    rw [show (T : ℂ → ℂ) = fun w => L (w - φ p) from funext hTv]
    exact L.contDiff.comp (contDiff_id.sub contDiff_const)
  have hTs' : ContDiff ℝ ∞ T.symm := by
    rw [show (T.symm : ℂ → ℂ) = fun w => L.symm w + φ p from funext fun w => by
      simp [hT, Homeomorph.addRight, Equiv.addRight]]
    exact L.symm.contDiff.add contDiff_const
  have hφ' : φ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S :=
    φ'.mem_maximalAtlas_of_contMDiffOn
      (hTs.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hφ))
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ).comp hTs'.contMDiff.contMDiffOn fun z hz => hz)
  have hp' : p ∈ φ'.source := hp
  have h0' : φ' p = 0 := by simp [hφ'def, hTv]
  -- the determinant in the holomorphic chart at the point
  set d : ℂ → ℝ := fun y => planeDet (fderiv ℝ (φ' ∘ ψ.symm) (ψ (φ'.symm y)))
  have hp0 : φ'.symm 0 = p := by rw [← h0']; exact φ'.left_inv hp'
  have ht0 : (0 : ℂ) ∈ φ'.target := h0' ▸ φ'.map_source hp'
  have hmem : ψ p ∈ chartOverlap ψ φ' := ⟨ψ.map_source hpψ, by simpa [hpψ] using hp'⟩
  have hd : ContinuousAt d 0 := by
    have h1 : ContinuousAt (fun w => planeDet (fderiv ℝ (φ' ∘ ψ.symm) w)) (ψ p) := by
      have h2 : ContinuousAt (fderiv ℝ (φ' ∘ ψ.symm)) (ψ p) :=
        ((contDiffOn_chartChange hψa hφ').continuousOn_fderiv_of_isOpen
          (isOpen_chartOverlap ψ φ') (by simp)).continuousAt
          ((isOpen_chartOverlap ψ φ').mem_nhds hmem)
      have hc : Continuous planeDet := by unfold planeDet; fun_prop
      exact hc.continuousAt.comp h2
    refine h1.comp_of_eq ?_ (by rw [hp0])
    exact (ψ.continuousAt (by rw [hp0]; exact hpψ)).comp (φ'.symm.continuousAt ht0)
  have hd00 : 0 < d 0 := by
    have hcomp : fderiv ℝ (φ' ∘ ψ.symm) (ψ p) =
        (L : ℂ →L[ℝ] ℂ).comp (fderiv ℝ (φ ∘ ψ.symm) (ψ p)) := by
      have : (φ' ∘ ψ.symm) = L ∘ fun w => (φ ∘ ψ.symm) w - φ p := funext fun w => by
        simp [hφ'def, hTv]
      rw [this, (L.hasFDerivAt.comp (ψ p) (hdφ.hasFDerivAt.sub_const (φ p))).fderiv]
    simp only [d, hp0, hcomp, planeDet_comp]
    exact hLpos
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem (hd.eventually (eventually_gt_nhds hd00))
      (φ'.open_target.mem_nhds ht0))
      ((φ'.symm.continuousAt ht0).preimage_mem_nhds
        (ψ.open_source.mem_nhds (by rw [hp0]; exact hpψ))))
  refine ⟨L, φ', r / 2, half_pos hr, hφ', rfl, fun a => by simp [hφ'def, hTv], hLim,
    fun y hy => (hball (closedBall_subset_ball (half_lt_self hr) hy)).1.2, fun y hy => ?_⟩
  obtain ⟨⟨hdy, hyt⟩, hyψ⟩ := hball (closedBall_subset_ball (half_lt_self hr) hy)
  set q := φ'.symm y
  have he : (φ' : S → ℂ) =ᶠ[𝓝 q] (φ' ∘ ψ.symm) ∘ ψ :=
    (ψ.eventually_left_inverse hyψ).mono fun a ha => by simp [ha]
  have hdq : DifferentiableAt ℝ (φ' ∘ ψ.symm) (ψ q) :=
    ((contDiffOn_chartChange hψa hφ').differentiableOn (by simp)).differentiableAt
      ((isOpen_chartOverlap ψ φ').mem_nhds
        ⟨ψ.map_source hyψ, show ψ.symm (ψ q) ∈ φ'.source by
          rw [ψ.left_inv hyψ]; exact φ'.map_target hyt⟩)
  have hcm : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ' q =
      (fderiv ℝ (φ' ∘ ψ.symm) (ψ q)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ q) := by
    rw [he.mfderiv_eq, mfderiv_comp q hdq.mdifferentiableAt
      ((mdifferentiable_of_mem_maximalAtlas hψa).mdifferentiableAt hyψ), mfderiv_eq_fderiv]
    rfl
  have hcm' : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ' q : ℂ →L[ℝ] ℂ) =
      (fderiv ℝ (φ' ∘ ψ.symm) (ψ q)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ q : ℂ →L[ℝ] ℂ) := hcm
  refine (mul_nonneg (show (0 : ℝ) < d y from hdy).le
    (planeDet_mfderiv_chartAt_nonneg hyψ)).trans_eq ?_
  exact ((congrArg planeDet hcm').trans (planeDet_comp _ _)).symm

end BorderedFloer.CurveBootstrap
