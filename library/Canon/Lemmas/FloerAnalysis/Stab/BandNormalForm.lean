/-
A straight annulus about a circle of a diagram, holomorphic near one point, and its shifts.
-/
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.FloerAnalysis.Stab.LocalGerm
import Canon.Lemmas.FloerAnalysis.Stab.ModelStabilisation
import Canon.Lemmas.FloerAnalysis.Stab.StraightBand
import Canon.Lemmas.FloerAnalysis.Stab.SupportedDiffeo
import Canon.Lemmas.PlanarDomain.Diffeo.Symmetric
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# The normal form of a band

About an upper circle of a diagram, at a point off the lower circles, there is an annulus of
coordinates in which, after a diffeomorphism of the surface that fixes the lower circles and the
marked points, the circle is the unit circle, the lower circles are radial, and near the point the
coordinates are linear fractional in a holomorphic chart.  Diffeomorphisms supported in the
annulus push the unit circle to the circles of radius `e^{± 1/2}` and keep the lower circles.

## Main results

* `FloerAnalysis.Stab.exists_bandNormalForm`: the annulus.
* `FloerAnalysis.Stab.exists_radialShift`: the diffeomorphisms supported in it.
-/

open Set Filter Topology Function Metric HeegaardFloer
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FloerAnalysis.Stab

/-- The annulus of coordinates is connected. -/
theorem isPreconnected_annulus : IsPreconnected annulus := by
  have h : annulus = ball (0 : ℂ) (Real.exp 1) \ closedBall 0 (Real.exp (-1)) := by
    ext W; simp [annulus, and_comm]
  rw [h]
  exact isPreconnected_annulus_of_nonneg (Real.exp_pos _).le

/-- The unit circle lies in the annulus. -/
theorem mem_annulus_of_norm_eq_one {W : ℂ} (hW : ‖W‖ = 1) : W ∈ annulus :=
  ⟨hW.symm ▸ Real.exp_lt_one_iff.2 (by norm_num), hW.symm ▸ Real.one_lt_exp_iff.2 one_pos⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- An injective smooth map of an open plane set with injective differential is a chart, smooth
both ways. -/
theorem exists_chart_of_injOn {U : Set ℂ} (hU : IsOpen U) {Γ : ℂ → S}
    (hΓ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Γ U) (hinj : InjOn Γ U)
    (hd : ∀ W ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Γ W)) :
    ∃ e : OpenPartialHomeomorph S ℂ, e.target = U ∧ ⇑e.symm = Γ ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source := by
  have hloc : ∀ x ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Γ x := fun x hx =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (hU.mem_nhds hx) fun y hy => hΓ.contMDiffAt (hU.mem_nhds hy))
      ((fun (L : ℂ →L[ℝ] ℂ) (h : Injective L) =>
        (⟨h, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 h⟩ : Bijective L))
        _ (hd x hx))
  have hopen : ∀ W ⊆ U, IsOpen W → IsOpen (Γ '' W) := fun W hWU hW => by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Φ, hxΦ, hΦ⟩ := hloc x (hWU hx)
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (Φ.open_source.inter hW) inter_subset_left).mem_nhds ⟨x, ⟨hxΦ, hx⟩, (hΦ hxΦ).symm⟩) ?_
    rintro _ ⟨y, ⟨hy, hyW⟩, rfl⟩
    exact ⟨y, hyW, hΦ hy⟩
  let e₀ : OpenPartialHomeomorph ℂ S :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv Γ U) hΓ.continuousOn
      (fun V hV => by
        rw [show (hinj.toPartialEquiv Γ U).source.domRestrict (hinj.toPartialEquiv Γ U) '' V =
          Γ '' (Subtype.val '' V) from (image_image Γ Subtype.val V).symm]
        exact hopen _ (by rintro _ ⟨v, -, rfl⟩; exact v.2) (hU.isOpenMap_subtype_val _ hV)) hU
  refine ⟨e₀.symm, rfl, rfl, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨Φ, hxΦ, hΦ⟩ := hloc x hx
  refine ((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds (by
    rw [hΦ hxΦ]; exact Φ.map_source' hxΦ))).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (Φ.open_source.inter hU) inter_subset_left).mem_nhds ⟨x, ⟨hxΦ, hx⟩, (hΦ hxΦ).symm⟩] with y hy
  obtain ⟨v, ⟨hv, hvU⟩, rfl⟩ := hy
  refine Eq.trans ?_ (Φ.left_inv' hv).symm
  show (hinj.toPartialEquiv Γ U).symm (Φ.toPartialEquiv v) = v
  rw [← hΦ hv]
  exact (hinj.toPartialEquiv Γ U).left_inv hvU

/-- The reflection of the plane in the unit circle. -/
def reflect (W : ℂ) : ℂ := (conj W)⁻¹

/-- The reflection keeps the annulus, the unit circle pointwise and all arguments. -/
theorem reflect_spec :
    (∀ W ∈ annulus, reflect W ∈ annulus ∧ (reflect W).arg = W.arg ∧
      ContDiffAt ℝ ∞ reflect W ∧ Injective (fderiv ℝ reflect W)) ∧
    InjOn reflect annulus ∧ (∀ W : ℂ, ‖W‖ = 1 → reflect W = W) ∧
    (fderiv ℝ reflect 1).det = -1 := by
  have hne : ∀ W ∈ annulus, conj W ≠ 0 := fun W hW => by
    simpa using (abs_log_lt_of_mem_annulus hW).1
  have hD : ∀ W : ℂ, conj W ≠ 0 → HasFDerivAt reflect
      (((ContinuousLinearMap.toSpanSingleton ℂ (-((conj W) ^ 2)⁻¹)).restrictScalars ℝ).comp
        (Complex.conjCLE : ℂ →L[ℝ] ℂ)) W := fun W hW =>
    ((hasDerivAt_inv hW).hasFDerivAt.restrictScalars ℝ).comp W
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
  refine ⟨fun W hW => ⟨?_, ?_, ?_, ?_⟩, fun V _ W _ h => ?_, fun W hW => ?_, ?_⟩
  · have hn : ‖reflect W‖ = ‖W‖⁻¹ := by simp [reflect]
    have h0 : 0 < ‖W‖ := (Real.exp_pos _).trans hW.1
    refine ⟨?_, ?_⟩
    · rw [hn, Real.exp_neg]
      exact inv_strictAnti₀ h0 hW.2
    · rw [hn, show Real.exp 1 = (Real.exp (-1))⁻¹ by rw [Real.exp_neg, inv_inv]]
      exact inv_strictAnti₀ (Real.exp_pos _) hW.1
  · rw [reflect, Complex.inv_def, Complex.conj_conj, mul_comm,
      Complex.arg_real_mul _ (inv_pos.2 (Complex.normSq_pos.2 (hne W hW)))]
  · exact ((contDiffAt_inv ℝ (hne W hW)).comp W Complex.conjCLE.contDiff.contDiffAt)
  · rw [(hD W (hne W hW)).fderiv]
    refine Injective.comp (g := fun v : ℂ => v * -((conj W) ^ 2)⁻¹) ?_ Complex.conjCLE.injective
    exact fun x y h => mul_right_cancel₀ (by simp [hne W hW]) h
  · exact (starRingEnd ℂ).injective (inv_injective h)
  · rw [reflect, Complex.inv_def, Complex.conj_conj, Complex.normSq_conj, Complex.normSq_eq_norm_sq,
      hW]
    simp
  · rw [(hD 1 (by simp)).fderiv, det_comp_clm]
    show LinearMap.det ((ContinuousLinearMap.toSpanSingleton ℂ
      (-((conj (1 : ℂ)) ^ 2)⁻¹)).toLinearMap.restrictScalars ℝ) *
        LinearMap.det Complex.conjAe.toLinearEquiv.toLinearMap = -1
    rw [Complex.det_conjAe, LinearMap.det_restrictScalars, LinearMap.det_ring,
      Algebra.norm_complex_apply]
    simp

/-- A band is made holomorphic at one point by a diffeomorphism supported near it. -/
theorem exists_holomorphicGerm {Γ : ℂ → S} (hΓ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Γ annulus)
    (hinj : InjOn Γ annulus)
    (hdet : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Γ 1 : ℂ →L[ℝ] ℂ).det) {O : Set S} (hO : IsOpen O)
    (hqO : Γ 1 ∈ O) :
    ∃ (g : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (e : OpenPartialHomeomorph S ℂ) (ρ : ℝ),
      IsOrientationPreservingOn g univ ∧ (∀ x ∉ O, g x = x) ∧
      e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S ∧ e.source ⊆ O ∧ 0 < ρ ∧ ball 0 ρ ⊆ e.target ∧
      e.symm 0 = Γ 1 ∧ ∀ u : ℂ, ‖u‖ < ρ →
        (1 - u) / (1 + u) ∈ annulus ∧ g (Γ ((1 - u) / (1 + u))) = e.symm u := by
  obtain ⟨c, hcp, hct, hcO⟩ := exists_coordinates hO hqO
  set e := c.coord 0 with he
  have he1 : e (Γ 1) = 0 := hcp ▸ c.coord_point 0
  have hq : Γ 1 ∈ e.source := hcp ▸ c.point_mem 0
  have h0t : (0 : ℂ) ∈ e.target := hct ▸ mem_ball_self four_pos
  have he0 : e.symm 0 = Γ 1 := by rw [← he1, e.left_inv hq]
  have hmax := c.coord_mem 0
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source :=
    contMDiffOn_real (contMDiffOn_of_mem_maximalAtlas hmax)
  have hsm' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target :=
    contMDiffOn_real (contMDiffOn_symm_of_mem_maximalAtlas hmax)
  have hpos : ∀ᶠ W in 𝓝 (1 : ℂ), W ∈ annulus ∧
      0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Γ W : ℂ →L[ℝ] ℂ).det := by
    have h1 := isOpen_annulus.mem_nhds (mem_annulus_of_norm_eq_one (norm_one (α := ℂ)))
    exact Filter.Eventually.and h1 (eventually_det_mfderiv_pos
      (eventually_of_mem h1 fun y hy => hΓ.contMDiffAt (isOpen_annulus.mem_nhds hy)) hdet)
  obtain ⟨U, hUs, hU, h1U⟩ := _root_.mem_nhds_iff.1 hpos
  obtain ⟨E, hEs, hEc, hEsm, hEdet⟩ := exists_openPartialHomeomorph_of_det_pos hU
    (hΓ.mono fun W hW => (hUs hW).1) (hinj.mono fun W hW => (hUs hW).1) fun W hW => (hUs hW).2
  have hqE : Γ 1 ∈ E.target := hEc ▸ E.map_source (hEs.symm ▸ h1U)
  have hE1 : E.symm (Γ 1) = 1 := by rw [← hEc, E.left_inv (hEs.symm ▸ h1U)]
  set v : ℂ → ℂ := fun W => (1 - W) / (1 + W) with hv
  have hvs : ∀ W : ℂ, 1 + W ≠ 0 → ContDiffAt ℝ ∞ v W := fun W hW =>
    ((contDiffAt_const.sub contDiffAt_id).div (contDiffAt_const.add contDiffAt_id) hW
      : ContDiffAt ℂ ∞ v W).restrict_scalars ℝ
  have hvd : 0 < (fderiv ℝ v 1).det := by
    have h : HasDerivAt v (-(1 / 2)) 1 := by
      have h := ((hasDerivAt_id (1 : ℂ)).const_sub 1).div ((hasDerivAt_id (1 : ℂ)).const_add 1)
        (by norm_num)
      exact h.congr_deriv (by norm_num)
    rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
    exact det_restrictScalars_pos _ (by simp)
  set H : ℂ → ℂ := fun z => v (E.symm (e.symm z)) with hH
  have hN : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ e.target ∧ e.symm z ∈ E.target ∧
      1 + E.symm (e.symm z) ≠ 0 := by
    have hc : ContinuousAt e.symm 0 := e.continuousAt_symm h0t
    have hc2 : ContinuousAt (fun z => E.symm (e.symm z)) 0 :=
      (E.continuousAt_symm (he0.symm ▸ hqE)).comp hc
    filter_upwards [e.open_target.mem_nhds h0t,
      hc.preimage_mem_nhds (E.open_target.mem_nhds (he0.symm ▸ hqE)),
      (continuousAt_const.add hc2).eventually_ne
        (by rw [Pi.add_apply, he0, hE1]; norm_num :
          ((fun _ : ℂ => (1 : ℂ)) + fun z => E.symm (e.symm z)) 0 ≠ 0)]
      with z h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hHs : ∀ᶠ z in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ H z := hN.mono fun z hz =>
    contMDiffAt_iff_contDiffAt.1 ((hvs _ hz.2.2).contMDiffAt.comp z
      ((hEsm.contMDiffAt (E.open_target.mem_nhds hz.2.1)).comp z
        (hsm'.contMDiffAt (e.open_target.mem_nhds hz.1))))
  have hH0 : H 0 = 0 := by simp [hH, hv, he0, hE1]
  have hHd : 0 < (fderiv ℝ H 0).det := by
    have d1 := det_mfderiv_comp (g := v) (f := fun z => E.symm (e.symm z)) (x := 0)
      ((hvs _ hN.self_of_nhds.2.2).contMDiffAt.mdifferentiableAt (by simp))
      (((hEsm.contMDiffAt (E.open_target.mem_nhds hN.self_of_nhds.2.1)).comp 0
        (hsm'.contMDiffAt (e.open_target.mem_nhds h0t))).mdifferentiableAt (by simp))
    have d2 := det_mfderiv_comp (g := E.symm) (f := e.symm) (x := 0)
      ((hEsm.contMDiffAt (E.open_target.mem_nhds hN.self_of_nhds.2.1)).mdifferentiableAt (by simp))
      ((hsm'.contMDiffAt (e.open_target.mem_nhds h0t)).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, he0, hE1] at d1
    have d3 := det_mfderiv_pos e.symm (contMDiffOn_symm_of_mem_maximalAtlas hmax)
      (contMDiffOn_of_mem_maximalAtlas hmax) (x := 0) h0t
    have d4 := hEdet _ hN.self_of_nhds.2.1
    refine lt_of_lt_of_eq (mul_pos hvd (lt_of_lt_of_eq (mul_pos d4 d3) d2.symm)) ?_
    exact d1.symm
  obtain ⟨F, hF, hFH, hF0⟩ := exists_germDiffeo hHs hH0 hHd one_pos
  obtain ⟨g, hg, hge, hgid⟩ := exists_supportedDiffeo hsm hsm'
    (hct ▸ (convex_ball _ _).isPreconnected) hF (isCompact_closedBall 0 1)
    (hct ▸ closedBall_subset_ball (by norm_num))
    (fun z hz => hF0 z (not_le.1 fun h => hz (mem_closedBall.2 h)).le)
  have hgO : ∀ x ∉ O, g x = x := fun x hx => hgid x fun ⟨z, hz, hzx⟩ =>
    hx (hzx ▸ hcO (e.map_target (hct ▸ closedBall_subset_ball (by norm_num) hz)))
  have hfinal : ∀ᶠ u in 𝓝 (0 : ℂ), u ∈ e.target ∧ (1 - u) / (1 + u) ∈ annulus ∧
      g (Γ ((1 - u) / (1 + u))) = e.symm u := by
    have hW : ContinuousAt (fun u : ℂ => (1 - u) / (1 + u)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
    have hWU : ∀ᶠ u in 𝓝 (0 : ℂ), (1 - u) / (1 + u) ∈ U :=
      hW.preimage_mem_nhds (hU.mem_nhds (by simpa using h1U))
    have hz0 : ContinuousAt (fun u : ℂ => e (Γ ((1 - u) / (1 + u)))) 0 := by
      have hΓc : ContinuousAt Γ ((1 - (0 : ℂ)) / (1 + 0)) := by
        simpa using (hΓ.continuousOn.continuousAt (isOpen_annulus.mem_nhds (hUs h1U).1))
      refine (e.continuousAt (by simpa using hq)).comp (hΓc.comp (f := fun u : ℂ =>
        (1 - u) / (1 + u)) hW)
    have hsrc : ∀ᶠ u in 𝓝 (0 : ℂ), Γ ((1 - u) / (1 + u)) ∈ e.source := by
      have hΓc : ContinuousAt Γ ((1 - (0 : ℂ)) / (1 + 0)) := by
        simpa using (hΓ.continuousOn.continuousAt (isOpen_annulus.mem_nhds (hUs h1U).1))
      exact (hΓc.comp (f := fun u : ℂ => (1 - u) / (1 + u)) hW).preimage_mem_nhds
        (e.open_source.mem_nhds (by simpa using hq))
    filter_upwards [e.open_target.mem_nhds h0t, hWU, hsrc,
      (hz0.tendsto.eventually (by simpa [he1] using hFH)),
      (ContinuousAt.eventually_ne (g := fun u : ℂ => 1 + u) (x := 0) (by fun_prop)
        (by simp : (1 : ℂ) + 0 ≠ 0))] with u hu hWu hsu hFu hu1
    refine ⟨hu, (hUs hWu).1, ?_⟩
    rw [← e.left_inv hsu, hge _ (e.map_source hsu), hFu, hH]
    simp only [e.left_inv hsu]
    rw [← hEc, E.left_inv (hEs.symm ▸ hWu), hv]
    congr 1
    field_simp
    ring
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hfinal
  exact ⟨g, e, ρ, hg, hgO, hmax, hcO, hρ, fun u hu => (hball u hu).1, he0,
    fun u hu => (hball u (mem_ball_zero_iff.2 hu)).2⟩

/-- **Radial shifts.**  An orientation preserving diffeomorphism supported in an annulus of
coordinates carries its unit circle to the circle of radius `c`, keeping all sets that miss the
annulus pointwise and all sets that meet it radially; the point it moves to `Γ 1` lies across the
unit circle from the circle of radius `c`. -/
theorem exists_radialShift {Γ : ℂ → S}
    (hΓ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Γ annulus)
    (hd : ∀ W ∈ annulus, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Γ W)) (hinj : InjOn Γ annulus)
    {c : ℝ} (hc : c = Real.exp (1 / 2) ∨ c = Real.exp (-(1 / 2))) :
    ∃ h : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S, IsOrientationPreservingOn h univ ∧
      (∀ x ∉ Γ '' annulus, h x = x) ∧ h '' (Γ '' sphere 0 1) = Γ '' sphere 0 c ∧
      (∀ A : Set S, (∀ W W', W ∈ annulus → W' ∈ annulus → W.arg = W'.arg →
        (Γ W ∈ A ↔ Γ W' ∈ A)) → h '' A = A) ∧
      ∃ W ∈ annulus, W.arg = 0 ∧ Real.log c * Real.log ‖W‖ < 0 ∧ h (Γ W) = Γ 1 := by
  have hbd : Real.exp (-1) < 2 / 5 ∧ 1 / 2 < c ∧ c < 19 / 10 ∧ 5 / 2 < Real.exp 1 := by
    have h1 := Real.exp_one_gt_d9
    have h2 := Real.exp_one_lt_d9
    have he : Real.exp (-1) < 2 / 5 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have hq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have hp := Real.exp_pos (1 / 2)
    refine ⟨he, ?_, ?_, by linarith⟩
    · rcases hc with rfl | rfl
      · linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
      · rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) hp]
        nlinarith
    · rcases hc with rfl | rfl
      · nlinarith
      · linarith [Real.exp_lt_one_iff.2 (show (-(1 / 2) : ℝ) < 0 by norm_num)]
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hbd
  have hc0 : 0 < c := by linarith
  obtain ⟨F, hF, hF1, hF0, -, hFr⟩ := PlaneDiffeo.exists_isOrientedDiffeo_dilation_real 0
    (c := c) (ρ := 1) (R := 2) hc0 one_pos one_lt_two (by linarith)
  obtain ⟨G, hG, hG1, hG0, -, hGr⟩ := PlaneDiffeo.exists_isOrientedDiffeo_dilation_real 0
    (c := c⁻¹) (ρ := c * (2 / 5)) (R := (c + max (c * (2 / 5)) (2 / 5)) / 2) (inv_pos.2 hc0)
    (by positivity) (by
      rcases le_total (c * (2 / 5)) (2 / 5) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith)
    (by
      rw [inv_mul_cancel_left₀ hc0.ne']
      rcases le_total (c * (2 / 5)) (2 / 5) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith)
  simp only [Complex.ofReal_zero, sub_zero, zero_add] at hF1 hF0 hFr hG1 hG0 hGr
  have hR : (c + max (c * (2 / 5)) (2 / 5)) / 2 ≤ c := by
    rcases le_total (c * (2 / 5)) (2 / 5) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  set Ψ : ℂ ≃ₜ ℂ := F.trans G with hΨ
  set K : Set ℂ := {W | 2 / 5 ≤ ‖W‖ ∧ ‖W‖ ≤ 2} with hK
  have hKc : IsCompact K := (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun W hW => mem_closedBall_zero_iff.2 hW.2
  have hKA : K ⊆ annulus := fun W hW => ⟨by linarith [hW.1], by linarith [hW.2]⟩
  have hid : ∀ W ∉ K, Ψ W = W := by
    intro W hW
    rw [hK, mem_ofPred_eq, not_and_or, not_le, not_le] at hW
    rcases hW with h | h
    · rw [hΨ, Homeomorph.trans_apply, hF1 W (by linarith), hG1 _ ?_, inv_smul_smul₀ hc0.ne']
      rw [norm_smul, Real.norm_of_nonneg hc0.le]
      exact mul_le_mul_of_nonneg_left h.le hc0.le
    · rw [hΨ, Homeomorph.trans_apply, hF0 W h.le, hG0 W (hR.trans (by linarith))]
  have hcirc : ∀ W : ℂ, ‖W‖ = 1 → Ψ W = c • W := fun W hW => by
    rw [hΨ, Homeomorph.trans_apply, hF1 W hW.le, hG0 _ ?_]
    rw [norm_smul, Real.norm_of_nonneg hc0.le, hW, mul_one]
    exact hR
  have hray : ∀ W : ℂ, (Ψ W).arg = W.arg := fun W => by
    obtain ⟨μ, hμ, h1⟩ := hFr W
    obtain ⟨ν, hν, h2⟩ := hGr (F W)
    rw [hΨ, Homeomorph.trans_apply, h2, h1, smul_smul, Complex.real_smul,
      Complex.arg_real_mul _ (mul_pos hν hμ)]
  obtain ⟨e, het, hes, hesm⟩ := exists_chart_of_injOn isOpen_annulus hΓ hinj hd
  obtain ⟨h, hh, hhe, hhid⟩ := exists_supportedDiffeo hesm (by rw [hes, het]; exact hΓ)
    (het ▸ isPreconnected_annulus) (hF.trans hG) hKc (het ▸ hKA) hid
  rw [hes, het] at hhe
  rw [hes] at hhid
  have hout : ∀ x ∉ Γ '' annulus, h x = x := fun x hx =>
    hhid x fun hm => hx (image_mono hKA hm)
  have hmaps : ∀ W ∈ annulus, Ψ W ∈ annulus := by
    intro W hW
    by_contra hcon
    exact hcon (by rwa [Ψ.injective (hid _ fun hm => hcon (hKA hm))])
  refine ⟨h, hh, hout, ?_, fun A hA => ?_, ?_⟩
  · rw [image_image]
    ext x
    constructor
    · rintro ⟨W, hW, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hW
      refine ⟨c • W, ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hc0.le, hW, mul_one]
      · exact ((hhe W (mem_annulus_of_norm_eq_one hW)).trans (congrArg Γ (hcirc W hW))).symm
    · rintro ⟨W, hW, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hW
      have hW' : ‖c⁻¹ • W‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc0.le), hW, inv_mul_cancel₀ hc0.ne']
      exact ⟨c⁻¹ • W, mem_sphere_zero_iff_norm.2 hW', (hhe _ (mem_annulus_of_norm_eq_one hW')).trans
        (congrArg Γ ((hcirc _ hW').trans (smul_inv_smul₀ hc0.ne' W)))⟩
  · have key : ∀ x, h x ∈ A ↔ x ∈ A := fun x => by
      by_cases hx : x ∈ Γ '' annulus
      · obtain ⟨W, hW, rfl⟩ := hx
        rw [hhe W hW]
        exact hA _ _ (hmaps W hW) hW (hray W)
      · rw [hout x hx]
    exact Set.ext fun x => ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ (key y).2 hy, fun hx =>
      ⟨h.symm x, (key _).1 (by rwa [h.apply_symm_apply]), h.apply_symm_apply x⟩⟩
  · set W := Ψ.symm 1 with hWdef
    have hΨW : Ψ W = 1 := Ψ.apply_symm_apply 1
    have hW : W ∈ annulus := by
      by_contra hcon
      rw [hid W fun hm => hcon (hKA hm)] at hΨW
      exact hcon (hΨW ▸ mem_annulus_of_norm_eq_one norm_one)
    have hle : ∀ V : ℂ, ‖V‖ ≤ 1 → ‖Ψ V‖ ≤ c := fun V hV => by
      by_contra! hlt
      have hn : ‖F V‖ ≤ c := by
        rw [hF1 V hV, norm_smul, Real.norm_of_nonneg hc0.le]
        exact mul_le_of_le_one_right hc0.le hV
      have h2 : G (G (F V)) = G (F V) := hG0 _ (hR.trans hlt.le)
      rw [hΨ, Homeomorph.trans_apply, G.injective h2] at hlt
      linarith
    have hge : ∀ V : ℂ, 1 < ‖V‖ → c < ‖Ψ V‖ := fun V hV => by
      have hn : c < ‖F V‖ := by
        by_contra! hle
        have h2 : F (c⁻¹ • F V) = F V := by
          rw [hF1 _ ?_, smul_inv_smul₀ hc0.ne']
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc0.le), inv_mul_le_iff₀ hc0, mul_one]
          exact hle
        have := congrArg (‖·‖) (F.injective h2)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc0.le)] at this
        nlinarith [mul_inv_cancel₀ hc0.ne', mul_lt_mul_of_pos_left hV hc0]
      rwa [hΨ, Homeomorph.trans_apply, hG0 _ (hR.trans hn.le)]
    refine ⟨W, hW, by rw [← hray W, hΨW, Complex.arg_one], ?_, by rw [hhe W hW, hΨW]⟩
    have hnW : 0 < ‖W‖ := (Real.exp_pos _).trans hW.1
    rcases hc with hc' | hc'
    · have hlt : ‖W‖ < 1 := by
        rcases lt_trichotomy ‖W‖ 1 with h | h | h
        · exact h
        · have := congrArg (‖·‖) ((hcirc W h).symm.trans hΨW)
          rw [norm_smul, Real.norm_of_nonneg hc0.le, h, norm_one, mul_one] at this
          linarith [Real.one_lt_exp_iff.2 (show (0 : ℝ) < 1 / 2 by norm_num)]
        · have := hge W h
          rw [hΨW, norm_one] at this
          linarith [Real.one_lt_exp_iff.2 (show (0 : ℝ) < 1 / 2 by norm_num)]
      rw [hc', Real.log_exp]
      exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg hnW hlt)
    · have hlt : 1 < ‖W‖ := by
        by_contra! h
        have := hle W h
        rw [hΨW, norm_one] at this
        linarith [Real.exp_lt_one_iff.2 (show (-(1 / 2) : ℝ) < 0 by norm_num)]
      rw [hc', Real.log_exp]
      exact mul_neg_of_neg_of_pos (by norm_num) (Real.log_pos hlt)

/-- **The normal form of a band.** -/
theorem exists_bandNormalForm (D : PointedDiagram) {z : Set D.Surface} (hz : z.Finite) (j : Fin D.d)
    (hjz : Disjoint (range (D.upper j)) z) {q : D.Surface} (hq : q ∈ range (D.upper j))
    (hqa : q ∉ ⋃ k, range (D.lower k)) :
    ∃ (g : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface) (Γ : ℂ → D.Surface)
      (e : OpenPartialHomeomorph D.Surface ℂ) (ρ : ℝ),
      IsOrientationPreservingOn g univ ∧ g q = q ∧
      (∀ x, (x ∈ ⋃ k, range (D.lower k)) ∨ (∃ l, l ≠ j ∧ x ∈ range (D.upper l)) ∨
        x ∈ range D.w ∨ x ∈ z → g x = x) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Γ annulus ∧
      (∀ W ∈ annulus, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Γ W)) ∧ InjOn Γ annulus ∧
      Γ '' sphere 0 1 = g '' range (D.upper j) ∧
      (∀ W ∈ annulus, (∀ l, l ≠ j → Γ W ∉ range (D.upper l)) ∧ Γ W ∉ range D.w ∧ Γ W ∉ z) ∧
      (∀ k W W', W ∈ annulus → W' ∈ annulus → W.arg = W'.arg →
        (Γ W ∈ range (D.lower k) ↔ Γ W' ∈ range (D.lower k))) ∧
      e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface ∧ 0 < ρ ∧ ball 0 ρ ⊆ e.target ∧
      e.symm 0 = q ∧
      (∀ x ∈ e.source, x ∉ ⋃ k, range (D.lower k)) ∧
      ∀ u : ℂ, ‖u‖ < ρ → (1 - u) / (1 + u) ∈ annulus ∧ Γ ((1 - u) / (1 + u)) = e.symm u := by
  obtain ⟨v, rfl⟩ := hq
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective v
  set K : Set D.Surface :=
    (⋃ (l : Fin D.d) (_ : l ≠ j), range (D.upper l)) ∪ range D.w ∪ z with hKdef
  have hK : IsClosed K := (((Set.toFinite _).isClosed_biUnion fun l _ =>
    (D.isClosed_circles l).2).union (finite_range D.w).isClosed).union hz.isClosed
  have hjK : Disjoint (range (D.upper j)) K := by
    rw [Set.disjoint_left]
    rintro x hx ((h | ⟨m, rfl⟩) | h)
    · obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 h
      exact Set.disjoint_left.1 (D.upper_disjoint hl) hxl hx
    · exact (D.w_notMem_circle m j).2 hx
    · exact Set.disjoint_left.1 hjz hx h
  have hsmooth : ∀ (c : Circle → D.Surface), Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ) := fun c hc =>
    hc.contMDiff.comp contMDiff_circleExp
  obtain ⟨Γ₁, hΓ₁, hd₁, hi₁, hone₁, hcirc₁, hK₁, hrad₁⟩ := exists_straightAnnulus
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    (fun k => hsmooth _ (D.lower_isSmoothEmbedding k))
    (fun k => hsmooth _ (D.upper_isSmoothEmbedding k)) j θ₀ hK hjK
  have h1A : (1 : ℂ) ∈ annulus := mem_annulus_of_norm_eq_one norm_one
  -- after a reflection the annulus has the orientation of the surface at `1`
  obtain ⟨Γ₂, hΓ₂, hd₂, hi₂, hdet, hone₂, hcirc₂, hK₂, hrad₂⟩ : ∃ Γ₂ : ℂ → D.Surface,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Γ₂ annulus ∧
      (∀ W ∈ annulus, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Γ₂ W)) ∧ InjOn Γ₂ annulus ∧
      0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Γ₂ 1 : ℂ →L[ℝ] ℂ).det ∧
      Γ₂ 1 = D.upper j (Circle.exp θ₀) ∧ Γ₂ '' sphere 0 1 = range (D.upper j) ∧
      MapsTo Γ₂ annulus Kᶜ ∧ ∀ k W W', W ∈ annulus → W' ∈ annulus → W.arg = W'.arg →
        (Γ₂ W ∈ range (D.lower k) ↔ Γ₂ W' ∈ range (D.lower k)) := by
    by_cases hdet : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Γ₁ 1 : ℂ →L[ℝ] ℂ).det
    · exact ⟨Γ₁, hΓ₁, hd₁, hi₁, hdet, hone₁, hcirc₁, hK₁, hrad₁⟩
    obtain ⟨hr, hrinj, hrfix, hrdet⟩ := reflect_spec
    have hsm : ∀ W ∈ annulus, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Γ₁ (reflect W) := fun W hW =>
      hΓ₁.contMDiffAt (isOpen_annulus.mem_nhds (hr W hW).1)
    refine ⟨Γ₁ ∘ reflect, fun W hW => ((hsm W hW).comp W
        (hr W hW).2.2.1.contMDiffAt).contMDiffWithinAt,
      fun W hW => by
        rw [mfderiv_comp W ((hsm W hW).mdifferentiableAt (by simp))
          ((hr W hW).2.2.1.contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
        exact (hd₁ _ (hr W hW).1).comp (hr W hW).2.2.2,
      hi₁.comp hrinj fun W hW => (hr W hW).1, ?_, by rw [comp_apply, hrfix 1 norm_one, hone₁],
      ?_, fun W hW => hK₁ (hr W hW).1, fun k W W' hW hW' h =>
        hrad₁ k _ _ (hr W hW).1 (hr W' hW').1 (by rw [(hr W hW).2.1, (hr W' hW').2.1, h])⟩
    · have hne : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Γ₁ 1 : ℂ →L[ℝ] ℂ).det ≠ 0 := fun h0 =>
        (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
          (LinearMap.ker_eq_bot.2 (hd₁ 1 h1A))
      have hlt := lt_of_le_of_ne (not_lt.1 hdet) hne
      have h := det_mfderiv_comp (g := Γ₁) (f := reflect) (x := (1 : ℂ))
        ((hsm 1 h1A).mdifferentiableAt (by simp))
        ((hr 1 h1A).2.2.1.contMDiffAt.mdifferentiableAt (by simp))
      have hd' : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) reflect (1 : ℂ) : ℂ →L[ℝ] ℂ).det = -1 :=
        (congrArg ContinuousLinearMap.det mfderiv_eq_fderiv).trans hrdet
      rw [hrfix 1 norm_one] at h
      exact lt_of_lt_of_eq (mul_pos_of_neg_of_neg hlt (hd'.trans_lt neg_one_lt_zero)) h.symm
    · rw [image_comp, show reflect '' sphere 0 1 = sphere 0 1 from ?_, hcirc₁]
      exact (EqOn.image_eq fun W hW => hrfix W (mem_sphere_zero_iff_norm.1 hW)).trans
        (image_id _)
  set O : Set D.Surface := ((⋃ k, range (D.lower k)) ∪ K)ᶜ with hOdef
  have hO : IsOpen O :=
    ((isClosed_iUnion_of_finite fun k => (D.isClosed_circles k).1).union hK).isOpen_compl
  have hqO : Γ₂ 1 ∈ O := by
    rintro (h | h)
    · exact hqa (hone₂ ▸ h)
    · exact hK₂ h1A h
  obtain ⟨g, e, ρ, hg, hgO, hmax, heO, hρ, hρt, he0, hfin⟩ :=
    exists_holomorphicGerm hΓ₂ hi₂ hdet hO hqO
  have hfix : ∀ x, (x ∈ ⋃ k, range (D.lower k)) ∨ x ∈ K → g x = x := fun x hx =>
    hgO x fun h => h hx
  have hgA : ∀ x, ∀ A : Set D.Surface, (∀ y ∈ A, g y = y) → (g x ∈ A ↔ x ∈ A) := fun x A hA =>
    ⟨fun h => g.injective (hA _ h) ▸ h, fun h => (hA x h).symm ▸ h⟩
  have hgq : g (Γ₂ 1) = Γ₂ 1 := by
    have h := (hfin 0 (by simpa using hρ)).2
    rwa [sub_zero, add_zero, div_one, he0] at h
  refine ⟨g, g ∘ Γ₂, e, ρ, hg, hone₂ ▸ hgq, ?_, g.contMDiff.comp_contMDiffOn hΓ₂, fun W hW => ?_,
    g.injective.comp_injOn hi₂, by rw [image_comp, hcirc₂], fun W hW => ?_, ?_, hmax, hρ, hρt,
    he0.trans hone₂, fun x hx h => heO hx (Or.inl h), hfin⟩
  · rintro x (h | ⟨l, hl, h⟩ | h | h)
    exacts [hfix x (Or.inl h), hfix x (Or.inr (Or.inl (Or.inl (mem_iUnion₂.2 ⟨l, hl, h⟩)))),
      hfix x (Or.inr (Or.inl (Or.inr h))), hfix x (Or.inr (Or.inr h))]
  · rw [mfderiv_comp W (g.contMDiff.mdifferentiableAt (by simp))
      ((hΓ₂.contMDiffAt (isOpen_annulus.mem_nhds hW)).mdifferentiableAt (by simp))]
    exact (MOV.injective_mfderiv g _).comp (hd₂ W hW)
  · have h : g (Γ₂ W) ∉ K := fun h => hK₂ hW ((hgA _ K fun y hy => hfix y (Or.inr hy)).1 h)
    exact ⟨fun l hl h' => h (Or.inl (Or.inl (mem_iUnion₂.2 ⟨l, hl, h'⟩))),
      fun h' => h (Or.inl (Or.inr h')), fun h' => h (Or.inr h')⟩
  · intro k W W' hW hW' harg
    have hk : ∀ y ∈ range (D.lower k), g y = y := fun y hy =>
      hfix y (Or.inl (mem_iUnion.2 ⟨k, hy⟩))
    rw [comp_apply, comp_apply, hgA _ _ hk, hgA _ _ hk]
    exact hrad₂ k W W' hW hW' harg

end FloerAnalysis.Stab

end
