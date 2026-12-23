/-
Charts in which two crossing families of closed curves are the two axes.
-/
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Straightening two crossing families of curves

Two plane curves through one point with independent velocities are the images of the two axes
under the map `s + t i ↦ γ₁ s + γ₂ t - γ₁ 0`, a diffeomorphism near `0`.  So at every point of a
Riemann surface there is a chart, with values in the open unit disc and positive for the complex
orientation, in which two crossing families of closed curves are the two axes, one axis, or
nothing, and in which the curves are traversed with constant speed.  The chart is as smooth as
the curves are.

## Main results

* `FloerAnalysis.exists_straightening_pair`: the chart of two curves through one point.
* `FloerAnalysis.exists_straightening_crossing`: the chart at a crossing.
* `FloerAnalysis.exists_straightening_arc`: the chart at a point of one family off the other.
-/

noncomputable section

namespace FloerAnalysis

open Set Metric Filter Topology Complex HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff ComplexConjugate

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The chart `Ψ` of the surface is a straightening chart at `p`: it maps an open neighbourhood
of `p` inside the domain of the chart at `p` onto the open unit disc, `p` to `0`, and its change
of coordinates with the chart at `p` is `n` times continuously differentiable both ways and
positive. -/
structure IsStraightening (n : ℕ∞) (p : S) (Ψ : OpenPartialHomeomorph S ℂ) : Prop where
  /-- The values fill the unit disc. -/
  target_eq : Ψ.target = ball 0 1
  /-- The point lies in the domain. -/
  mem_source : p ∈ Ψ.source
  /-- The point goes to the centre. -/
  map_self : Ψ p = 0
  /-- The domain lies in that of the chart at the point. -/
  source_subset : Ψ.source ⊆ (chartAt ℂ p).source
  /-- The chart at the point is smooth in the straightened coordinates. -/
  contDiffOn : ContDiffOn ℝ n (chartAt ℂ p ∘ Ψ.symm) (ball 0 1)
  /-- The straightened coordinates are smooth in the chart at the point. -/
  contDiffOn_symm : ContDiffOn ℝ n (Ψ ∘ (chartAt ℂ p).symm) (chartAt ℂ p '' Ψ.source)
  /-- The change of coordinates keeps the orientation. -/
  det_pos : ∀ w ∈ ball (0 : ℂ) 1, 0 < (fderiv ℝ (chartAt ℂ p ∘ Ψ.symm) w).det

/-- The determinant of the linear map that sends `1` to `u` and `i` to `v`. -/
theorem det_reCLM_smulRight_add (u v : ℂ) :
    (reCLM.smulRight u + imCLM.smulRight v : ℂ →L[ℝ] ℂ).det = (conj u * v).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    Complex.mul_im]
  ring

/-- Two plane curves through one point with positively independent velocities are the images of
the axes of a small disc under a diffeomorphism. -/
theorem exists_plane_model {n : ℕ∞} (hn : n ≠ 0) {γ₁ γ₂ : ℝ → ℂ}
    (h₁ : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ n γ₁ s) (h₂ : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ n γ₂ t)
    (h₀ : γ₁ 0 = γ₂ 0) {v₁ v₂ : ℂ} (d₁ : HasDerivAt γ₁ v₁ 0) (d₂ : HasDerivAt γ₂ v₂ 0)
    (hpos : 0 < (conj v₁ * v₂).im) {N : Set ℂ} (hN : N ∈ 𝓝 (γ₁ 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r, 0 < r ∧ r ≤ δ ∧ ∃ Φ : OpenPartialHomeomorph ℂ ℂ, Φ.source = ball 0 r ∧ Φ.target ⊆ N ∧
      Φ 0 = γ₁ 0 ∧ (∀ s : ℝ, Φ s = γ₁ s) ∧ (∀ t : ℝ, Φ (t * I) = γ₂ t) ∧
      ContDiffOn ℝ n Φ Φ.source ∧ ContDiffOn ℝ n Φ.symm Φ.target ∧
      ∀ w ∈ Φ.source, 0 < (fderiv ℝ Φ w).det := by
  set F : ℂ → ℂ := fun w => γ₁ w.re + γ₂ w.im - γ₁ 0 with hF
  have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  have hFc : ∀ᶠ w in 𝓝 (0 : ℂ), ContDiffAt ℝ n F w := by
    have hre : Tendsto re (𝓝 (0 : ℂ)) (𝓝 0) := by
      simpa using Complex.continuous_re.tendsto 0
    have him : Tendsto im (𝓝 (0 : ℂ)) (𝓝 0) := by
      simpa using Complex.continuous_im.tendsto 0
    filter_upwards [hre.eventually h₁, him.eventually h₂] with w hw₁ hw₂
    exact ((hw₁.comp w Complex.reCLM.contDiff.contDiffAt).add
      (hw₂.comp w Complex.imCLM.contDiff.contDiffAt)).sub contDiffAt_const
  set L : ℂ →L[ℝ] ℂ := reCLM.smulRight v₁ + imCLM.smulRight v₂ with hL
  have hFd : HasFDerivAt F L 0 := by
    have e₁ : HasFDerivAt (fun w : ℂ => γ₁ w.re) (reCLM.smulRight v₁) 0 :=
      (HasFDerivAt.comp (g := γ₁) (0 : ℂ) (by simpa using d₁.hasFDerivAt)
        reCLM.hasFDerivAt).congr_fderiv (by ext w; simp)
    have e₂ : HasFDerivAt (fun w : ℂ => γ₂ w.im) (imCLM.smulRight v₂) 0 :=
      (HasFDerivAt.comp (g := γ₂) (0 : ℂ) (by simpa using d₂.hasFDerivAt)
        imCLM.hasFDerivAt).congr_fderiv (by ext w; simp)
    refine ((e₁.add e₂).sub_const (γ₁ 0)).congr_fderiv ?_
    ext w; simp [hL]
  have hdet : L.det ≠ 0 := by
    rw [hL, det_reCLM_smulRight_add]
    exact hpos.ne'
  set e := L.toContinuousLinearEquivOfDetNeZero hdet
  have hFd' : HasFDerivAt F (e : ℂ →L[ℝ] ℂ) 0 := hFd.congr_fderiv (by ext; simp [e])
  have h0 : ContDiffAt ℝ n F 0 := hFc.self_of_nhds
  set Φ₀ := h0.toOpenPartialHomeomorph F hFd' hn'
  have hΦ₀ : (Φ₀ : ℂ → ℂ) = F := ContDiffAt.toOpenPartialHomeomorph_coe h0 hFd' hn'
  have hmem : (0 : ℂ) ∈ Φ₀.source := h0.mem_toOpenPartialHomeomorph_source hFd' hn'
  have hdpos : ∀ᶠ w in 𝓝 (0 : ℂ), 0 < (fderiv ℝ F w).det := by
    have hc : ContinuousAt (fun w => (fderiv ℝ F w).det) 0 :=
      ContinuousLinearMap.continuous_det.continuousAt.comp (h0.continuousAt_fderiv hn')
    refine hc.eventually (eventually_gt_nhds ?_)
    show 0 < (fderiv ℝ F 0).det
    rw [hFd.fderiv, hL, det_reCLM_smulRight_add]
    exact hpos
  have hF0 : F 0 = γ₁ 0 := by simp [hF, h₀]
  have hNev : ∀ᶠ w in 𝓝 (0 : ℂ), F w ∈ N :=
    h0.continuousAt.preimage_mem_nhds (by rwa [hF0])
  obtain ⟨r₀, hr₀, hsub⟩ := Metric.eventually_nhds_iff.1
    (((Φ₀.open_source.eventually_mem hmem).and hdpos).and (hFc.and hNev))
  set r := min r₀ δ with hr
  have hball : ball (0 : ℂ) r ⊆ Φ₀.source := fun w hw =>
    (hsub ((mem_ball.1 hw).trans_le (min_le_left _ _))).1.1
  refine ⟨r, lt_min hr₀ hδ, min_le_right _ _, Φ₀.restrOpen (ball 0 r) isOpen_ball, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp [inter_eq_right.2 hball]
  · intro z hz
    obtain ⟨w, hw, rfl⟩ : ∃ w, w ∈ (Φ₀.restrOpen (ball 0 r) isOpen_ball).source ∧
        Φ₀.restrOpen (ball 0 r) isOpen_ball w = z :=
      ⟨_, (Φ₀.restrOpen (ball 0 r) isOpen_ball).map_target hz,
        (Φ₀.restrOpen (ball 0 r) isOpen_ball).right_inv hz⟩
    have := (hsub ((mem_ball.1 hw.2).trans_le (min_le_left _ _))).2.2
    simpa [hΦ₀] using this
  · simp [hΦ₀, hF0]
  · intro s
    simp [hΦ₀, hF, h₀]
  · intro t
    simp [hΦ₀, hF]
  · intro w hw
    simp only [OpenPartialHomeomorph.coe_restrOpen, hΦ₀]
    exact (hsub ((mem_ball.1 hw.2).trans_le (min_le_left _ _))).2.1.contDiffWithinAt
  · intro z hz
    set Φ := Φ₀.restrOpen (ball 0 r) isOpen_ball
    have hw := hsub ((mem_ball.1 (Φ.map_target hz).2).trans_le (min_le_left _ _))
    have hd := (hw.2.1.differentiableAt hn').hasFDerivAt
    refine (Φ.contDiffAt_symm hz
      (f₀' := (fderiv ℝ F (Φ.symm z)).toContinuousLinearEquivOfDetNeZero hw.1.2.ne')
      ?_ ?_).contDiffWithinAt
    · exact (hd.congr_fderiv (by ext; simp)).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp [Φ, hΦ₀])
    · exact hw.2.1.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp [Φ, hΦ₀])
  · intro w hw
    simp only [OpenPartialHomeomorph.coe_restrOpen, hΦ₀]
    exact (hsub ((mem_ball.1 hw.2).trans_le (min_le_left _ _))).1.2

/-- Two curves through the point `p` with positively independent velocities in the chart at `p`
are the axes of a straightening chart, traversed with constant speed.  The domain may be confined
to a neighbourhood `U ρ` that depends on the window `ρ` of parameters within which the chart
detects the curves. -/
theorem exists_straightening_pair {n : ℕ∞} (hn : n ≠ 0) {p : S} {γ₁ γ₂ : ℝ → S}
    (e₁ : γ₁ 0 = p) (e₂ : γ₂ 0 = p)
    (h₁ : ∀ᶠ s in 𝓝 0, γ₁ s ∈ (chartAt ℂ p).source ∧ ContDiffAt ℝ n (chartAt ℂ p ∘ γ₁) s)
    (h₂ : ∀ᶠ t in 𝓝 0, γ₂ t ∈ (chartAt ℂ p).source ∧ ContDiffAt ℝ n (chartAt ℂ p ∘ γ₂) t)
    {v₁ v₂ : ℂ} (d₁ : HasDerivAt (chartAt ℂ p ∘ γ₁) v₁ 0)
    (d₂ : HasDerivAt (chartAt ℂ p ∘ γ₂) v₂ 0) (hpos : 0 < (conj v₁ * v₂).im)
    {U : ℝ → Set S} (hU : ∀ ρ, 0 < ρ → U ρ ∈ 𝓝 p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r ρ, 0 < r ∧ r ≤ ρ ∧ ρ ≤ δ ∧ ∃ Ψ : OpenPartialHomeomorph S ℂ, IsStraightening n p Ψ ∧
      Ψ.source ⊆ U ρ ∧ (∀ u : ℝ, |u| < 1 → Ψ.symm u = γ₁ (r * u)) ∧
      (∀ u : ℝ, |u| < 1 → Ψ.symm (u * I) = γ₂ (r * u)) ∧
      ∀ x ∈ Ψ.source, ∀ v : ℝ, |v| < ρ →
        (γ₁ v = x → (Ψ x).im = 0) ∧ (γ₂ v = x → (Ψ x).re = 0) := by
  set φ := chartAt ℂ p
  have hp : p ∈ φ.source := mem_chart_source ℂ p
  obtain ⟨δ₁, hδ₁, hs⟩ := Metric.eventually_nhds_iff.1 (h₁.and h₂)
  obtain ⟨ρ, hρ, hρle, Φ₁, hsrc₁, htgt₁, hΦ0, hΦ₁, hΦ₂, hΦc, hΦc', hdet⟩ :=
    exists_plane_model hn (h₁.mono fun s hs => hs.2) (h₂.mono fun t ht => ht.2)
      (by simp [e₁, e₂]) d₁ d₂ hpos (N := φ.target)
      (by simpa [e₁] using φ.open_target.mem_nhds (φ.map_source hp)) (lt_min hδ hδ₁)
  have hΦp : Φ₁ 0 = φ p := by simpa [e₁] using hΦ0
  have h0s : (0 : ℂ) ∈ Φ₁.source := by rw [hsrc₁]; exact mem_ball_self hρ
  have hN : φ.symm ⁻¹' U ρ ∈ 𝓝 (φ p) :=
    (φ.continuousAt_symm (φ.map_source hp)).preimage_mem_nhds
      (by rw [φ.left_inv hp]; exact hU ρ hρ)
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.mem_nhds_iff.1
    ((Φ₁.continuousAt h0s).preimage_mem_nhds (t := φ.symm ⁻¹' U ρ) (by rwa [hΦp]))
  set r := min r₀ ρ with hrdef
  have hr : 0 < r := lt_min hr₀ hρ
  have hrle : r ≤ ρ := min_le_right _ _
  set Φ := Φ₁.restrOpen (ball 0 r) isOpen_ball with hΦdef
  have hsrc : Φ.source = ball 0 r := by
    rw [hΦdef, OpenPartialHomeomorph.restrOpen_source, hsrc₁]
    exact inter_eq_right.2 (ball_subset_ball hrle)
  have hΦcoe : (Φ : ℂ → ℂ) = Φ₁ := rfl
  have hΦscoe : (Φ.symm : ℂ → ℂ) = Φ₁.symm := rfl
  have hsub₁ : Φ.source ⊆ Φ₁.source := fun w hw => hw.1
  have htsub : Φ.target ⊆ Φ₁.target := fun z hz => hz.1
  have htgt : Φ.target ⊆ φ.target ∩ φ.symm ⁻¹' U ρ := fun z hz => by
    refine ⟨htgt₁ (htsub hz), ?_⟩
    have h := hr₀U (ball_subset_ball (min_le_left r₀ ρ) (hsrc ▸ Φ.map_target hz))
    have hz' : Φ₁ (Φ.symm z) = z := Φ.right_inv hz
    rwa [mem_preimage, hz'] at h
  set sc : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero (r⁻¹ : ℝ) (inv_ne_zero hr.ne') with hsc
  have hscs : ∀ w, sc.symm w = (r : ℝ) • w := fun w => by simp [hsc]
  set Ψ := φ.trans (Φ.symm.trans sc.toOpenPartialHomeomorph) with hΨ
  have hsymm : ∀ w, Ψ.symm w = φ.symm (Φ (r • w)) := fun w => by simp [hΨ, hscs]
  have happ : ∀ x, Ψ x = r⁻¹ • Φ.symm (φ x) := fun x => by simp [hΨ, hsc]
  have hmem : ∀ w : ℂ, w ∈ ball (0 : ℂ) 1 ↔ r • w ∈ Φ.source := fun w => by
    rw [hsrc, mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      mul_lt_iff_lt_one_right hr]
  have htgt' : Ψ.target = ball 0 1 := by
    ext w
    simp only [hΨ, OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage,
      Homeomorph.toOpenPartialHomeomorph_target, mem_univ, true_and,
      OpenPartialHomeomorph.symm_target, hmem]
    simp only [Homeomorph.toOpenPartialHomeomorph_symm_apply,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans,
      OpenPartialHomeomorph.symm_symm, Function.comp_apply, hscs]
    exact ⟨fun h => h.1, fun h => ⟨h, (htgt (Φ.map_source h)).1⟩⟩
  have hsrc' : ∀ x, x ∈ Ψ.source ↔ x ∈ φ.source ∧ φ x ∈ Φ.target := fun x => by
    simp [hΨ]
  have hcomp : ∀ w ∈ ball (0 : ℂ) 1, (φ ∘ Ψ.symm) w = Φ (r • w) := fun w hw => by
    rw [Function.comp_apply, hsymm, φ.right_inv (htgt (Φ.map_source ((hmem w).1 hw))).1]
  have hcd : ContDiffOn ℝ n (φ ∘ Ψ.symm) (ball 0 1) := by
    refine ((hΦc.mono hsub₁).comp (f := fun w : ℂ => r • w) (by fun_prop)
      fun w hw => (hmem w).1 hw).congr ?_
    exact hcomp
  refine ⟨r, ρ, hr, hrle, hρle.trans (min_le_left _ _), Ψ,
    ⟨htgt', ?_, ?_, fun x hx => ((hsrc' x).1 hx).1, hcd, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine (hsrc' p).2 ⟨hp, ?_⟩
    have : Φ 0 = φ p := hΦp
    rw [← this]
    exact Φ.map_source (by rw [hsrc]; exact mem_ball_self hr)
  · have : Φ 0 = φ p := hΦp
    rw [happ, ← this, Φ.left_inv (by rw [hsrc]; exact mem_ball_self hr), smul_zero]
  · have hsub : φ '' Ψ.source ⊆ Φ.target := by
      rintro _ ⟨x, hx, rfl⟩
      exact ((hsrc' x).1 hx).2
    refine ((hΦc'.const_smul r⁻¹).mono (hsub.trans htsub)).congr fun z hz => ?_
    obtain ⟨x, hx, rfl⟩ := hz
    simp only [Function.comp_apply, φ, happ, hΦscoe,
      (chartAt ℂ p).left_inv ((hsrc' x).1 hx).1]
  · intro w hw
    have hw' := (hmem w).1 hw
    have hd : HasFDerivAt (fun w : ℂ => Φ (r • w))
        ((fderiv ℝ Φ (r • w)).comp (r • ContinuousLinearMap.id ℝ ℂ)) w :=
      ((((hΦc.mono hsub₁).differentiableOn (by exact_mod_cast hn)).differentiableAt
        (Φ.open_source.mem_nhds hw')).hasFDerivAt).comp w
        ((r • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt)
    have hd' := hd.congr_of_eventuallyEq (eventually_of_mem (isOpen_ball.mem_nhds hw) hcomp)
    rw [hd'.fderiv]
    have : ((fderiv ℝ Φ (r • w)).comp (r • ContinuousLinearMap.id ℝ ℂ)).det =
        (fderiv ℝ Φ (r • w)).det * r ^ Module.finrank ℝ ℂ := by
      show LinearMap.det ((fderiv ℝ Φ (r • w) : ℂ →ₗ[ℝ] ℂ) ∘ₗ (r • LinearMap.id)) = _
      rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one]
    rw [this]
    exact mul_pos (hdet _ (hsub₁ hw')) (by positivity)
  · intro x hx
    have h := (htgt ((hsrc' x).1 hx).2).2
    rwa [mem_preimage, φ.left_inv ((hsrc' x).1 hx).1] at h
  · intro u hu
    have hru : |r * u| < δ₁ := by
      rw [abs_mul, abs_of_pos hr]
      exact lt_of_lt_of_le (mul_lt_of_lt_one_right hr hu) (hrle.trans (hρle.trans (min_le_right _ _)))
    rw [hsymm, show r • (u : ℂ) = ((r * u : ℝ) : ℂ) by simp [Complex.real_smul], hΦcoe, hΦ₁,
      Function.comp_apply, φ.left_inv (hs (by simpa [Real.dist_eq] using hru)).1.1]
  · intro u hu
    have hru : |r * u| < δ₁ := by
      rw [abs_mul, abs_of_pos hr]
      exact lt_of_lt_of_le (mul_lt_of_lt_one_right hr hu) (hrle.trans (hρle.trans (min_le_right _ _)))
    rw [hsymm, show r • ((u : ℂ) * I) = ((r * u : ℝ) : ℂ) * I by
        simp [Complex.real_smul, mul_assoc], hΦcoe, hΦ₂,
      Function.comp_apply, φ.left_inv (hs (by simpa [Real.dist_eq] using hru)).2.1]
  · intro x hx v hv
    obtain ⟨hxs, hxt⟩ := (hsrc' x).1 hx
    have hvs : (v : ℂ) ∈ Φ₁.source := by rw [hsrc₁]; simpa [mem_ball_zero_iff] using hv
    have hvs' : (v : ℂ) * I ∈ Φ₁.source := by rw [hsrc₁]; simpa [mem_ball_zero_iff] using hv
    have hval : Ψ x = r⁻¹ • Φ₁.symm (φ x) := happ x
    refine ⟨fun he => ?_, fun he => ?_⟩
    · have h1 : Φ₁ (v : ℂ) = φ x := by rw [hΦ₁, Function.comp_apply, he]
      rw [hval, ← h1, Φ₁.left_inv hvs]
      simp
    · have h1 : Φ₁ ((v : ℂ) * I) = φ x := by rw [hΦ₂, Function.comp_apply, he]
      rw [hval, ← h1, Φ₁.left_inv hvs']
      simp

variable [RiemannSurface S] {a b c : Fin d → Circle → S}

/-- The curves of a family are closed. -/
theorem _root_.HeegaardFloer.CurveFamily.IsCurveFamily.isClosed_range (hc : IsCurveFamily c)
    (k : Fin d) : IsClosed (range (c k)) :=
  (isCompact_range (hc.continuous k)).isClosed

/-- Near one of its points a family of curves consists of the arc through it alone. -/
theorem exists_isOpen_arc (hc : IsCurveFamily c) (i : Fin d) (θ₀ : ℝ) {A : Set ℝ}
    (hA : A ∈ 𝓝 θ₀) :
    ∃ U : Set S, IsOpen U ∧ c i (Circle.exp θ₀) ∈ U ∧
      ∀ k s, c k s ∈ U → k = i ∧ ∃ θ ∈ A, s = Circle.exp θ := by
  have ho : IsOpenMap Circle.exp := Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap
  obtain ⟨W, hWA, hW, hθ⟩ := _root_.mem_nhds_iff.1 (ho.image_mem_nhds hA)
  set K : Set S := (⋃ (k : Fin d) (_ : k ≠ i), range (c k)) ∪ c i '' Wᶜ
  have hK : IsClosed K := by
    refine IsClosed.union ?_ (hW.isClosed_compl.isCompact.image (hc.continuous i)).isClosed
    exact (Set.toFinite _).isClosed_biUnion fun k _ => hc.isClosed_range k
  refine ⟨Kᶜ, hK.isOpen_compl, ?_, fun k s hs => ?_⟩
  · rintro (h | ⟨s, hs, he⟩)
    · obtain ⟨k, hk, hm⟩ := mem_iUnion₂.1 h
      exact Set.disjoint_left.1 (hc.disjoint hk) hm ⟨_, rfl⟩
    · exact hs (hc.injective i he ▸ hθ)
  · by_cases hk : k = i
    · subst hk
      by_contra hne
      refine hs (Or.inr ⟨s, fun hsW => hne ⟨rfl, ?_⟩, rfl⟩)
      obtain ⟨θ, hθA, rfl⟩ := hWA hsW
      exact ⟨θ, hθA, rfl⟩
    · exact absurd (show c k s ∈ K from Or.inl (mem_iUnion₂.2 ⟨k, hk, s, rfl⟩)) hs

/-- A curve of a family as a path through its point at `θ₀`, with speed `σ`. -/
theorem eventually_contDiffAt_curve {n : ℕ∞} {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) n fun θ : ℝ => c (Circle.exp θ)) (θ₀ σ : ℝ) :
    ∀ᶠ u in 𝓝 (0 : ℝ), c (Circle.exp (θ₀ + σ * u)) ∈ (chartAt ℂ (c (Circle.exp θ₀))).source ∧
      ContDiffAt ℝ n (chartAt ℂ (c (Circle.exp θ₀)) ∘ fun u => c (Circle.exp (θ₀ + σ * u))) u := by
  set φ := chartAt ℂ (c (Circle.exp θ₀))
  have hg : Continuous fun u : ℝ => c (Circle.exp (θ₀ + σ * u)) :=
    hc.continuous.comp (f := fun u : ℝ => θ₀ + σ * u) (by fun_prop)
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), c (Circle.exp (θ₀ + σ * u)) ∈ φ.source :=
    hg.continuousAt.preimage_mem_nhds (φ.open_source.mem_nhds (by simp [φ]))
  filter_upwards [hev] with u hu
  refine ⟨hu, ?_⟩
  have hle : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have : IsManifold 𝓘(ℝ, ℂ) n S := IsManifold.of_le hle
  have h : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n φ (c (Circle.exp (θ₀ + σ * u))) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hu
  have hl : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) n (fun u : ℝ => θ₀ + σ * u) u :=
    (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).contMDiffAt
  exact contMDiffAt_iff_contDiffAt.1 (h.comp u ((hc _).comp u hl))

/-- The velocity of that path at its point, in the chart there. -/
theorem hasDerivAt_curve {c : Circle → S}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) (θ₀ σ : ℝ) :
    HasDerivAt (chartAt ℂ (c (Circle.exp θ₀)) ∘ fun u => c (Circle.exp (θ₀ + σ * u)))
      ((σ : ℂ) * velocity c (Circle.exp θ₀)) 0 := by
  have h1 : HasDerivAt (fun u : ℝ => θ₀ + σ * u) σ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul σ).const_add θ₀
  have h2 := (hasDerivAt_velocity hc θ₀).scomp_of_eq (0 : ℝ) h1 (by simp)
  rwa [Complex.real_smul] at h2

/-- **A crossing chart**: at a common point of `a i` and `b j` a straightening chart in which
the two families are the two axes and these curves are traversed with constant speed. -/
theorem exists_straightening_crossing {n : ℕ∞} (hn : n ≠ 0) (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b)
    (hna : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) n fun θ : ℝ => a k (Circle.exp θ))
    (hnb : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) n fun θ : ℝ => b k (Circle.exp θ))
    {i j : Fin d} {θ φ : ℝ} (h : a i (Circle.exp θ) = b j (Circle.exp φ))
    {U : Set S} (hU : U ∈ 𝓝 (a i (Circle.exp θ))) :
    ∃ (r : ℝ) (σ : ℝ) (Ψ : OpenPartialHomeomorph S ℂ), 0 < r ∧ r < 1 ∧
      (σ = r ∨ σ = -r) ∧
      0 < σ * (conj (velocity (a i) (Circle.exp θ)) * velocity (b j) (Circle.exp φ)).im ∧
      IsStraightening n (a i (Circle.exp θ)) Ψ ∧ Ψ.source ⊆ U ∧
      (∀ u : ℝ, |u| < 1 → Ψ.symm u = a i (Circle.exp (θ + r * u))) ∧
      (∀ u : ℝ, |u| < 1 → Ψ.symm (u * I) = b j (Circle.exp (φ + σ * u))) ∧
      ∀ x ∈ Ψ.source, (x ∈ ⋃ k, range (a k) ↔ (Ψ x).im = 0) ∧
        (x ∈ ⋃ k, range (b k) ↔ (Ψ x).re = 0) := by
  set p := a i (Circle.exp θ) with hp
  set κ := (conj (velocity (a i) (Circle.exp θ)) * velocity (b j) (Circle.exp φ)).im with hκ
  have hκ0 : κ ≠ 0 := hab i j _ _ h
  obtain ⟨s, hs, hspos⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * κ := by
    rcases lt_or_gt_of_ne hκ0 with hlt | hgt
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  choose Ua hUa hpa haU using fun ρ : {ρ : ℝ // 0 < ρ} => exists_isOpen_arc ha i θ
    (A := Ioo (θ - ρ.1) (θ + ρ.1)) (Ioo_mem_nhds (by linarith [ρ.2]) (by linarith [ρ.2]))
  choose Ub hUb hpb hbU using fun ρ : {ρ : ℝ // 0 < ρ} => exists_isOpen_arc hb j φ
    (A := Ioo (φ - ρ.1) (φ + ρ.1)) (Ioo_mem_nhds (by linarith [ρ.2]) (by linarith [ρ.2]))
  have h₁ : HasDerivAt (chartAt ℂ p ∘ fun u => a i (Circle.exp (θ + 1 * u)))
      (((1 : ℝ) : ℂ) * velocity (a i) (Circle.exp θ)) 0 := hasDerivAt_curve (ha.contMDiff i) θ 1
  have h₂ : HasDerivAt (chartAt ℂ p ∘ fun u => b j (Circle.exp (φ + s * u)))
      ((s : ℂ) * velocity (b j) (Circle.exp φ)) 0 := by
    have := hasDerivAt_curve (hb.contMDiff j) φ s
    rwa [← h] at this
  obtain ⟨r, ρ, hr, hrρ, hρle, Ψ, hΨ, hsub, hsa, hsb, haxis⟩ := exists_straightening_pair hn
    (p := p) (γ₁ := fun u => a i (Circle.exp (θ + 1 * u)))
    (γ₂ := fun u => b j (Circle.exp (φ + s * u))) (by simp [hp]) (by simpa using h.symm)
    (eventually_contDiffAt_curve (hna i) θ 1)
    (by
      have := eventually_contDiffAt_curve (hnb j) φ s
      rwa [← h] at this) h₁ h₂
    (by
      simpa [Complex.conj_ofReal, hκ, mul_left_comm, Complex.im_ofReal_mul] using hspos)
    (U := fun ρ => if hρ : 0 < ρ then U ∩ (Ua ⟨ρ, hρ⟩ ∩ Ub ⟨ρ, hρ⟩) else univ)
    (fun ρ hρ => by
      rw [dif_pos hρ]
      exact inter_mem hU (inter_mem ((hUa _).mem_nhds (hpa _))
        ((hUb _).mem_nhds (by rw [h]; exact hpb _))))
    (δ := 1 / 2) (by norm_num)
  have hρ : 0 < ρ := hr.trans_le hrρ
  rw [dif_pos hρ] at hsub
  simp only [one_mul] at hsa
  refine ⟨r, s * r, Ψ, hr, by linarith, ?_, ?_, hΨ, fun x hx => (hsub hx).1, hsa,
    fun u hu => by rw [hsb u hu, mul_assoc], fun x hx => ?_⟩
  · rcases hs with rfl | rfl <;> simp
  · nlinarith
  have hx1 : Ψ x ∈ ball (0 : ℂ) 1 := hΨ.target_eq ▸ Ψ.map_source hx
  refine ⟨⟨fun hxa => ?_, fun h0 => ?_⟩, ⟨fun hxb => ?_, fun h0 => ?_⟩⟩
  · obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hxa
    obtain ⟨rfl, θ', hθ', rfl⟩ := haU _ k t (hsub hx).2.1
    exact (haxis _ hx (θ' - θ) (abs_lt.2 ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩)).1 (by simp)
  · refine mem_iUnion.2 ⟨i, Circle.exp (θ + r * (Ψ x).re), ?_⟩
    have hu : |(Ψ x).re| < 1 :=
      (Complex.abs_re_le_norm _).trans_lt (mem_ball_zero_iff.1 hx1)
    rw [← hsa _ hu, show ((Ψ x).re : ℂ) = Ψ x from Complex.ext rfl (by simp [h0]), Ψ.left_inv hx]
  · obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hxb
    obtain ⟨rfl, φ', hφ', rfl⟩ := hbU _ k t (hsub hx).2.2
    have hv : |φ' - φ| < ρ := abs_lt.2 ⟨by linarith [hφ'.1], by linarith [hφ'.2]⟩
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    refine (haxis _ hx (s * (φ' - φ)) ?_).2 ?_
    · rcases hs with rfl | rfl <;> simpa [abs_sub_comm] using hv
    · rw [show φ + s * (s * (φ' - φ)) = φ' by rw [← mul_assoc, hss]; ring]
  · refine mem_iUnion.2 ⟨j, Circle.exp (φ + s * r * (Ψ x).im), ?_⟩
    have hu : |(Ψ x).im| < 1 :=
      (Complex.abs_im_le_norm _).trans_lt (mem_ball_zero_iff.1 hx1)
    rw [show s * r * (Ψ x).im = s * (r * (Ψ x).im) by ring, ← hsb _ hu,
      show ((Ψ x).im : ℂ) * I = Ψ x from Complex.ext (by simp [h0]) (by simp), Ψ.left_inv hx]

/-- **A chart at a point of one family**: at a point of the curve `c i` a straightening chart
with domain in a given neighbourhood, in which the family is the real axis and the curve is
traversed with constant positive speed. -/
theorem exists_straightening_arc {n : ℕ∞} (hn : n ≠ 0) (hc : IsCurveFamily c)
    (hnc : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) n fun θ : ℝ => c k (Circle.exp θ)) (i : Fin d)
    (θ : ℝ) {U : Set S} (hU : U ∈ 𝓝 (c i (Circle.exp θ))) :
    ∃ (r : ℝ) (Ψ : OpenPartialHomeomorph S ℂ), 0 < r ∧ r < 1 ∧
      IsStraightening n (c i (Circle.exp θ)) Ψ ∧ Ψ.source ⊆ U ∧
      (∀ u : ℝ, |u| < 1 → Ψ.symm u = c i (Circle.exp (θ + r * u))) ∧
      ∀ x ∈ Ψ.source, (x ∈ ⋃ k, range (c k) ↔ (Ψ x).im = 0) := by
  set p := c i (Circle.exp θ) with hp
  set φ := chartAt ℂ p with hφ
  set v := velocity (c i) (Circle.exp θ) with hv
  have hv0 : v ≠ 0 := hc.velocity_ne_zero i _
  choose V hV hpV hcV using fun ρ : {ρ : ℝ // 0 < ρ} => exists_isOpen_arc hc i θ
    (A := Ioo (θ - ρ.1) (θ + ρ.1)) (Ioo_mem_nhds (by linarith [ρ.2]) (by linarith [ρ.2]))
  set g : ℝ → S := fun u => φ.symm (φ p + u * (I * v)) with hg
  have hline : Continuous fun u : ℝ => φ p + u * (I * v) := by fun_prop
  have hev : ∀ᶠ u : ℝ in 𝓝 0, φ p + u * (I * v) ∈ φ.target :=
    hline.continuousAt.preimage_mem_nhds
      (φ.open_target.mem_nhds (by simp [hφ]))
  have hg₂ : ∀ᶠ u in 𝓝 (0 : ℝ), g u ∈ φ.source ∧ ContDiffAt ℝ n (φ ∘ g) u := by
    filter_upwards [hev.eventually_nhds] with u hu
    refine ⟨φ.map_target hu.self_of_nhds, ?_⟩
    have h : ContDiffAt ℝ n (fun u : ℝ => φ p + u * (I * v)) u :=
      contDiffAt_const.add (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const)
    exact h.congr_of_eventuallyEq (hu.mono fun w hw => φ.right_inv hw)
  have hd₂ : HasDerivAt (φ ∘ g) (I * v) 0 := by
    have h : HasDerivAt (fun u : ℝ => φ p + u * (I * v)) (I * v) 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (I * v)).const_add (φ p)
    exact h.congr_of_eventuallyEq (hev.mono fun w hw => φ.right_inv hw)
  obtain ⟨r, ρ, hr, hrρ, hρle, Ψ, hΨ, hsub, hsc, -, haxis⟩ := exists_straightening_pair hn
    (p := p) (γ₁ := fun u => c i (Circle.exp (θ + 1 * u))) (γ₂ := g) (by simp [hp])
    (by simpa [hg] using φ.left_inv (mem_chart_source ℂ p))
    (eventually_contDiffAt_curve (hnc i) θ 1) hg₂ (hasDerivAt_curve (hc.contMDiff i) θ 1) hd₂
    (by
      rw [← hv, show conj (((1 : ℝ) : ℂ) * v) * (I * v) = I * (conj v * v) by push_cast; simp; ring,
        ← Complex.normSq_eq_conj_mul_self, Complex.I_mul_im, Complex.ofReal_re]
      exact Complex.normSq_pos.2 hv0)
    (U := fun ρ => if hρ : 0 < ρ then U ∩ V ⟨ρ, hρ⟩ else univ)
    (fun ρ hρ => by rw [dif_pos hρ]; exact inter_mem hU ((hV _).mem_nhds (hpV _)))
    (δ := 1 / 2) (by norm_num)
  have hρ : 0 < ρ := hr.trans_le hrρ
  rw [dif_pos hρ] at hsub
  simp only [one_mul] at hsc
  refine ⟨r, Ψ, hr, by linarith, hΨ, fun x hx => (hsub hx).1, hsc,
    fun x hx => ⟨fun hxc => ?_, fun h0 => ?_⟩⟩
  · obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hxc
    obtain ⟨rfl, θ', hθ', rfl⟩ := hcV _ k t (hsub hx).2
    exact (haxis _ hx (θ' - θ) (abs_lt.2 ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩)).1 (by simp)
  · refine mem_iUnion.2 ⟨i, Circle.exp (θ + r * (Ψ x).re), ?_⟩
    have hu : |(Ψ x).re| < 1 := (Complex.abs_re_le_norm _).trans_lt
      (mem_ball_zero_iff.1 (hΨ.target_eq ▸ Ψ.map_source hx))
    rw [← hsc _ hu, show ((Ψ x).re : ℂ) = Ψ x from Complex.ext rfl (by simp [h0]), Ψ.left_inv hx]

end FloerAnalysis
