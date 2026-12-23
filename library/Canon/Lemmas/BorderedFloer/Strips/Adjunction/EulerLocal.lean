/-
Squares of defining functions of a curve, mixed by a partition of unity, and a transverse field.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Velocity
import Canon.Lemmas.BorderedFloer.DiagramExistence.CrossingCharts
import Canon.Lemmas.FloerAnalysis.IND.RegionFields
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FloerAnalysis.IND.Field
import Canon.Lemmas.FloerAnalysis.Stab.CrossFunction

/-!
# The derivative along a field of mixed squares

Near a point of an embedded curve a smooth straightening chart has the curve as its real axis.  A
function that vanishes on the axis is there the height times a number, up to a smaller term.  So
where squares of such functions are mixed by weights that add up to one, the derivative of the
mixture along a field that crosses the curve is, divided by the height, near a number other than
zero, and does not vanish off the curve.

## Main results

* `BorderedFloer.Strips.Adjunction.fieldSlope`: the derivative along a field.
* `BorderedFloer.Strips.Adjunction.exists_axisChart`: the chart along a curve.
* `BorderedFloer.Strips.Adjunction.eventually_fieldSlope_sum_ne_zero`: the mixture.
-/

open Set Filter Metric FloerAnalysis FloerAnalysis.RegionIndex FloerAnalysis.TransverseField
open scoped Manifold ContDiff Topology ComplexConjugate Real

noncomputable section

namespace BorderedFloer.Strips.Adjunction

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The product of the conjugate gradient of a function with a field. -/
def gradientPairing (g : S → ℝ) (V : S → ℂ) (p : S) : ℂ :=
  conj (chartGradient g p) * V p

/-- The derivative of a function along a field. -/
def fieldSlope (g : S → ℝ) (V : S → ℂ) (p : S) : ℝ :=
  fderiv ℝ (g ∘ (chartAt ℂ p).symm) (chartAt ℂ p p) (V p)

/-- It is the real part of the pairing with the gradient. -/
theorem re_gradientPairing (g : S → ℝ) (V : S → ℂ) (p : S) :
    (gradientPairing g V p).re = fieldSlope g V p :=
  (apply_eq_re _ _).symm

/-- The slope depends only on the germ of the function. -/
theorem fieldSlope_congr {f g : S → ℝ} (V : S → ℂ) {p : S} (h : f =ᶠ[𝓝 p] g) :
    fieldSlope f V p = fieldSlope g V p := by
  rw [← re_gradientPairing, ← re_gradientPairing, gradientPairing, gradientPairing,
    chartGradient_congr h]

variable [RiemannSurface S] {V : S → ℂ}

/-- A straightening chart is smooth. -/
private theorem contMDiffOn_straightening {p : S} {Ψ : OpenPartialHomeomorph S ℂ}
    (h : FloerAnalysis.IsStraightening ⊤ p Ψ) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Ψ Ψ.source := by
  refine ((contMDiffOn_iff_contDiffOn.2 h.contDiffOn_symm).comp
    ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := p)).mono h.source_subset)
    (fun x hx => mem_image_of_mem _ hx)).congr fun x hx => ?_
  simp only [Function.comp_apply, (chartAt ℂ p).left_inv (h.source_subset hx)]

/-- The inverse of a straightening chart is smooth. -/
private theorem contMDiffOn_straightening_symm {p : S} {Ψ : OpenPartialHomeomorph S ℂ}
    (h : FloerAnalysis.IsStraightening ⊤ p Ψ) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Ψ.symm Ψ.target := by
  have hsub : MapsTo Ψ.symm Ψ.target (chartAt ℂ p).source := fun z hz =>
    h.source_subset (Ψ.map_target hz)
  refine ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := p)).comp
    (contMDiffOn_iff_contDiffOn.2 (h.target_eq ▸ h.contDiffOn :
      ContDiffOn ℝ ∞ (chartAt ℂ p ∘ Ψ.symm) Ψ.target))
    fun z hz => (chartAt ℂ p).map_source (hsub hz)).congr fun z hz => ?_
  simp only [Function.comp_apply, (chartAt ℂ p).left_inv (hsub hz)]

/-- The pairing in any holomorphic chart. -/
theorem gradientPairing_eq {g : S → ℝ} {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {p : S} (hp : p ∈ φ.source)
    (hg : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 g p) :
    gradientPairing g V p =
      conj (dualVector (fderiv ℝ (g ∘ φ.symm) (φ p))) * component V φ p := by
  rw [gradientPairing, chartGradient_eq hφ hp (differentiableAt_comp_symm hg hφ hp), map_mul,
    Complex.conj_conj, component]
  ring

/-- The pairing of a smooth function with a continuous field is continuous. -/
theorem continuousOn_gradientPairing (hV : IsContinuousField V) {g : S → ℝ} {U : Set S}
    (hU : IsOpen U) (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 g U) :
    ContinuousOn (gradientPairing g V) U := by
  intro p hp
  set φ := chartAt ℂ p
  have hps := mem_chart_source ℂ p
  have hO : φ.source ∩ U ∈ 𝓝 p := inter_mem (φ.open_source.mem_nhds hps) (hU.mem_nhds hp)
  have hG := contDiffOn_comp_symm (n := 1) hg (chartAt_mem p)
  have hopen := φ.isOpen_inter_preimage_symm hU
  have hmem : φ p ∈ φ.target ∩ φ.symm ⁻¹' U :=
    ⟨φ.map_source hps, by rwa [mem_preimage, φ.left_inv hps]⟩
  have hd : ContinuousAt (fun y => fderiv ℝ (g ∘ φ.symm) (φ y)) p :=
    ((hG.continuousOn_fderiv_of_isOpen hopen le_rfl).continuousAt (hopen.mem_nhds hmem)).comp
      (φ.continuousAt hps)
  have hdual : ContinuousAt (fun y => dualVector (fderiv ℝ (g ∘ φ.symm) (φ y))) p := by
    have hev : ∀ v : ℂ, ContinuousAt (fun y => fderiv ℝ (g ∘ φ.symm) (φ y) v) p := fun v =>
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt.comp hd
    exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
      ((hev 1).prodMk (hev Complex.I)) |>.congr (Eventually.of_forall fun y => by
        apply Complex.ext <;> simp [dualVector, Complex.equivRealProdCLM_symm_apply])
  refine (((Complex.continuous_conj.continuousAt.comp hdual).mul
    ((hV φ (chartAt_mem p)).continuousAt (φ.open_source.mem_nhds hps))).congr ?_).continuousWithinAt
  filter_upwards [hO] with y hy
  exact (gradientPairing_eq (chartAt_mem p) hy.1
    (hg.contMDiffAt (hU.mem_nhds hy.2))).symm

/-- The slope of a smooth function is continuous. -/
theorem continuousAt_fieldSlope (hV : IsContinuousField V) {g : S → ℝ} {p : S}
    (hg : ∀ᶠ y in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 g y) :
    ContinuousAt (fieldSlope g V) p := by
  obtain ⟨U, hU, hUo, hp⟩ := eventually_nhds_iff.1 hg
  have h := ((continuousOn_gradientPairing hV hUo fun y hy =>
    (hU y hy).contMDiffWithinAt).continuousAt (hUo.mem_nhds hp))
  exact (Complex.continuous_re.continuousAt.comp h).congr
    (Eventually.of_forall fun y => re_gradientPairing g V y)

/-- An embedded curve that is smooth near a point is smooth, read in the chart there, run from
the point with any speed. -/
theorem eventually_smooth_turn {c : Circle → S} (hc : Continuous c) {s : Circle}
    (hs : ∀ᶠ t in 𝓝 s, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c t) (σ : ℝ) :
    ∀ᶠ u in 𝓝 (0 : ℝ), c (s * Circle.exp (σ * u)) ∈ (chartAt ℂ (c s)).source ∧
      ContDiffAt ℝ (∞ : ℕ∞ω) (chartAt ℂ (c s) ∘ fun u => c (s * Circle.exp (σ * u))) u := by
  have hrot : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun u : ℝ => s * Circle.exp (σ * u) :=
    contMDiff_const.mul ((contMDiff_circleExp.of_le le_top).comp
      (contDiff_const.mul contDiff_id).contMDiff)
  have h0 : Tendsto (fun u : ℝ => s * Circle.exp (σ * u)) (𝓝 0) (𝓝 s) := by
    simpa using hrot.continuous.tendsto 0
  filter_upwards [(hc.continuousAt.tendsto.comp h0).eventually_mem
    ((chartAt ℂ (c s)).open_source.mem_nhds (mem_chart_source ℂ _)), h0.eventually hs] with u hu hu'
  exact ⟨hu, contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas _) hu).comp u (ContMDiffAt.comp u (g := c) hu' (hrot u)))⟩

/-- **A chart along a curve.**  Near a point at which it is smooth with non-zero velocity an
embedded curve that is all of a set there is the real axis of a smooth chart, in which the field
that crosses the curve rises or falls. -/
theorem exists_axisChart {A : Set S} {c : Circle → S} (hc : Topology.IsEmbedding c) {s : Circle}
    (hs : ∀ᶠ t in 𝓝 s, ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c t)
    (hv : HeegaardFloer.velocity c s ≠ 0) (hsub : range c ⊆ A)
    (hA : ∀ᶠ x in 𝓝 (c s), x ∈ A → x ∈ range c) :
    ∃ Ψ : OpenPartialHomeomorph S ℂ, Ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S ∧
      c s ∈ Ψ.source ∧ (∀ y ∈ Ψ.source, y ∈ A ↔ (Ψ y).im = 0) ∧
      fieldSlope (fun y => (Ψ y).im) (fun _ => HeegaardFloer.velocity c s) (c s) = 0 ∧
      ((conj (HeegaardFloer.velocity c s) * V (c s)).im ≠ 0 →
        fieldSlope (fun y => (Ψ y).im) V (c s) ≠ 0) := by
  set p := c s with hp
  set φ := chartAt ℂ p with hφ
  have hps := mem_chart_source ℂ p
  set v := HeegaardFloer.velocity c s with hvdef
  set γ₁ : ℝ → S := fun u => c (s * Circle.exp u) with hγ₁
  set γ₂ : ℝ → S := fun u => φ.symm (φ p + u * (Complex.I * v)) with hγ₂
  have h₁ : ∀ᶠ u in 𝓝 (0 : ℝ), γ₁ u ∈ φ.source ∧ ContDiffAt ℝ (∞ : ℕ∞ω) (φ ∘ γ₁) u := by
    have h := eventually_smooth_turn hc.continuous hs 1
    simp only [one_mul] at h
    exact h
  have hline : Continuous fun u : ℝ => φ p + u * (Complex.I * v) := by fun_prop
  have hev : ∀ᶠ u : ℝ in 𝓝 0, φ p + u * (Complex.I * v) ∈ φ.target :=
    hline.continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds (by simp [hφ]))
  have h₂ : ∀ᶠ u in 𝓝 (0 : ℝ), γ₂ u ∈ φ.source ∧ ContDiffAt ℝ (∞ : ℕ∞ω) (φ ∘ γ₂) u := by
    filter_upwards [hev.eventually_nhds] with u hu
    refine ⟨φ.map_target hu.self_of_nhds, ?_⟩
    have h : ContDiffAt ℝ (∞ : ℕ∞ω) (fun u : ℝ => φ p + u * (Complex.I * v)) u :=
      contDiffAt_const.add (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const)
    exact h.congr_of_eventuallyEq (hu.mono fun w hw => φ.right_inv hw)
  have hd₁ : HasDerivAt (φ ∘ γ₁) v 0 := Gluing.hasDerivAt_velocity hs.self_of_nhds
  have hd₂ : HasDerivAt (φ ∘ γ₂) (Complex.I * v) 0 := by
    have h : HasDerivAt (fun u : ℝ => φ p + u * (Complex.I * v)) (Complex.I * v) 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
        (Complex.I * v)).const_add (φ p)
    exact h.congr_of_eventuallyEq (hev.mono fun w hw => φ.right_inv hw)
  obtain ⟨r, ρ, hr, -, -, Ψ, hΨ, hsrc, hsc, -, haxis⟩ :=
    exists_straightening_pair (n := ⊤) (by simp) (p := p) (γ₁ := γ₁) (γ₂ := γ₂) (by simp [hγ₁, hp])
      (by simpa [hγ₂] using φ.left_inv hps) h₁ h₂ hd₁ hd₂
      (by
        rw [show conj v * (Complex.I * v) = Complex.I * (conj v * v) by ring,
          ← Complex.normSq_eq_conj_mul_self, Complex.I_mul_im, Complex.ofReal_re]
        exact Complex.normSq_pos.2 hv)
      (U := fun ρ => {x | x ∈ A → ∃ θ : ℝ, |θ| < ρ ∧ c (s * Circle.exp θ) = x})
      (fun ρ hρ => by
        filter_upwards [hA, eventually_exists_parameter hc s hρ] with x h1 h2
        exact fun hx => h2 (h1 hx))
      one_pos
  have hΨa : Ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S :=
    Ψ.mem_maximalAtlas_of_contMDiffOn (contMDiffOn_straightening hΨ)
      (contMDiffOn_straightening_symm hΨ)
  have hball : ∀ y ∈ Ψ.source, ‖Ψ y‖ < 1 := fun y hy =>
    mem_ball_zero_iff.1 (hΨ.target_eq ▸ Ψ.map_source hy)
  obtain ⟨hdiff, hinj⟩ := injective_fderiv_chart hΨa hΨ.mem_source
  set M := fderiv ℝ (Ψ ∘ φ.symm) (φ p) with hM
  -- the axis is the image of the velocity
  have hMv : (M ((r : ℂ) * v)).im = 0 := by
    have h1 : HasDerivAt (fun u : ℝ => r * u) r 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul r
    have h2 := hd₁.scomp_of_eq (0 : ℝ) h1 (by simp)
    rw [Complex.real_smul] at h2
    have h4 : ((φ ∘ γ₁) ∘ fun u : ℝ => r * u) 0 = φ p := by simp [hγ₁, hp]
    have h3 := (hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h2 h4.symm)
    have h5 : (Ψ ∘ φ.symm) ∘ ((φ ∘ γ₁) ∘ fun u : ℝ => r * u) =ᶠ[𝓝 0] fun u => (u : ℂ) := by
      have hsc' : ∀ᶠ u : ℝ in 𝓝 0, |u| < 1 ∧ γ₁ (r * u) ∈ φ.source :=
        (continuous_abs.continuousAt.eventually_lt continuousAt_const (by simp)).and
          (((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).eventually
            (h₁.mono fun u hu => hu.1))
      filter_upwards [hsc'] with u hu
      simp only [Function.comp_apply, φ.left_inv hu.2]
      rw [← hsc u hu.1, Ψ.right_inv (by
        rw [hΨ.target_eq, mem_ball_zero_iff, Complex.norm_real]; exact hu.1)]
    rw [(h3.congr_of_eventuallyEq h5.symm).unique
      (show HasDerivAt (fun u : ℝ => (u : ℂ)) (Complex.ofRealCLM 1) 0 from
        Complex.ofRealCLM.hasDerivAt)]
    simp
  have hslope : ∀ W : S → ℂ, fieldSlope (fun y => (Ψ y).im) W p = (M (W p)).im := fun W => by
    rw [fieldSlope, ← hφ, show (fun y => (Ψ y).im) ∘ φ.symm =
      Complex.imCLM ∘ (Ψ ∘ φ.symm) from rfl,
      (Complex.imCLM.hasFDerivAt.comp (φ p) hdiff.hasFDerivAt).fderiv]
    rfl
  refine ⟨Ψ, hΨa, hΨ.mem_source, fun y hy => ⟨fun hm => ?_, fun h0 => ?_⟩, ?_, fun hcross => ?_⟩
  · obtain ⟨θ, hθ, he⟩ := hsrc hy hm
    exact (haxis y hy θ hθ).1 he
  · rw [← Ψ.left_inv hy, show Ψ y = ((Ψ y).re : ℂ) from Complex.ext rfl (by simp [h0]),
      hsc _ ((Complex.abs_re_le_norm _).trans_lt (hball y hy))]
    exact hsub (mem_range_self _)
  · rw [hslope]
    have h := hMv
    rw [← Complex.real_smul, map_smul, Complex.smul_im, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left hr.ne'
  · intro h0
    have hMV : (M (V p)).im = 0 := by rw [← hslope]; exact h0
    -- so the field is along the curve
    have key : ∀ a b : ℂ, (M a).im = 0 → (M b).im = 0 →
        ((M a).re : ℂ) * b = ((M b).re : ℂ) * a := fun a b ha hb => by
      apply hinj
      rw [← Complex.real_smul, ← Complex.real_smul, map_smul, map_smul]
      apply Complex.ext <;> simp [ha, hb, mul_comm]
    have hline := key (V p) ((r : ℂ) * v) hMV hMv
    have hre : (M ((r : ℂ) * v)).re ≠ 0 := fun h => by
      have hz : (r : ℂ) * v = 0 :=
        hinj ((Complex.ext h hMv : M ((r : ℂ) * v) = 0).trans (map_zero M).symm)
      exact (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') hv) hz
    refine hcross ?_
    rw [show V p = (((M (V p)).re * r / (M ((r : ℂ) * v)).re : ℝ) : ℂ) * v by
      push_cast
      rw [div_mul_eq_mul_div, eq_div_iff (Complex.ofReal_ne_zero.2 hre)]
      linear_combination -hline, mul_left_comm, ← Complex.normSq_eq_conj_mul_self,
      ← Complex.ofReal_mul, Complex.ofReal_im]

/-- **The quotient by the height.**  A function that vanishes on the axis of a chart is near a
point of the axis, up to a smaller term, a number times the height, and this number is the
quotient of the slopes along any field. -/
theorem exists_tendsto_div_im {Ψ : OpenPartialHomeomorph S ℂ}
    (hΨ : Ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) {x : S} (hx : x ∈ Ψ.source)
    (hx0 : (Ψ x).im = 0) {u : S → ℝ} (hu : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 u x)
    (hzero : ∀ᶠ y in 𝓝 x, (Ψ y).im = 0 → u y = 0) :
    ∃ m : ℝ, Tendsto (fun y => u y / (Ψ y).im) (𝓝[{y | (Ψ y).im ≠ 0}] x) (𝓝 m) ∧
      ∀ W : S → ℂ, fieldSlope u W x = m * fieldSlope (fun y => (Ψ y).im) W x := by
  set φ := chartAt ℂ x with hφ
  set G : ℂ → ℝ := u ∘ Ψ.symm with hG
  set z₀ := Ψ x with hz₀
  have hz₀t := Ψ.map_source hx
  have hGc : ContDiffAt ℝ 1 G z₀ := by
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp z₀ (g := u) ?_
      ((contMDiffAt_symm_of_mem_maximalAtlas hΨ hz₀t).of_le (by simp)))
    rwa [Ψ.left_inv hx]
  set L := fderiv ℝ G z₀ with hL
  have hstrict : HasStrictFDerivAt G L z₀ := hGc.hasStrictFDerivAt one_ne_zero
  have hreal : ∀ᶠ z in 𝓝 z₀, z.im = 0 → G z = 0 := by
    have h := (Ψ.continuousAt_symm hz₀t).tendsto
    rw [Ψ.left_inv hx] at h
    filter_upwards [h.eventually hzero, Ψ.open_target.mem_nhds hz₀t] with z hz hzt
    simpa only [hG, Function.comp_apply, Ψ.right_inv hzt] using hz
  have hL1 : L 1 = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => z₀ + t) 1 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add z₀
    have h2 := hstrict.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
    refine h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    have hct : Tendsto (fun t : ℝ => z₀ + (t : ℂ)) (𝓝 0) (𝓝 z₀) :=
      (show Continuous fun t : ℝ => z₀ + (t : ℂ) by fun_prop).tendsto' _ _ (by simp)
    filter_upwards [hct.eventually hreal] with t ht
    exact ht (by rw [Complex.add_im, hx0, Complex.ofReal_im, add_zero])
  set m := L Complex.I with hm
  have hLim : L = m • Complex.imCLM := by
    ext w
    conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • Complex.I by simp [Complex.re_add_im]]
    rw [map_add, map_smul, map_smul, hL1]
    simp [hm, mul_comm]
  refine ⟨m, ?_, fun W => ?_⟩
  · -- compare each value with the one at its foot on the axis
    have hΨt : Tendsto Ψ (𝓝 x) (𝓝 z₀) := Ψ.continuousAt hx
    have hfoot : Tendsto (fun y => ((Ψ y).re : ℂ)) (𝓝 x) (𝓝 z₀) := by
      have := (Complex.continuous_ofReal.comp Complex.continuous_re).tendsto z₀ |>.comp hΨt
      simpa [Function.comp_def, show ((z₀.re : ℝ) : ℂ) = z₀ from Complex.ext rfl (by simp [hx0])]
        using this
    have ho := hstrict.isLittleO.comp_tendsto ((hΨt.prodMk_nhds hfoot).mono_left
      (nhdsWithin_le_nhds (s := {y | (Ψ y).im ≠ 0})))
    rw [← tendsto_sub_nhds_zero_iff, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Asymptotics.isLittleO_iff.1 ho) (half_pos hε), self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hfoot.eventually hreal),
      nhdsWithin_le_nhds (Ψ.open_source.mem_nhds hx)] with y hy hne h0 hys
    simp only [Function.comp_apply, h0 (Complex.ofReal_im _), sub_zero, hLim] at hy
    rw [show Ψ y - ((Ψ y).re : ℂ) = ((Ψ y).im : ℂ) * Complex.I by
      apply Complex.ext <;> simp] at hy
    simp only [Real.norm_eq_abs, smul_apply, Complex.imCLM_apply,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_one,
      mul_zero, add_zero, smul_eq_mul, norm_mul, Complex.norm_real, Complex.norm_I] at hy
    rw [show G (Ψ y) = u y by simp [hG, Ψ.left_inv hys]] at hy
    rw [Real.dist_eq, sub_zero, div_sub' hne, abs_div, div_lt_iff₀ (abs_pos.2 hne),
      mul_comm (Ψ y).im m]
    exact hy.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) (abs_pos.2 hne))
  · obtain ⟨hdiff, -⟩ := injective_fderiv_chart hΨ hx
    have hev : u ∘ φ.symm =ᶠ[𝓝 (φ x)] G ∘ (Ψ ∘ φ.symm) := by
      filter_upwards [(φ.continuousAt_symm (φ.map_source (mem_chart_source ℂ x))).preimage_mem_nhds
        (Ψ.open_source.mem_nhds (by rwa [φ.left_inv (mem_chart_source ℂ x)]))] with z hz
      simp [hG, Ψ.left_inv hz]
    have hval : (Ψ ∘ φ.symm) (φ x) = z₀ := by simp [hz₀, φ.left_inv (mem_chart_source ℂ x)]
    rw [fieldSlope, fieldSlope, ← hφ, hev.fderiv_eq,
      (hval.symm ▸ hstrict.hasFDerivAt : HasFDerivAt G L ((Ψ ∘ φ.symm) (φ x))).comp (φ x)
        hdiff.hasFDerivAt |>.fderiv,
      show (fun y => (Ψ y).im) ∘ φ.symm = Complex.imCLM ∘ (Ψ ∘ φ.symm) from rfl,
      (Complex.imCLM.hasFDerivAt.comp (φ x) hdiff.hasFDerivAt).fderiv, hLim]
    rfl

/-- A function that vanishes on the axis and is regular at a point of it has a slope along every
field along which the height has one. -/
theorem fieldSlope_ne_zero {Ψ : OpenPartialHomeomorph S ℂ}
    (hΨ : Ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) {x : S} (hx : x ∈ Ψ.source)
    (hx0 : (Ψ x).im = 0) {u : S → ℝ} (hu : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 u x)
    (hzero : ∀ᶠ y in 𝓝 x, (Ψ y).im = 0 → u y = 0) (hreg : chartGradient u x ≠ 0)
    (hD : fieldSlope (fun y => (Ψ y).im) V x ≠ 0) : fieldSlope u V x ≠ 0 := by
  obtain ⟨m, -, hW⟩ := exists_tendsto_div_im hΨ hx hx0 hu hzero
  rw [hW V]
  refine mul_ne_zero (fun h0 => hreg ?_) hD
  rw [chartGradient, dualVector_eq_zero]
  ext w
  have h := hW fun _ => w
  rw [h0, zero_mul] at h
  exact h

/-- **Mixed squares.**  Near a point of the axis of a chart let `g` be the mixture of the squares
of functions that vanish on the axis and have non-zero slopes there, by weights that add up to
one.  Then off the axis the slope of `g` does not vanish. -/
theorem eventually_fieldSlope_sum_ne_zero (hV : IsContinuousField V)
    {Ψ : OpenPartialHomeomorph S ℂ} (hΨ : Ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) {x : S}
    (hx : x ∈ Ψ.source) (hx0 : (Ψ x).im = 0) (hD : fieldSlope (fun y => (Ψ y).im) V x ≠ 0)
    {ι : Type*} {T : Finset ι} {g : S → ℝ} {ρ u : ι → S → ℝ}
    (hρ : ∀ i ∈ T, ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 (ρ i) y)
    (hρ0 : ∀ i ∈ T, 0 ≤ ρ i x) (hρ1 : ∑ i ∈ T, ρ i x = 1)
    (hu : ∀ i ∈ T, ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 (u i) y)
    (hu0 : ∀ i ∈ T, ∀ᶠ y in 𝓝 x, (Ψ y).im = 0 → u i y = 0)
    (huV : ∀ i ∈ T, fieldSlope (u i) V x ≠ 0)
    (hg : ∀ᶠ y in 𝓝 x, g y = ∑ i ∈ T, ρ i y * u i y ^ 2) :
    ∀ᶠ y in 𝓝 x, (Ψ y).im ≠ 0 → fieldSlope g V y ≠ 0 := by
  classical
  have hm : ∀ i, ∃ m : ℝ, i ∈ T →
      Tendsto (fun y => u i y / (Ψ y).im) (𝓝[{y | (Ψ y).im ≠ 0}] x) (𝓝 m) ∧
        fieldSlope (u i) V x = m * fieldSlope (fun y => (Ψ y).im) V x := fun i => by
    by_cases hi : i ∈ T
    · obtain ⟨m, h, h'⟩ := exists_tendsto_div_im hΨ hx hx0 (hu i hi).self_of_nhds (hu0 i hi)
      exact ⟨m, fun _ => ⟨h, h' V⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose m hm using hm
  set D := fieldSlope (fun y => (Ψ y).im) V x
  set l := 𝓝[{y | (Ψ y).im ≠ 0}] x
  have hl : l ≤ 𝓝 x := nhdsWithin_le_nhds
  set Q : ι → S → ℝ := fun i y => fieldSlope (ρ i) V y * u i y * (u i y / (Ψ y).im) +
    2 * ρ i y * (u i y / (Ψ y).im) * fieldSlope (u i) V y
  have hQ : ∀ i ∈ T, Tendsto (Q i) l (𝓝 (2 * D * (ρ i x * m i ^ 2))) := by
    intro i hi
    obtain ⟨h1, h2⟩ := hm i hi
    have hu00 : u i x = 0 := (hu0 i hi).self_of_nhds hx0
    have h := ((((continuousAt_fieldSlope hV (hρ i hi)).tendsto.mono_left hl).mul
      ((hu i hi).self_of_nhds.continuousAt.tendsto.mono_left hl)).mul h1).add
      ((((hρ i hi).self_of_nhds.continuousAt.tendsto.mono_left hl).const_mul 2).mul h1 |>.mul
        ((continuousAt_fieldSlope hV (hu i hi)).tendsto.mono_left hl))
    rw [hu00, h2, mul_zero, zero_mul, zero_add] at h
    rw [show 2 * D * (ρ i x * m i ^ 2) = 2 * ρ i x * m i * (m i * D) by ring]
    exact h
  have hne : ∑ i ∈ T, 2 * D * (ρ i x * m i ^ 2) ≠ 0 := by
    rw [← Finset.mul_sum]
    refine mul_ne_zero (mul_ne_zero two_ne_zero hD) (ne_of_gt (Finset.sum_pos' (fun i hi =>
      mul_nonneg (hρ0 i hi) (sq_nonneg _)) ?_))
    obtain ⟨i, hi, hpos⟩ : ∃ i ∈ T, 0 < ρ i x := by
      refine Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) ?_
      simp [hρ1]
    refine ⟨i, hi, mul_pos hpos (pow_two_pos_of_ne_zero fun h0 => huV i hi ?_)⟩
    rw [(hm i hi).2, h0, zero_mul]
  refine eventually_nhdsWithin_iff.1 ?_
  filter_upwards [(tendsto_finsetSum T hQ).eventually_ne hne, nhdsWithin_le_nhds hg.eventually_nhds,
    nhdsWithin_le_nhds (T.eventually_all.2 fun i hi => (hρ i hi).and (hu i hi)),
    self_mem_nhdsWithin] with y hy hgy hdy hs h0
  apply hy
  rw [show ∑ i ∈ T, Q i y = fieldSlope g V y / (Ψ y).im from ?_, h0, zero_div]
  rw [fieldSlope_congr V hgy]
  set φ := chartAt ℂ y with hφy
  have hys := mem_chart_source ℂ y
  have hfd : ∀ {f : S → ℝ}, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 f y →
      HasFDerivAt (f ∘ φ.symm) (fderiv ℝ (f ∘ φ.symm) (φ y)) (φ y) := fun hf =>
    (differentiableAt_comp_symm hf (chartAt_mem y) hys).hasFDerivAt
  have hsum : HasFDerivAt ((fun z => ∑ i ∈ T, ρ i z * u i z ^ 2) ∘ φ.symm)
      (∑ i ∈ T, ((ρ i ∘ φ.symm) (φ y) • ((2 * (u i ∘ φ.symm) (φ y)) •
          fderiv ℝ (u i ∘ φ.symm) (φ y)) +
        ((u i ∘ φ.symm) (φ y) ^ 2) • fderiv ℝ (ρ i ∘ φ.symm) (φ y))) (φ y) := by
    refine HasFDerivAt.fun_sum fun i hi => ?_
    have := (hfd (hdy i hi).1).mul ((hfd (hdy i hi).2).pow 2)
    simp only [Function.comp_def] at this ⊢
    refine this.congr_fderiv ?_
    simp
  rw [fieldSlope, ← hφy, hsum.fderiv, sum_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Q, fieldSlope, ← hφy, add_apply, smul_apply,
    Function.comp_apply, smul_eq_mul, φ.left_inv hys]
  ring

end BorderedFloer.Strips.Adjunction

end
