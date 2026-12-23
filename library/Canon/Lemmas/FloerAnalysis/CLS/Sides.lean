/-
The two sides of a closed curve on a surface near one of its points.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The two sides of a closed curve

Let `c` be a simple closed curve of non-vanishing continuous velocity on a surface, read as `γ` in
a chart near one of its points `γ θ`.  The map `z ↦ γ (θ + re z) + (im z) i γ' θ` straightens the
curve there.  A function that is locally constant off the curve near the point takes one value on
each of the two sides, and every path through a nearby point of the curve that crosses it from
the right to the left finds these two values.

## Main results

* `FloerAnalysis.exists_sides`: the values on the two sides.
* `FloerAnalysis.exists_eventually_hasJump`: the jump across the curve is locally constant along
  it, and is that of every crossing path.
* `FloerAnalysis.tendsto_sidePoint`: the side points tend to the point of the curve.
-/

open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold Topology ComplexConjugate

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The velocity read in a chart vanishes only with the velocity. -/
theorem coordVelocity_ne_zero {c : Circle → S} {x : S} {s : Circle} (hv : velocity c s ≠ 0)
    (hx : c s ∈ (chartAt ℂ x).source) : coordVelocity c x s ≠ 0 := by
  intro h
  refine hv ?_
  have h1 := tangentCoordChange_comp (I := 𝓘(ℂ)) (w := c s) (x := x) (y := c s) (z := c s)
    (v := velocity c s) (by
      simp only [extChartAt_source]
      exact ⟨⟨mem_chart_source ℂ _, hx⟩, mem_chart_source ℂ _⟩)
  rw [tangentCoordChange_self (mem_extChartAt_source (c s))] at h1
  rw [← h1]
  change tangentCoordChange 𝓘(ℂ) x (c s) (c s) (coordVelocity c x s) = 0
  rw [h, map_zero]

omit [RiemannSurface S] in
/-- The side points tend to the point of the curve. -/
theorem tendsto_sidePoint (c : Circle → S) (θ : ℝ) :
    Tendsto (sidePoint c θ) (𝓝 0) (𝓝 (c (Circle.exp θ))) := by
  set x := c (Circle.exp θ)
  have h0 : sidePoint c θ 0 = x := by
    simp only [sidePoint, Complex.ofReal_zero, zero_mul, add_zero]
    exact (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  have h : ContinuousAt (sidePoint c θ) 0 := by
    refine ContinuousAt.comp (g := (chartAt ℂ x).symm) (f := fun ε : ℝ =>
      chartAt ℂ x x + (ε : ℂ) * (Complex.I * velocity c (Circle.exp θ))) ?_ (by fun_prop)
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    exact (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
  simpa only [ContinuousAt, h0] using h

/-- The side points cross the curve from the right to the left, in every chart. -/
theorem hasDerivAt_chartAt_sidePoint {c : Circle → S} {x : S} {θ : ℝ}
    (hx : c (Circle.exp θ) ∈ (chartAt ℂ x).source) :
    HasDerivAt (fun ε => chartAt ℂ x (sidePoint c θ ε))
      (Complex.I * coordVelocity c x (Circle.exp θ)) 0 := by
  set p := c (Circle.exp θ) with hp
  have hT := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ)) (x := p) (y := x) (z := p)
    ⟨mem_extChartAt_source p, by rw [extChartAt_source]; exact hx⟩
  simp only [mfld_simps, hasFDerivWithinAt_univ] at hT
  have hl : HasDerivAt (fun ε : ℝ => chartAt ℂ p p +
      (ε : ℂ) * (Complex.I * velocity c (Circle.exp θ)))
      (Complex.I * velocity c (Circle.exp θ)) 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
      (Complex.I * velocity c (Circle.exp θ))).const_add (chartAt ℂ p p)
  have h := (hT.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  simp only [ContinuousLinearMap.coe_restrictScalars'] at h
  rw [show Complex.I * velocity c (Circle.exp θ) = Complex.I • velocity c (Circle.exp θ) from rfl,
    map_smul] at h
  exact h

/-- Near a point of a simple regular closed curve a function that is locally constant off the
curve has one value on each side: every path through a nearby point of the curve that crosses it
from the right to the left finds the first value just after and the second just before. -/
theorem exists_sides {c : Circle → S} (hinj : Injective c)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hv : ∀ s, velocity c s ≠ 0) {x₀ : S} {θ : ℝ}
    (hθ : c (Circle.exp θ) ∈ (chartAt ℂ x₀).source) {f : S → ℤ}
    (hf : ∀ᶠ y in 𝓝 (c (Circle.exp θ)), y ∉ range c → ∀ᶠ z in 𝓝 y, f z = f y) :
    ∃ L R : ℤ, ∀ᶠ a in 𝓝 θ, c (Circle.exp a) ∈ (chartAt ℂ x₀).source ∧
      ∀ σ : ℝ → S, σ 0 = c (Circle.exp a) → ContinuousAt σ 0 → ∀ w : ℂ,
        HasDerivAt (fun ε => chartAt ℂ x₀ (σ ε)) w 0 →
        0 < (conj (coordVelocity c x₀ (Circle.exp a)) * w).im →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), σ ε ∉ range c ∧ σ (-ε) ∉ range c ∧
          f (σ ε) = L ∧ f (σ (-ε)) = R := by
  classical
  set φ := chartAt ℂ x₀ with hφ
  set γ : ℝ → ℂ := fun a => φ (c (Circle.exp a)) with hγ
  set v₀ := coordVelocity c x₀ (Circle.exp θ) with hv₀
  have hv₀0 : v₀ ≠ 0 := coordVelocity_ne_zero (hv _) hθ
  have hcc : Continuous c := isQuotientMap_exp.continuous_iff.2 hc.continuous
  have hce : Continuous fun a : ℝ => c (Circle.exp a) := hc.continuous
  -- the straightening
  set F : ℂ → ℂ := fun z => γ (θ + z.re) + z.im • (Complex.I * v₀) with hF
  have hγd : ∀ a, c (Circle.exp a) ∈ φ.source →
      HasDerivAt γ (coordVelocity c x₀ (Circle.exp a)) a := fun a ha =>
    hasDerivAt_coordVelocity hc ha
  have hFd : ∀ a : ℝ, c (Circle.exp (θ + a)) ∈ φ.source → HasFDerivAt F
      (Complex.reCLM.smulRight (coordVelocity c x₀ (Circle.exp (θ + a))) +
        Complex.imCLM.smulRight (Complex.I * v₀)) (a : ℂ) := fun a ha => by
    have h1 : HasFDerivAt (fun z : ℂ => θ + z.re) Complex.reCLM (a : ℂ) :=
      Complex.reCLM.hasFDerivAt.const_add θ
    have h2 := HasFDerivAt.comp (g := γ) (a : ℂ) (hγd (θ + a) ha).hasFDerivAt h1
    refine (h2.add (Complex.imCLM.hasFDerivAt.smul_const (Complex.I * v₀))).congr_fderiv ?_
    ext z
    simp
  have hFc : ContDiffAt ℝ 1 F 0 := by
    refine ContDiffAt.add ?_ (Complex.imCLM.contDiff.contDiffAt.smul contDiffAt_const)
    exact ContDiffAt.comp (g := γ) (f := fun z : ℂ => θ + z.re) 0
      (by simpa using contDiffAt_chart hc hθ)
      (contDiffAt_const.add Complex.reCLM.contDiff.contDiffAt)
  set e : ℂ ≃L[ℝ] ℂ :=
    ((LinearEquiv.smulOfNeZero ℂ ℂ v₀ hv₀0).restrictScalars ℝ).toContinuousLinearEquiv with he
  have hF0 : HasFDerivAt F (e : ℂ →L[ℝ] ℂ) 0 := by
    have h := hFd 0 (by simpa using hθ)
    rw [Complex.ofReal_zero, add_zero, ← hv₀] at h
    refine h.congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
    have hz : (e : ℂ →L[ℝ] ℂ) z = v₀ * z := rfl
    rw [hz]
    simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im z]
    ring
  set H := hFc.toOpenPartialHomeomorph F hF0 one_ne_zero with hH
  have hHF : ∀ z, H z = F z := fun z => rfl
  have h0H : (0 : ℂ) ∈ H.source := hFc.mem_toOpenPartialHomeomorph_source hF0 one_ne_zero
  have hF00 : F 0 = φ (c (Circle.exp θ)) := by simp [hF, hγ]
  -- good squares
  set x := c (Circle.exp θ) with hx
  obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.1 hf
  set Q : ℝ → Set ℂ := fun η => Ioo (-η) η ×ℂ Ioo (-η) η with hQ
  set V : Set ℂ := {z | z ∈ H.source ∧ c (Circle.exp (θ + z.re)) ∈ φ.source ∧
    F z ∈ φ.target} with hV
  have hVn : V ∈ 𝓝 (0 : ℂ) := by
    refine inter_mem (H.open_source.mem_nhds h0H) (inter_mem ?_ ?_)
    · exact (hce.comp
        (by fun_prop : Continuous fun z : ℂ => θ + z.re)).continuousAt.preimage_mem_nhds
        (φ.open_source.mem_nhds (by simpa using hθ))
    · exact hFc.continuousAt.preimage_mem_nhds
        (φ.open_target.mem_nhds (hF00 ▸ φ.map_source hθ))
  have hQmem : ∀ {U : Set ℂ}, U ∈ 𝓝 (0 : ℂ) → ∃ η > 0, Q η ⊆ U := fun {U} hU => by
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨r / 2, half_pos hr, fun z hz => hrU ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    obtain ⟨h1, h2⟩ := hz
    have a1 : |z.re| < r / 2 := abs_lt.2 ⟨h1.1, h1.2⟩
    have a2 : |z.im| < r / 2 := abs_lt.2 ⟨h2.1, h2.2⟩
    linarith [Complex.norm_le_abs_re_add_abs_im z]
  obtain ⟨η₁, hη₁, hQ₁⟩ := hQmem hVn
  set G : ℂ → S := fun z => φ.symm (F z) with hG
  have hGc : ContinuousAt G 0 :=
    ContinuousAt.comp (g := φ.symm) (φ.continuousAt_symm (hF00 ▸ φ.map_source hθ)) hFc.continuousAt
  have hG0 : G 0 = x := by simp only [hG, hF00]; exact φ.left_inv hθ
  -- the rest of the curve stays away
  set K := c '' (Circle.exp '' Ioo (θ - η₁) (θ + η₁))ᶜ with hK
  have hKc : IsClosed K :=
    ((Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _ isOpen_Ioo).isClosed_compl.isCompact
      |>.image hcc).isClosed
  have hxK : x ∉ K := by
    rintro ⟨s, hs, hse⟩
    exact hs ⟨θ, ⟨by linarith, by linarith⟩, (hinj hse).symm⟩
  obtain ⟨η, hη, hQη⟩ := hQmem (inter_mem hVn (inter_mem
    (hGc.preimage_mem_nhds ((hNo.inter hKc.isOpen_compl).mem_nhds (hG0 ▸ ⟨hxN, hxK⟩)))
    (mem_of_superset (Metric.ball_mem_nhds 0 (show (0 : ℝ) < η₁ from hη₁))
      (fun z hz => by
        rw [Metric.mem_ball, dist_zero_right] at hz
        exact (⟨abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz),
          abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt hz)⟩ : z ∈ Q η₁)))))
  -- off the axis the square misses the curve
  have haxis : ∀ z ∈ Q η, G z ∈ range c → z.im = 0 := fun z hz hr => by
    obtain ⟨⟨hzH, -, hzt⟩, ⟨-, hzK⟩, hz1⟩ := hQη hz
    obtain ⟨s, hs⟩ := hr
    have hs' : s ∈ Circle.exp '' Ioo (θ - η₁) (θ + η₁) := by
      by_contra h
      exact hzK ⟨s, h, hs⟩
    obtain ⟨a, ha, rfl⟩ := hs'
    have hA : ((a - θ : ℝ) : ℂ) ∈ Q η₁ :=
      ⟨⟨by simp; linarith [ha.1], by simp; linarith [ha.2]⟩, by simp [hη₁]⟩
    obtain ⟨hAH, hAs, -⟩ := hQ₁ hA
    have he : F ((a - θ : ℝ) : ℂ) = F z := by
      have h1 : F ((a - θ : ℝ) : ℂ) = φ (c (Circle.exp a)) := by simp [hF, hγ]
      rw [h1, hs, φ.right_inv hzt]
    have := H.injOn hAH hzH he
    rw [← this, Complex.ofReal_im]
  have hconst : ∀ {W : Set ℂ}, W ⊆ Q η → (∀ z ∈ W, z.im ≠ 0) → IsPreconnected W →
      ∀ z ∈ W, ∀ z' ∈ W, f (G z) = f (G z') := fun {W} hW hW0 hWc z hz z' hz' => by
    refine hWc.constant (f := fun z => f (G z)) (fun y hy => ?_) hz hz'
    obtain ⟨⟨-, -, hyt⟩, ⟨hyN, -⟩, -⟩ := hQη (hW hy)
    have hloc := hN _ hyN fun h => hW0 y hy (haxis y (hW hy) h)
    have hc1 : ContinuousWithinAt G W y := by
      refine ContinuousAt.continuousWithinAt (ContinuousAt.comp (g := φ.symm)
        (φ.continuousAt_symm hyt) ?_)
      obtain ⟨-, hys, -⟩ := (hQη (hW hy)).1
      refine ContinuousAt.add ?_ (by fun_prop)
      exact ContinuousAt.comp (g := γ)
        ((φ.continuousAt hys).comp (f := fun a => c (Circle.exp a)) hce.continuousAt) (by fun_prop)
    exact tendsto_nhds_of_eventually_eq (hc1.eventually hloc)
  set Up : Set ℂ := Ioo (-η) η ×ℂ Ioo 0 η
  set Um : Set ℂ := Ioo (-η) η ×ℂ Ioo (-η) 0
  have hpp : IsPreconnected Up := (((convex_Ioo _ _).linear_preimage Complex.reLm).inter
    ((convex_Ioo _ _).linear_preimage Complex.imLm)).isPreconnected
  have hpm : IsPreconnected Um := (((convex_Ioo _ _).linear_preimage Complex.reLm).inter
    ((convex_Ioo _ _).linear_preimage Complex.imLm)).isPreconnected
  have hsp : Up ⊆ Q η := fun z hz => ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩
  have hsm : Um ⊆ Q η := fun z hz => ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩
  have hmp : (⟨0, η / 2⟩ : ℂ) ∈ Up :=
    ⟨⟨by linarith, hη⟩, half_pos hη, half_lt_self hη⟩
  have hmm : (⟨0, -(η / 2)⟩ : ℂ) ∈ Um :=
    ⟨⟨by linarith, hη⟩, by change -η < -(η / 2); linarith, by change -(η / 2) < 0; linarith⟩
  refine ⟨f (G ⟨0, η / 2⟩), f (G ⟨0, -(η / 2)⟩), ?_⟩
  -- nearby parameters
  have hpos : ∀ᶠ a in 𝓝 θ, 0 < (conj (coordVelocity c x₀ (Circle.exp a)) * v₀).re := by
    have hcont : ContinuousAt
        (fun a : ℝ => (conj (coordVelocity c x₀ (Circle.exp a)) * v₀).re) θ :=
      Complex.continuous_re.continuousAt.comp ((Complex.continuous_conj.continuousAt.comp
        ((continuousAt_coordVelocity hc hθ).comp
          Circle.exp.continuous.continuousAt)).mul continuousAt_const)
    refine hcont.eventually (eventually_gt_nhds ?_)
    show 0 < (conj v₀ * v₀).re
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    exact Complex.normSq_pos.2 hv₀0
  filter_upwards [hpos, Ioo_mem_nhds (show θ - η < θ by linarith) (show θ < θ + η by linarith)]
    with a ha ha'
  set a' : ℂ := ((a - θ : ℝ) : ℂ) with ha'd
  have haQ : a' ∈ Q η :=
    ⟨⟨by simp [a']; linarith [ha'.1], by simp [a']; linarith [ha'.2]⟩, by simp [a', hη]⟩
  obtain ⟨⟨haH, has, hat⟩, -, -⟩ := hQη haQ
  have has' : c (Circle.exp a) ∈ φ.source := by simpa [a'] using has
  have hFa : F a' = φ (c (Circle.exp a)) := by simp [hF, hγ, a']
  refine ⟨has', fun σ hσ0 hσc w hw hsgn => ?_⟩
  set v := coordVelocity c x₀ (Circle.exp a) with hvd
  have hd := hFd (a - θ) (by simpa using has')
  rw [add_sub_cancel] at hd
  set D : ℂ →L[ℝ] ℂ :=
    Complex.reCLM.smulRight v + Complex.imCLM.smulRight (Complex.I * v₀) with hD
  have him : ∀ z, (conj v * D z).im = z.im * (conj v * v₀).re := fun z => by
    simp only [hD, _root_.add_apply, ContinuousLinearMap.smulRight_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, Complex.real_smul]
    simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re, Complex.conj_re,
      Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hDinj : Injective D.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hz0 : D z = 0 := hz
    have h2 : z.im = 0 := by
      have := him z
      rw [hz0, mul_zero, Complex.zero_im] at this
      exact (mul_eq_zero.1 this.symm).resolve_right ha.ne'
    have h1 : (z.re : ℂ) * v = 0 := by
      simpa [hD, h2, Complex.real_smul] using hz0
    refine Complex.ext ?_ h2
    rcases mul_eq_zero.1 h1 with h | h
    · exact_mod_cast h
    · exact absurd h (coordVelocity_ne_zero (hv _) has')
  set E : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofInjectiveEndo D.toLinearMap hDinj).toContinuousLinearEquiv
  have hED : (E : ℂ →L[ℝ] ℂ) = D := ContinuousLinearMap.ext fun _ => rfl
  have hHs : HasFDerivAt H.symm (E.symm : ℂ →L[ℝ] ℂ) (F a') := by
    refine H.hasFDerivAt_symm (hHF a' ▸ H.map_source haH) ?_
    rw [← hHF a', H.left_inv haH, hED]
    exact hd
  set ζ : ℝ → ℂ := fun ε => H.symm (φ (σ ε)) with hζ
  have hσφ : φ (σ 0) = F a' := by rw [hσ0, hFa]
  have hζd : HasDerivAt ζ (E.symm w) 0 := hHs.comp_hasDerivAt_of_eq (0 : ℝ) hw hσφ.symm
  have hζ0 : ζ 0 = a' := by
    simp only [hζ, hσφ, ← hHF a', H.left_inv haH]
  have hζi : HasDerivAt (fun ε => (ζ ε).im) (E.symm w).im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hζd
  have hβ : 0 < (E.symm w).im := by
    have h := him (E.symm w)
    rw [show D (E.symm w) = w by rw [← hED]; exact E.apply_symm_apply w] at h
    rw [h] at hsgn
    exact pos_of_mul_pos_left hsgn ha.le
  have hφσ : ContinuousAt (fun ε => φ (σ ε)) 0 := hw.continuousAt
  have hgood : ∀ᶠ ε in 𝓝 (0 : ℝ), σ ε ∈ φ.source ∧ φ (σ ε) ∈ H.target ∧ ζ ε ∈ Q η := by
    refine (hσc.eventually_mem (φ.open_source.mem_nhds (hσ0 ▸ has'))).and
      ((hφσ.eventually_mem (H.open_target.mem_nhds ?_)).and
        (hζd.continuousAt.eventually_mem ?_))
    · rw [hσφ, ← hHF a']
      exact H.map_source haH
    · rw [hζ0]
      exact (isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds haQ
  have hsign : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), 0 < (ζ ε).im * ε := by
    filter_upwards [(hasDerivAt_iff_tendsto_slope.1 hζi).eventually (eventually_gt_nhds hβ),
      self_mem_nhdsWithin] with ε hε hne
    have hne' : ε ≠ 0 := hne
    rw [slope_def_field, hζ0, sub_zero, show a'.im = 0 from Complex.ofReal_im _, sub_zero] at hε
    have h2 : (ζ ε).im * ε = (ζ ε).im / ε * (ε * ε) := by field_simp
    rw [h2]
    exact mul_pos hε (mul_self_pos.2 hne')
  have hval : ∀ ε, σ ε ∈ φ.source ∧ φ (σ ε) ∈ H.target ∧ ζ ε ∈ Q η → (ζ ε).im ≠ 0 →
      σ ε ∉ range c ∧ G (ζ ε) = σ ε := fun ε h hne => by
    have hGζ : G (ζ ε) = σ ε := by
      simp only [hG, hζ, ← hHF, H.right_inv h.2.1, φ.left_inv h.1]
    exact ⟨fun hr => hne (haxis _ h.2.2 (hGζ.symm ▸ hr)), hGζ⟩
  have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
      exact neg_ne_zero.2 hε.ne'
  filter_upwards [hgood.filter_mono nhdsWithin_le_nhds,
    hneg.eventually (hgood.filter_mono nhdsWithin_le_nhds),
    hsign.filter_mono (nhdsWithin_mono _ fun ε hε => hε.ne'), hneg.eventually hsign,
    self_mem_nhdsWithin] with ε h1 h2 h3 h4 (hε : (0 : ℝ) < ε)
  have hi : 0 < (ζ ε).im := pos_of_mul_pos_left h3 hε.le
  have hi' : (ζ (-ε)).im < 0 := by nlinarith
  obtain ⟨hr, he⟩ := hval ε h1 hi.ne'
  obtain ⟨hr', he'⟩ := hval (-ε) h2 hi'.ne
  refine ⟨hr, hr', ?_, ?_⟩
  · rw [← he]
    exact hconst hsp (fun z hz => hz.2.1.ne') hpp _ ⟨h1.2.2.1, hi, h1.2.2.2.2⟩ _ hmp
  · rw [← he']
    exact hconst hsm (fun z hz => hz.2.2.ne) hpm _ ⟨h2.2.2.1, h2.2.2.2.1, hi'⟩ _ hmm

/-- Across a simple regular closed curve near one of its points the jump of a function that is
locally constant off the curve is constant along it and is that of every crossing path, with
the opposite sign for a crossing from the left to the right; it is zero where the function
vanishes. -/
theorem exists_eventually_hasJump {c : Circle → S} (hinj : Injective c)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hv : ∀ s, velocity c s ≠ 0) {x₀ : S} {θ : ℝ}
    (hθ : c (Circle.exp θ) ∈ (chartAt ℂ x₀).source) {f : S → ℤ}
    (hf : ∀ᶠ y in 𝓝 (c (Circle.exp θ)), y ∉ range c → ∀ᶠ z in 𝓝 y, f z = f y) :
    ∃ n : ℤ, ((∀ᶠ y in 𝓝 (c (Circle.exp θ)), y ∉ range c → f y = 0) → n = 0) ∧
      ∀ᶠ a in 𝓝 θ, HasJump f c a n ∧
      ∀ σ : ℝ → S, σ 0 = c (Circle.exp a) → ContinuousAt σ 0 → ∀ w : ℂ,
        HasDerivAt (fun ε => chartAt ℂ x₀ (σ ε)) w 0 →
        (0 < (conj (coordVelocity c x₀ (Circle.exp a)) * w).im →
          ∀ᶠ ε in 𝓝[>] (0 : ℝ), f (σ ε) - f (σ (-ε)) = n) ∧
        ((conj (coordVelocity c x₀ (Circle.exp a)) * w).im < 0 →
          ∀ᶠ ε in 𝓝[>] (0 : ℝ), f (σ ε) - f (σ (-ε)) = -n) := by
  obtain ⟨L, R, hLR⟩ := exists_sides hinj hc hv hθ hf
  have hside : ∀ a, c (Circle.exp a) ∈ (chartAt ℂ x₀).source →
      0 < (conj (coordVelocity c x₀ (Circle.exp a)) *
        (Complex.I * coordVelocity c x₀ (Circle.exp a))).im := fun a ha => by
    rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.I_mul_im, Complex.ofReal_re]
    exact Complex.normSq_pos.2 (coordVelocity_ne_zero (hv _) ha)
  have h0 : ∀ a, sidePoint c a 0 = c (Circle.exp a) := fun a => by
    simp only [sidePoint, Complex.ofReal_zero, zero_mul, add_zero]
    exact (chartAt ℂ _).left_inv (mem_chart_source ℂ _)
  have hcont : ∀ a, ContinuousAt (sidePoint c a) 0 := fun a => by
    rw [ContinuousAt, h0]
    exact tendsto_sidePoint c a
  have hsp := fun a (ha : c (Circle.exp a) ∈ (chartAt ℂ x₀).source) =>
    hasDerivAt_chartAt_sidePoint (c := c) ha
  refine ⟨L - R, fun h0f => ?_, ?_⟩
  · obtain ⟨hs, hθσ⟩ := hLR.self_of_nhds
    have htp : Tendsto (sidePoint c θ) (𝓝[>] 0) (𝓝 (c (Circle.exp θ))) :=
      (tendsto_sidePoint c θ).mono_left nhdsWithin_le_nhds
    have htn : Tendsto (fun ε => sidePoint c θ (-ε)) (𝓝[>] 0) (𝓝 (c (Circle.exp θ))) :=
      (tendsto_sidePoint c θ).comp (((continuous_neg.tendsto (0 : ℝ)).mono_left
        nhdsWithin_le_nhds).trans_eq (by rw [neg_zero]))
    obtain ⟨ε, ⟨h1, h2, h3, h4⟩, h5, h6⟩ :=
      ((hθσ _ (h0 θ) (hcont θ) _ (hsp θ hs) (hside θ hs)).and
        ((htp.eventually h0f).and (htn.eventually h0f))).exists
    rw [← h3, ← h4, h5 h1, h6 h2, sub_zero]
  · filter_upwards [hLR] with a ha
    obtain ⟨hs, hσ⟩ := ha
    refine ⟨?_, fun σ e1 e2 w e3 => ⟨fun h => ?_, fun h => ?_⟩⟩
    · filter_upwards [hσ _ (h0 a) (hcont a) _ (hsp a hs) (hside a hs)] with ε hε
      rw [hε.2.2.1, hε.2.2.2]
    · filter_upwards [hσ σ e1 e2 w e3 h] with ε hε
      rw [hε.2.2.1, hε.2.2.2]
    · have e3' : HasDerivAt (fun ε => chartAt ℂ x₀ (σ (-ε))) (-w) 0 := by
        simpa [Function.comp_def] using
          e3.scomp_of_eq (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) neg_zero.symm
      have e2' : ContinuousAt (fun ε => σ (-ε)) 0 :=
        ContinuousAt.comp_of_eq e2 continuous_neg.continuousAt neg_zero
      filter_upwards [hσ (fun ε => σ (-ε)) (by simpa using e1) e2' (-w) e3'
        (by rw [mul_neg, Complex.neg_im]; exact neg_pos.2 h)] with ε hε
      obtain ⟨-, -, h3, h4⟩ := hε
      rw [neg_neg] at h4
      rw [h4, h3, neg_sub]

end FloerAnalysis
