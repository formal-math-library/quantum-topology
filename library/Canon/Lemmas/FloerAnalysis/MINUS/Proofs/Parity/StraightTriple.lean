/-
Coordinates in which three circles through a point are the axes and the diagonal.
-/
import Canon.Lemmas.FloerAnalysis.HS.TranslateSigns
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.CircleStraightening
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Three circles through a point

Let three smooth circles of a surface pass through one point, the lines of the first, second and
third following one another counterclockwise.  Then an open set about the point is a positively
oriented copy of the plane in which they are the vertical axis, the horizontal axis and the
diagonal.

## Main results

* `FloerAnalysis.MinusParity.exists_straightTriple`: the coordinates.
-/

noncomputable section

open Set Filter Topology Metric Function Complex HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.MinusParity

open HS (bandArea)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The area of the images of two vectors under a linear map of the complex line. -/
theorem signedArea_clm (L : ℂ →L[ℝ] ℂ) (u v : ℂ) :
    signedArea (L u) (L v) = signedArea u v * signedArea (L 1) (L I) := by
  have h : ∀ z : ℂ, L z = z.re • L 1 + z.im • L I := fun z => by
    conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • I by simp]
    rw [map_add, map_smul, map_smul]
  rw [h u, h v]
  simp [signedArea]
  ring

/-- Read in a chart at another point the orientation of coordinates changes by a positive
factor. -/
theorem exists_bandArea_eq {G : ℝ × ℝ → S} (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 1 G) {x : S}
    {p : ℝ × ℝ} (hp : G p ∈ (chartAt ℂ x).source) :
    ∃ a : ℂ, bandArea G x p = Complex.normSq a * bandArea G (G p) p := by
  set q := G p
  set T := tangentCoordChange 𝓘(ℂ) q x q
  have hT := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ)) (x := q) (y := x) (z := q)
    ⟨mem_extChartAt_source q, by rw [extChartAt_source]; exact hp⟩
  simp only [mfld_simps, hasFDerivWithinAt_univ] at hT
  have hd : DifferentiableAt ℝ (fun r => chartAt ℂ q (G r)) p :=
    (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := 1)
      (IsManifold.chart_mem_maximalAtlas q) (mem_chart_source ℂ q)).comp p (hG p))).differentiableAt
      one_ne_zero
  have h1 := (hT.restrictScalars ℝ).comp p hd.hasFDerivAt
  have h2 := h1.congr_of_eventuallyEq (f₁ := fun r => chartAt ℂ x (G r)) (by
    filter_upwards [hG.continuous.continuousAt.preimage_mem_nhds
      ((chartAt ℂ q).open_source.mem_nhds (mem_chart_source ℂ q))] with r hr
    simp only [comp_apply, (chartAt ℂ q).left_inv hr])
  refine ⟨T 1, ?_⟩
  have hTv : ∀ v : ℂ, T v = v * T 1 := fun v => by
    conv_lhs => rw [show v = v • (1 : ℂ) by simp]
    rw [map_smul, smul_eq_mul]
  rw [bandArea, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
  show signedArea (T _) (T _) = _
  rw [hTv, hTv (fderiv ℝ _ p (0, 1)), signedArea_mul_mul]
  rfl

/-- **Three circles through a point as straight lines.** -/
theorem exists_straightTriple {a b c : Circle → S}
    (ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a (Circle.exp θ)) (hac : Continuous a)
    (hainj : Injective a)
    (hb : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b (Circle.exp θ)) (hbc' : Continuous b)
    (hbinj : Injective b)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c (Circle.exp θ)) (hcc : Continuous c)
    (hcinj : Injective c) {r s t : Circle} (hab : a r = b s) (hcb : c t = b s)
    (hturn : signedArea (velocity a r) (velocity b s) * signedArea (velocity b s) (velocity c t) *
      signedArea (velocity c t) (velocity a r) < 0) {V : Set S} (hV : IsOpen V) (hsV : b s ∈ V) :
    ∃ (G : ℝ × ℝ → S) (g : S → ℝ × ℝ), ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G ∧
      IsOpen (range G) ∧ range G ⊆ V ∧ (∀ q, g (G q) = q) ∧
      (∀ x ∈ range G, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ g x) ∧ G 0 = b s ∧
      (∀ q, 0 < bandArea G (G q) q) ∧
      ∀ q, (G q ∈ range a ↔ q.1 = 0) ∧ (G q ∈ range b ↔ q.2 = 0) ∧
        (G q ∈ range c ↔ q.1 = q.2) := by
  set φ := chartAt ℂ (b s) with hφ
  -- the three curves in the chart
  set γa : ℝ → ℂ := fun θ => φ (a (r * Circle.exp θ))
  set γb : ℝ → ℂ := fun θ => φ (b (s * Circle.exp θ))
  set γc : ℝ → ℂ := fun θ => φ (c (t * Circle.exp θ))
  obtain ⟨Wa, hWa, hWa0, hγa⟩ := TorusChart.exists_contDiffOn_chartAt_comp (s := r) ha
  obtain ⟨Wb, hWb, hWb0, hγb⟩ := TorusChart.exists_contDiffOn_chartAt_comp (s := s) hb
  obtain ⟨Wc, hWc, hWc0, hγc⟩ := TorusChart.exists_contDiffOn_chartAt_comp (s := t) hc
  rw [hab] at hγa
  rw [hcb] at hγc
  set va := velocity a r with hva'
  set vb := velocity b s with hvb'
  set vc := velocity c t with hvc'
  have hva : va = deriv γa 0 := by simp only [hva', velocity, hab]; rfl
  have hvb : vb = deriv γb 0 := rfl
  have hvc : vc = deriv γc 0 := by simp only [hvc', velocity, hcb]; rfl
  have hne : signedArea vb va ≠ 0 := fun h => by
    have h' : signedArea va vb = 0 := by rw [signedArea] at h ⊢; linarith
    rw [h', zero_mul, zero_mul] at hturn
    exact lt_irrefl _ hturn
  -- the first two as axes
  obtain ⟨H, hH0, hH00, hline, hHs, hHs'⟩ := TorusChart.exists_curvesStraightening
    (γ := γb) (δ := γa) (hWa.inter hWb) ⟨hWa0, hWb0⟩ (hγb.mono inter_subset_right)
    (hγa.mono inter_subset_left) (by simp [γa, γb, hab]) (by
      rw [← hvb, ← hva]
      rw [signedArea] at hne
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      exact fun h => hne (by linarith))
  have hcenter : H 0 = φ (b s) := by rw [hH00]; simp [γb]
  set L := fderiv ℝ H 0
  have hHd : HasFDerivAt H L 0 :=
    ((hHs.contDiffAt (H.open_source.mem_nhds hH0)).differentiableAt (by simp)).hasFDerivAt
  have hL1 : L 1 = vb := by
    have h1 : HasDerivAt (fun x : ℝ => H x) (L 1) 0 := by
      have := (show HasFDerivAt H L ((fun x : ℝ => (x : ℂ)) 0) by simpa using hHd).comp_hasDerivAt
        (0 : ℝ) (Complex.ofRealCLM.hasDerivAt (x := 0))
      simpa [comp_def] using this
    rw [hvb]
    exact (h1.congr_of_eventuallyEq (hline.mono fun x hx => hx.1.symm)).deriv.symm
  have hLI : L I = va := by
    have h1 : HasDerivAt (fun x : ℝ => H (x * I)) (L I) 0 := by
      have hm : HasDerivAt (fun x : ℝ => (x : ℂ) * I) I 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const I
      exact (show HasFDerivAt H L ((fun x : ℝ => (x : ℂ) * I) 0) by simpa using hHd).comp_hasDerivAt
        (0 : ℝ) hm
    rw [hva]
    exact (h1.congr_of_eventuallyEq (hline.mono fun x hx => hx.2.symm)).deriv.symm
  -- the third in their coordinates
  have hc0 : γc 0 = H 0 := by simp [γc, hcenter, hcb]
  set W : Set ℝ := Wc ∩ γc ⁻¹' H.target
  have hWo : IsOpen W := hγc.continuousOn.isOpen_inter_preimage hWc H.open_target
  have hW0 : (0 : ℝ) ∈ W := ⟨hWc0, by rw [mem_preimage, hc0]; exact H.map_source hH0⟩
  set k : ℝ → ℂ := fun θ => H.symm (γc θ)
  have hk : ContDiffOn ℝ ∞ k W := hHs'.comp (hγc.mono inter_subset_left) fun θ hθ => hθ.2
  have hk0 : k 0 = 0 := by simp only [k, hc0, H.left_inv hH0]
  set u := (deriv k 0).re
  set v := (deriv k 0).im
  have hkd : HasDerivAt k (deriv k 0) 0 :=
    ((hk.contDiffAt (hWo.mem_nhds hW0)).differentiableAt (by simp)).hasDerivAt
  have hvcL : vc = u • vb + v • va := by
    have h1 := (show HasFDerivAt H L (k 0) by rw [hk0]; exact hHd).comp_hasDerivAt (0 : ℝ) hkd
    have h2 : (⇑H ∘ k) =ᶠ[𝓝 0] γc := eventually_of_mem (hWo.mem_nhds hW0) fun θ hθ =>
      H.right_inv hθ.2
    rw [hvc, ← h2.deriv_eq, h1.deriv, ← hL1, ← hLI, ← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp [u, v]
  have huv : 0 < u * v * signedArea vb va := by
    have e : signedArea va vb * signedArea vb vc * signedArea vc va =
        -(u * v * signedArea vb va) * signedArea vb va ^ 2 := by
      rw [hvcL]
      simp [signedArea]
      ring
    rw [e] at hturn
    nlinarith [sq_nonneg (signedArea vb va)]
  -- the coordinates
  set p : ℂ → ℂ := fun z => ⟨(k z.re).re, (k z.im).im⟩
  set U : Set ℂ := re ⁻¹' W ∩ im ⁻¹' W
  have hUo : IsOpen U := (hWo.preimage continuous_re).inter (hWo.preimage continuous_im)
  have hU0 : (0 : ℂ) ∈ U := ⟨by simpa using hW0, by simpa using hW0⟩
  have hpe : p = fun z => ((k z.re).re : ℂ) + ((k z.im).im : ℂ) * I := by
    funext z
    apply Complex.ext <;> simp [p]
  have hp : ContDiffOn ℝ ∞ p U := by
    rw [hpe]
    refine ContDiffOn.add ?_ (ContDiffOn.mul ?_ contDiffOn_const)
    · exact Complex.ofRealCLM.contDiff.comp_contDiffOn (Complex.reCLM.contDiff.comp_contDiffOn
        (hk.comp Complex.reCLM.contDiff.contDiffOn fun z hz => hz.1))
    · exact Complex.ofRealCLM.contDiff.comp_contDiffOn (Complex.imCLM.contDiff.comp_contDiffOn
        (hk.comp Complex.imCLM.contDiff.contDiffOn fun z hz => hz.2))
  have hp0 : p 0 = 0 := by apply Complex.ext <;> simp [p, hk0]
  set O : Set ℂ := U ∩ p ⁻¹' H.source
  have hOo : IsOpen O := hp.continuousOn.isOpen_inter_preimage hUo H.open_source
  have hO0 : (0 : ℂ) ∈ O := ⟨hU0, by rw [mem_preimage, hp0]; exact hH0⟩
  set D : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp (u • Complex.reCLM) +
    I • Complex.ofRealCLM.comp (v • Complex.imCLM)
  have hpd : HasFDerivAt p D 0 := by
    rw [hpe]
    have hre : HasFDerivAt (fun z : ℂ => (k z.re).re) (u • Complex.reCLM) 0 :=
      (show HasDerivAt (fun θ : ℝ => (k θ).re) u (Complex.reCLM (0 : ℂ)) by
        simpa [comp_def, u] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hkd
        ).comp_hasFDerivAt (0 : ℂ) Complex.reCLM.hasFDerivAt
    have him : HasFDerivAt (fun z : ℂ => (k z.im).im) (v • Complex.imCLM) 0 :=
      (show HasDerivAt (fun θ : ℝ => (k θ).im) v (Complex.imCLM (0 : ℂ)) by
        simpa [comp_def, v] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hkd
        ).comp_hasFDerivAt (0 : ℂ) Complex.imCLM.hasFDerivAt
    exact (Complex.ofRealCLM.hasFDerivAt.comp (0 : ℂ) hre).add
      ((Complex.ofRealCLM.hasFDerivAt.comp (0 : ℂ) him).mul_const I)
  have hTd : HasFDerivAt (H ∘ p) (L.comp D) 0 :=
    (show HasFDerivAt H L (p 0) by rw [hp0]; exact hHd).comp 0 hpd
  have hTdet : 0 < signedArea (L.comp D 1) (L.comp D I) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, signedArea_clm,
      hL1, hLI]
    simpa [D, signedArea] using huv
  have hinjD : Injective (fderiv ℝ (H ∘ p) 0) := by
    rw [hTd.fderiv]
    refine (injective_iff_map_eq_zero (L.comp D)).2 fun z hz => ?_
    have h1 := signedArea_clm (L.comp D) z I
    have h2 := signedArea_clm (L.comp D) 1 z
    rw [hz] at h1 h2
    simp [signedArea] at h1 h2
    rw [signedArea] at hTdet
    apply Complex.ext
    · exact (h1.resolve_right hTdet.ne')
    · exact (h2.resolve_right hTdet.ne')
  obtain ⟨H', hH'0, hH'O, hH'e, hH's, hH's'⟩ :=
    TorusChart.exists_localDiffeo hOo hO0 (hHs.comp (hp.mono inter_subset_left) fun z hz => hz.2)
      hinjD
  have hH'00 : H' 0 = φ (b s) := by rw [hH'e, comp_apply, hp0, hcenter]
  -- the three traces near the origin
  have hrb := TorusChart.eventually_mem_range_iff hbc' hbinj s hH0 hcenter (u := 1) (by simp)
    (hline.mono fun x hx => by simpa using hx.1)
  have hra := TorusChart.eventually_mem_range_iff hac hainj r hH0 (by rw [hab]; exact hcenter)
    (u := I) (by simp) (hline.mono fun x hx => by rw [hab]; exact hx.2)
  rw [hab] at hra
  set m : ℂ := 1 + I
  have hm : ‖m‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    exact fun h => by simpa [m] using congrArg Complex.re h
  let sc : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 ‖m‖ hm)
  have hsc : ∀ z, sc z = ‖m‖ • z := fun z => rfl
  set H'' := sc.toHomeomorph.toOpenPartialHomeomorph.trans H'
  have hmI : ∀ x : ℝ, (x : ℂ) * m = x + x * I := fun x => by simp [m, mul_add]
  have hscu : ∀ x : ℝ, sc ((x : ℂ) * (m / ‖m‖)) = (x : ℂ) * m := fun x => by
    rw [hsc, Complex.real_smul]
    field_simp [Complex.ofReal_ne_zero.2 hm]
  have hrc := TorusChart.eventually_mem_range_iff hcc hcinj t (H := H'')
    (show (0 : ℂ) ∈ H''.source by simpa [H''] using hH'0)
    (show H'' 0 = _ by rw [hcb]; simpa [H''] using hH'00) (u := m / ‖m‖)
    (by rw [norm_div, Complex.norm_real, norm_norm, div_self hm]) ?_
  swap
  · rw [hcb]
    filter_upwards [hWo.mem_nhds hW0] with x hx
    show H' (sc _) = γc x
    rw [hscu, hH'e, comp_apply, ← H.right_inv hx.2]
    congr 1
    apply Complex.ext <;> simp [p, hmI, k]
  rw [hcb] at hrc
  have hp_tend : Tendsto p (𝓝 0) (𝓝 0) := by
    have := (hp.continuousOn.continuousAt (hUo.mem_nhds hU0)).tendsto
    rwa [hp0] at this
  have hscs : Tendsto (fun z => sc.symm z) (𝓝 0) (𝓝 0) := by
    simpa using sc.symm.continuous.tendsto 0
  have hmid : ∀ᶠ z : ℂ in 𝓝 0, (z.im : ℂ) * I ∈ H'.source ∧ (z.re : ℂ) ∈ H'.source := by
    have h1 : Continuous fun z : ℂ => (z.im : ℂ) * I := by fun_prop
    have h2 : Continuous fun z : ℂ => (z.re : ℂ) := by fun_prop
    exact (h1.continuousAt.eventually_mem (H'.open_source.mem_nhds (by simpa using hH'0))).and
      (h2.continuousAt.eventually_mem (H'.open_source.mem_nhds (by simpa using hH'0)))
  have hgood : ∀ᶠ z : ℂ in 𝓝 0, z ∈ H'.source ∧ H' z ∈ φ.target ∧ φ.symm (H' z) ∈ V ∧
      (φ.symm (H' z) ∈ range a ↔ z.re = 0) ∧ (φ.symm (H' z) ∈ range b ↔ z.im = 0) ∧
      (φ.symm (H' z) ∈ range c ↔ z.re = z.im) := by
    have htgt : φ.target ∈ 𝓝 (H' 0) :=
      φ.open_target.mem_nhds (hH'00 ▸ φ.map_source (mem_chart_source ℂ (b s)))
    have hVn : φ.symm ⁻¹' V ∈ 𝓝 (H' 0) := (φ.symm.continuousAt
      (hH'00 ▸ φ.map_source (mem_chart_source ℂ (b s)))).preimage_mem_nhds (hV.mem_nhds (by
        rw [hH'00, φ.left_inv (mem_chart_source ℂ (b s))]; exact hsV))
    filter_upwards [H'.open_source.mem_nhds hH'0, hmid, hp_tend.eventually (hra.and hrb),
      hscs.eventually hrc, (H'.continuousAt hH'0).preimage_mem_nhds htgt,
      (H'.continuousAt hH'0).preimage_mem_nhds hVn] with z hz hz' hzab hzc h1 h2
    have hzero : ∀ y ∈ H'.source, p y = p z → y = z := fun y hy e =>
      H'.injOn hy hz (by rw [hH'e, comp_apply, comp_apply, e])
    refine ⟨hz, h1, h2, ?_, ?_, ?_⟩
    · rw [hH'e, comp_apply, hzab.1]
      refine ⟨fun ⟨x, hx⟩ => ?_, fun h => ⟨(p z).im, Complex.ext (by simp [p, h, hk0]) (by simp)⟩⟩
      have h0 : (k z.re).re = 0 := by simpa [p] using congrArg Complex.re hx
      have e := hzero _ hz'.1 (Complex.ext (by simp [p, hk0, h0]) (by simp [p]))
      simpa using (congrArg Complex.re e).symm
    · rw [hH'e, comp_apply, hzab.2]
      refine ⟨fun ⟨x, hx⟩ => ?_, fun h => ⟨(p z).re, Complex.ext (by simp) (by simp [p, h, hk0])⟩⟩
      have h0 : (k z.im).im = 0 := by simpa [p] using congrArg Complex.im hx
      have e := hzero _ hz'.2 (Complex.ext (by simp [p]) (by simp [p, hk0, h0]))
      simpa using (congrArg Complex.im e).symm
    · rw [show H' z = H'' (sc.symm z) by simp [H''], hzc]
      constructor
      · rintro ⟨x, hx⟩
        have e : z = (x : ℂ) * m := by rw [← hscu x, ← hx, sc.apply_symm_apply]
        rw [e, hmI]
        simp
      · intro h
        refine ⟨z.re, sc.injective ?_⟩
        rw [sc.apply_symm_apply, hscu, hmI]
        apply Complex.ext <;> simp [h]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hgood
  replace hball : ∀ z ∈ ball (0 : ℂ) δ, _ := fun z hz => hball hz
  -- the plane as the small disc
  set B := OpenPartialHomeomorph.univBall (0 : ℂ) δ
  have hBsrc : B.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hBtgt : B.target = ball 0 δ := OpenPartialHomeomorph.univBall_target _ hδ
  have hBmem : ∀ z, B z ∈ ball (0 : ℂ) δ := fun z =>
    hBtgt ▸ B.map_source (hBsrc ▸ mem_univ z)
  have hBz : ∀ z, B z = (δ * (√(1 + ‖z‖ ^ 2))⁻¹) • z := fun z => by
    simp only [B, OpenPartialHomeomorph.univBall, dif_pos hδ]
    show δ • OpenPartialHomeomorph.univUnitBall z +ᵥ (0 : ℂ) = _
    simp [OpenPartialHomeomorph.univUnitBall_apply, mul_smul]
  set E := Complex.equivRealProdCLM
  set f : ℝ × ℝ → ℂ := fun q => H' (B (E.symm q))
  have hf : ContDiff ℝ ∞ f :=
    hH's.comp_contDiff (OpenPartialHomeomorph.contDiff_univBall.comp E.symm.contDiff)
      fun q => (hball _ (hBmem _)).1
  set G : ℝ × ℝ → S := fun q => φ.symm (f q)
  have hft : ∀ q, f q ∈ φ.target := fun q => (hball _ (hBmem _)).2.1
  have := SmoothEmbedding.isManifold_real S
  have hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := b s)).comp_contMDiff hf.contMDiff hft
  set g : S → ℝ × ℝ := fun x => E (B.symm (H'.symm (φ x)))
  have hgG : ∀ q, g (G q) = q := fun q => by
    simp only [g, G, φ.right_inv (hft q), f]
    rw [H'.left_inv (hball _ (hBmem _)).1, B.left_inv (hBsrc ▸ mem_univ _), E.apply_symm_apply]
  have hGrange : range G = φ.source ∩ φ ⁻¹' (H' '' ball 0 δ) := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨q, rfl⟩
      exact ⟨φ.map_target (hft q), B (E.symm q), hBmem _, (φ.right_inv (hft q)).symm⟩
    · obtain ⟨z, hz, e⟩ := hx.2
      exact ⟨E (B.symm z), by
        simp [G, f, B.right_inv (hBtgt.symm ▸ hz), e, φ.left_inv hx.1]⟩
  have hopen : IsOpen (range G) := by
    rw [hGrange]
    exact φ.isOpen_inter_preimage (H'.isOpen_image_of_subset_source isOpen_ball
      fun z hz => (hball z hz).1)
  have hB0 : B 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hE0 : E.symm 0 = 0 := map_zero _
  have hG0 : G 0 = b s := by
    simp only [G, f, hE0, hB0, hH'00]
    exact φ.left_inv (mem_chart_source ℂ (b s))
  refine ⟨G, g, hG, hopen, ?_, hgG, fun x hx => ?_, hG0, ?_, fun q => ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact (hball _ (hBmem _)).2.2.1
  · rw [hGrange] at hx
    obtain ⟨z, hz, e⟩ := hx.2
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ x :=
      (contMDiffOn_chart (x := b s)).contMDiffAt (φ.open_source.mem_nhds hx.1)
    have h2 : ContDiffAt ℝ ∞ (fun w => E (B.symm (H'.symm w))) (φ x) := by
      rw [← e]
      refine E.contDiff.contDiffAt.comp (H' z) (ContDiffAt.comp (H' z) ?_
        (hH's'.contDiffAt (H'.open_target.mem_nhds (H'.map_source (hball z hz).1))))
      rw [H'.left_inv (hball z hz).1]
      exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt (isOpen_ball.mem_nhds hz)
    exact h2.contMDiffAt.comp x h1
  · have hfd : ∀ q, signedArea (fderiv ℝ f q (1, 0)) (fderiv ℝ f q (0, 1)) ≠ 0 := fun q h0 => by
      have hd := (hf.differentiable (by simp) q).hasFDerivAt
      obtain ⟨M, hM⟩ : ∃ M : ℂ →L[ℝ] ℝ × ℝ,
          HasFDerivAt (fun w => E (B.symm (H'.symm w))) M (f q) := by
        refine ⟨_, (DifferentiableAt.hasFDerivAt ?_)⟩
        refine E.differentiableAt.comp (f q) (DifferentiableAt.comp (f q) ?_
          ((hH's'.contDiffAt (H'.open_target.mem_nhds (H'.map_source (hball _ (hBmem _)).1))
            ).differentiableAt (by simp)))
        rw [H'.left_inv (hball _ (hBmem _)).1]
        exact ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := (⊤ : ℕ∞))).contDiffAt
          (isOpen_ball.mem_nhds (hBmem _))).differentiableAt (by simp)
      have hid : M.comp (fderiv ℝ f q) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
        refine ((hM.comp q hd).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).unique
          (hasFDerivAt_id q)
        simp [f, H'.left_inv (hball _ (hBmem _)).1, B.left_inv (hBsrc ▸ mem_univ _)]
      refine Isotopy.signedArea_unit_ne_zero (L := fderiv ℝ f q) ?_ h0
      intro x y hxy
      have e := congrArg M hxy
      rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hid] at e
    have hcont : Continuous fun q => signedArea (fderiv ℝ f q (1, 0)) (fderiv ℝ f q (0, 1)) := by
      have := hf.continuous_fderiv (by simp)
      unfold signedArea
      fun_prop
    have h0 : 0 < signedArea (fderiv ℝ f 0 (1, 0)) (fderiv ℝ f 0 (0, 1)) := by
      have hBd : HasFDerivAt B (δ • ContinuousLinearMap.id ℝ ℂ) (0 : ℂ) := by
        have hc' : DifferentiableAt ℝ (fun z : ℂ => δ * (√(1 + ‖z‖ ^ 2))⁻¹) 0 := by
          refine (differentiableAt_const δ).mul (DifferentiableAt.inv ?_ (by simp))
          exact ((differentiableAt_const (1 : ℝ)).add
            ((contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero _)).sqrt (by simp)
        have := hc'.hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))
        refine (this.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall hBz)
        ext z
        simp
      have hEd : HasFDerivAt (fun q : ℝ × ℝ => E.symm q) (E.symm : ℝ × ℝ →L[ℝ] ℂ) 0 :=
        E.symm.hasFDerivAt
      have hH'd : HasFDerivAt H' (L.comp D) (B (E.symm 0)) := by
        rw [hE0, hB0, hH'e]
        exact hTd
      have hfd0 := hH'd.comp (0 : ℝ × ℝ)
        ((show HasFDerivAt B (δ • ContinuousLinearMap.id ℝ ℂ) (E.symm 0) by rw [hE0]; exact hBd
          ).comp (0 : ℝ × ℝ) hEd)
      rw [show fderiv ℝ f 0 = _ from hfd0.fderiv]
      show 0 < signedArea ((L.comp D) _) ((L.comp D) _)
      rw [signedArea_clm]
      refine mul_pos ?_ hTdet
      simp [E, signedArea]
      positivity
    intro q
    have hq : 0 < signedArea (fderiv ℝ f q (1, 0)) (fderiv ℝ f q (0, 1)) := by
      by_contra hle
      obtain ⟨y, hy⟩ := intermediate_value_univ q 0 hcont ⟨not_lt.1 hle, h0.le⟩
      exact hfd y hy
    have hsrc : G q ∈ φ.source := φ.map_target (hft q)
    obtain ⟨z, hz⟩ := exists_bandArea_eq (hG.of_le (by simp)) (x := b s) hsrc
    have e : bandArea G (b s) q = signedArea (fderiv ℝ f q (1, 0)) (fderiv ℝ f q (0, 1)) := by
      rw [bandArea]
      have : (fun r => chartAt ℂ (b s) (G r)) = f := funext fun r => φ.right_inv (hft r)
      rw [this]
    rw [← e, hz] at hq
    exact pos_of_mul_pos_right hq (Complex.normSq_nonneg z)
  · obtain ⟨-, -, -, h1, h2, h3⟩ := hball _ (hBmem (E.symm q))
    have hne : δ * (√(1 + ‖E.symm q‖ ^ 2))⁻¹ ≠ 0 := by positivity
    have hre : (B (E.symm q)).re = δ * (√(1 + ‖E.symm q‖ ^ 2))⁻¹ * q.1 := by
      rw [hBz]; simp [E]
    have him : (B (E.symm q)).im = δ * (√(1 + ‖E.symm q‖ ^ 2))⁻¹ * q.2 := by
      rw [hBz]; simp [E]
    exact ⟨h1.trans (by rw [hre]; simp [hne]), h2.trans (by rw [him]; simp [hne]),
      h3.trans (by rw [hre, him]; simp [hne])⟩

end FloerAnalysis.MinusParity

end
