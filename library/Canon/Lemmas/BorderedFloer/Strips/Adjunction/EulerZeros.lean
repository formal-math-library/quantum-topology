/-
The orders of the pairing of a height with a field at their zeros off the curves.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.EulerWeight
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.FieldOrder

/-!
# The orders off the curves

At a critical point at which a function is, in a smooth chart, a constant plus or minus two
squares, the conjugate of its gradient has as its order minus the product of the two signs.  The
pairing with a field adds the degree of the field.

## Main results

* `BorderedFloer.Strips.Adjunction.hasOrder_conj_gradient`: the order at a quadratic point.
* `BorderedFloer.Strips.Adjunction.hasOrder_domainTurn_zero`: the order of the turns of a domain.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Filter HeegaardFloer BorderedFloer.DomainFiniteness
open FloerAnalysis FloerAnalysis.RegionIndex FloerAnalysis.TransverseField

noncomputable section

namespace BorderedFloer.Strips.Adjunction

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The determinant of the derivative of the conjugate gradient of two signed squares. -/
theorem det_signedSquares {e₁ e₂ : ℝ} {A B : ℂ} {L : ℂ →L[ℝ] ℂ}
    (hL : ∀ v, L v = ((2 * e₁ * (conj A * v).re : ℝ) : ℂ) * conj A +
      ((2 * e₂ * (conj B * v).re : ℝ) : ℂ) * conj B) :
    L.det = -4 * e₁ * e₂ * (conj A * B).im ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr, hL]
  ring

/-- A number times its conjugate has order zero. -/
theorem hasOrder_mul_conj {g : ℂ → ℂ} {a : ℂ}
    (hg : ∀ᶠ z in 𝓝[≠] a, ContinuousAt g z ∧ g z ≠ 0) :
    HasOrder (fun z => conj (g z) * g z) a 0 := by
  refine (hasOrder_const one_ne_zero a).of_re_div_pos (hg.mono fun z hz =>
    (Complex.continuous_conj.continuousAt.comp hz.1).mul hz.1) (hg.mono fun z hz => ?_)
  rw [div_one, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_pos.2 hz.2

/-- **The order at a quadratic critical point.** -/
theorem hasOrder_conj_gradient {f : S → ℝ} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f) {p : S}
    {ψ : OpenPartialHomeomorph S ℂ} {e₁ e₂ : ℝ} (hq : IsQuadraticAt f p ψ e₁ e₂) {ν : ℤ}
    (hν : (ν : ℝ) = e₁ * e₂) :
    HasOrder (fun z => conj (dualVector (fderiv ℝ (f ∘ (chartAt ℂ p).symm) z))) (chartAt ℂ p p)
      (-ν) := by
  obtain ⟨hψ, hps, hp0, hsign, hquad⟩ := hq
  set χ := chartAt ℂ p with hχ
  have hχs := mem_chart_source ℂ p
  obtain ⟨hre, him⟩ := contMDiffOn_coordinates hψ
  set O := χ.target ∩ χ.symm ⁻¹' ψ.source
  have hO : IsOpen O := χ.isOpen_inter_preimage_symm ψ.open_source
  have hz₀ : χ p ∈ O := ⟨χ.map_source hχs, by rwa [mem_preimage, χ.left_inv hχs]⟩
  set a : ℂ → ℝ := (fun q => (ψ q).re) ∘ χ.symm with ha_def
  set b : ℂ → ℝ := (fun q => (ψ q).im) ∘ χ.symm with hb_def
  have ha : ContDiffOn ℝ ∞ a O := contDiffOn_comp_symm hre (chartAt_mem p)
  have hb : ContDiffOn ℝ ∞ b O := contDiffOn_comp_symm him (chartAt_mem p)
  have ha0 : a (χ p) = 0 := by simp [ha_def, χ.left_inv hχs, hp0]
  have hb0 : b (χ p) = 0 := by simp [hb_def, χ.left_inv hχs, hp0]
  set G := f ∘ χ.symm with hG
  -- the gradient near the point
  have hgrad : ∀ z ∈ O, conj (dualVector (fderiv ℝ G z)) =
      ((2 * e₁ * a z : ℝ) : ℂ) * conj (dualVector (fderiv ℝ a z)) +
        ((2 * e₂ * b z : ℝ) : ℂ) * conj (dualVector (fderiv ℝ b z)) := by
    intro z hz
    have hda := ((ha.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hz)).hasFDerivAt
    have hdb := ((hb.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hz)).hasFDerivAt
    have hev : G =ᶠ[𝓝 z] fun w => f p + (e₁ * (a w * a w) + e₂ * (b w * b w)) := by
      filter_upwards [hO.mem_nhds hz] with w hw
      rw [hG, Function.comp_apply, hquad _ hw.2, ha_def, hb_def]
      simp only [Function.comp_apply]
      ring
    have hd : HasFDerivAt (fun w => f p + (e₁ * (a w * a w) + e₂ * (b w * b w))) _ z :=
      (((hda.mul hda).const_mul e₁).add ((hdb.mul hdb).const_mul e₂)).const_add (f p)
    rw [hev.fderiv_eq, hd.fderiv]
    apply Complex.ext <;> simp [dualVector] <;> ring
  -- its derivative at the point
  have hdiff : ∀ u : ℂ → ℝ, ContDiffOn ℝ ∞ u O →
      DifferentiableAt ℝ (fun z => conj (dualVector (fderiv ℝ u z))) (χ p) := fun u hu => by
    have h1 : DifferentiableAt ℝ (fderiv ℝ u) (χ p) :=
      ((hu.fderiv_of_isOpen hO (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableOn
        one_ne_zero).differentiableAt
        (hO.mem_nhds hz₀)
    have h2 : (fun z => conj (dualVector (fderiv ℝ u z))) =
        fun z => ((fderiv ℝ u z 1 : ℝ) : ℂ) - ((fderiv ℝ u z Complex.I : ℝ) : ℂ) * Complex.I := by
      funext z
      apply Complex.ext <;> simp [dualVector]
    rw [h2]
    exact (Complex.ofRealCLM.differentiableAt.comp _ (h1.clm_apply
      (differentiableAt_const _))).sub ((Complex.ofRealCLM.differentiableAt.comp _
        (h1.clm_apply (differentiableAt_const _))).mul_const _)
  set A := dualVector (fderiv ℝ a (χ p)) with hA
  set B := dualVector (fderiv ℝ b (χ p)) with hB
  have hind : (conj A * B).im ≠ 0 := im_conj_chartGradient_ne_zero hψ hps
  have hterm : ∀ (e : ℝ) (u : ℂ → ℝ), ContDiffOn ℝ ∞ u O → u (χ p) = 0 →
      HasFDerivAt (fun z => ((2 * e * u z : ℝ) : ℂ) * conj (dualVector (fderiv ℝ u z)))
        ((conj (dualVector (fderiv ℝ u (χ p)))) •
          Complex.ofRealCLM.comp ((2 * e) • fderiv ℝ u (χ p))) (χ p) := by
    intro e u hu hu0
    have h1 := ((hu.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hz₀)).hasFDerivAt
    have h2 := (Complex.ofRealCLM.hasFDerivAt.comp (χ p) (h1.const_mul (2 * e))).mul'
      (hdiff u hu).hasFDerivAt
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [hu0, mul_comm]
  set L : ℂ →L[ℝ] ℂ := conj A • Complex.ofRealCLM.comp ((2 * e₁) • fderiv ℝ a (χ p)) +
    conj B • Complex.ofRealCLM.comp ((2 * e₂) • fderiv ℝ b (χ p))
  have hLd : HasFDerivAt (fun z => conj (dualVector (fderiv ℝ G z))) L (χ p) :=
    ((hterm e₁ a ha ha0).add (hterm e₂ b hb hb0)).congr_of_eventuallyEq
      (eventually_of_mem (hO.mem_nhds hz₀) hgrad)
  have hdet : L.det = -4 * e₁ * e₂ * (conj A * B).im ^ 2 := det_signedSquares fun v => by
    rw [hA, hB, ← apply_eq_re, ← apply_eq_re]
    simp [L, hA, hB, mul_comm, mul_left_comm]
  have hg0 : conj (dualVector (fderiv ℝ G (χ p))) = 0 := by
    rw [hgrad _ hz₀, ha0, hb0]
    simp
  have hcont : ∀ᶠ z in 𝓝 (χ p), ContinuousAt (fun z => conj (dualVector (fderiv ℝ G z))) z := by
    filter_upwards [χ.open_target.mem_nhds hz₀.1] with z hz
    have hGs : ContDiffOn ℝ ∞ G (χ.target ∩ χ.symm ⁻¹' univ) :=
      contDiffOn_comp_symm hf.contMDiffOn (chartAt_mem p)
    rw [preimage_univ, inter_univ] at hGs
    have h1 := (hGs.continuousOn_fderiv_of_isOpen χ.open_target (by simp)).continuousAt
      (χ.open_target.mem_nhds hz)
    refine Complex.continuous_conj.continuousAt.comp ?_
    exact (Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
      ((h1.clm_apply continuousAt_const (g := fun _ => (1 : ℂ))).prodMk
        (h1.clm_apply continuousAt_const (g := fun _ => Complex.I)))).congr
      (Eventually.of_forall fun y => by
        apply Complex.ext <;> simp [dualVector, Complex.equivRealProdCLM_symm_apply])
  have hsq : 0 < (conj A * B).im ^ 2 := pow_two_pos_of_ne_zero hind
  rcases lt_or_gt_of_ne (show e₁ * e₂ ≠ 0 by
    rcases hsign with h | h | h <;> simp only [Prod.mk.injEq] at h <;> simp [h.1, h.2]) with
    hneg | hpos
  · have hν1 : ν = -1 := by
      rcases hsign with h | h | h <;> simp only [Prod.mk.injEq] at h <;> rw [h.1, h.2] at hneg hν
      · norm_num at hneg
      · norm_num at hneg
      · norm_num at hν
        exact_mod_cast hν
    rw [hν1, neg_neg]
    refine hasOrder_of_hasFDerivAt hLd hg0 ?_ (hcont.filter_mono nhdsWithin_le_nhds)
    rw [hdet]
    nlinarith
  · have hν1 : ν = 1 := by
      rcases hsign with h | h | h <;> simp only [Prod.mk.injEq] at h <;> rw [h.1, h.2] at hpos hν
      · norm_num at hν
        exact_mod_cast hν
      · norm_num at hν
        exact_mod_cast hν
      · norm_num at hpos
    set g := fun z => conj (dualVector (fderiv ℝ G z))
    have hconj : HasOrder (fun z => conj (g z)) (χ p) 1 := by
      refine hasOrder_of_hasFDerivAt
        (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp (χ p) hLd)
        (show conj (g (χ p)) = 0 by simp only [g, hg0, map_zero]) ?_
        ((hcont.mono fun z hz => Complex.continuous_conj.continuousAt.comp hz).filter_mono
          nhdsWithin_le_nhds)
      rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
        show LinearMap.det
          ((Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = -1 from
            Complex.det_conjAe]
      have : L.det < 0 := by
        rw [hdet]
        nlinarith
      rw [ContinuousLinearMap.det] at this
      linarith
    have hev : ∀ᶠ z in 𝓝[≠] χ p, ContinuousAt g z ∧ g z ≠ 0 :=
      (hcont.filter_mono nhdsWithin_le_nhds).and
        (hconj.eventually_ne_zero.mono fun z hz h0 => hz (by rw [h0, map_zero]))
    obtain ⟨m, hm⟩ := exists_hasOrder hev
    have hsum := (hconj.mul hm).unique (hasOrder_mul_conj hev)
    rw [hν1, show (-1 : ℤ) = m by linarith]
    exact hm

/-- Away from the zeros the degree of a field is zero. -/
theorem fieldDegree_eq_zero {V : S → ℂ} (hV : IsContinuousField V) {p : S} (hp : V p ≠ 0)
    (hev : ∀ᶠ y in 𝓝[≠] p, V y ≠ 0) : fieldDegree V p = 0 := by
  refine (hasOrder_component hV hev (chartAt_mem p) (mem_chart_source ℂ p)).unique
    (hasOrder_zero_of_ne ?_ ?_)
  · filter_upwards [(chartAt ℂ p).open_target.mem_nhds
      ((chartAt ℂ p).map_source (mem_chart_source ℂ p))] with z hz
    exact ((hV _ (chartAt_mem p)).continuousAt ((chartAt ℂ p).open_source.mem_nhds
      ((chartAt ℂ p).map_target hz))).comp ((chartAt ℂ p).continuousAt_symm hz)
  · rw [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
    exact component_ne_zero (chartAt_mem p) (mem_chart_source ℂ p) hp

end BorderedFloer.Strips.Adjunction

namespace BorderedFloer.Strips.Adjunction

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {V : H.Surface → ℂ} {h : H.Surface → ℝ} {C : Finset H.Surface}
  {ψ : H.Surface → OpenPartialHomeomorph H.Surface ℂ} {ε₁ ε₂ : H.Surface → ℝ}
  {φ : H.Surface → ℝ} {n : H.Surface → ℤ}

open Classical in
/-- The order of the pairing at a point off the curves. -/
theorem hasOrder_gradientPairing (hV : IsAngularField H V)
    (hh : IsAdaptedHeight H V h C ψ ε₁ ε₂) {ν : H.Surface → ℤ}
    (hν : ∀ p ∈ C, (ν p : ℝ) = ε₁ p * ε₂ p) {p : H.Surface}
    (hp : p ∉ H.alphaSet ∪ H.betaSet) :
    HasOrder (fun z => gradientPairing h V ((chartAt ℂ p).symm z)) (chartAt ℂ p p)
      ((if p ∈ C then -ν p else 0) + fieldDegree V p) := by
  set χ := chartAt ℂ p
  have hχs := mem_chart_source ℂ p
  have hev : ∀ᶠ y in 𝓝[≠] p, V y ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds ((hV.finite_zeros.subset sdiff_subset).isClosed.isOpen_compl
      |>.mem_nhds (fun h0 : p ∈ {a | V a = 0} \ {p} => h0.2 rfl)), self_mem_nhdsWithin]
      with y hy hne h0
    exact hy ⟨h0, hne⟩
  have hcomp := hasOrder_component hV.continuous hev (chartAt_mem p) hχs
  have hgrad : HasOrder (fun z => conj (dualVector (fderiv ℝ (h ∘ χ.symm) z))) (χ p)
      (if p ∈ C then -ν p else 0) := by
    split_ifs with hC
    · exact hasOrder_conj_gradient hh.smooth (hh.quadratic p hC) (hν p hC)
    refine hasOrder_zero_of_ne ?_ ?_
    · filter_upwards [χ.open_target.mem_nhds (χ.map_source hχs)] with z hz
      have hGs : ContDiffOn ℝ ∞ (h ∘ χ.symm) (χ.target ∩ χ.symm ⁻¹' univ) :=
        contDiffOn_comp_symm hh.smooth.contMDiffOn (chartAt_mem p)
      rw [preimage_univ, inter_univ] at hGs
      have h1 := (hGs.continuousOn_fderiv_of_isOpen χ.open_target (by simp)).continuousAt
        (χ.open_target.mem_nhds hz)
      refine Complex.continuous_conj.continuousAt.comp ?_
      exact (Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
        ((h1.clm_apply continuousAt_const (g := fun _ => (1 : ℂ))).prodMk
          (h1.clm_apply continuousAt_const (g := fun _ => Complex.I)))).congr
        (Eventually.of_forall fun y => by
          apply Complex.ext <;> simp [dualVector, Complex.equivRealProdCLM_symm_apply])
    · simpa [chartGradient] using fun h0 => hC ((hh.critical p hp).1 h0)
  refine (hgrad.mul hcomp).congr ?_
  filter_upwards [nhdsWithin_le_nhds (χ.open_target.mem_nhds (χ.map_source hχs))] with z hz
  rw [gradientPairing_eq (chartAt_mem p) (χ.map_target hz) ((hh.smooth _).of_le (by simp)),
    χ.right_inv hz]

open Classical in
/-- **The order of the turns at a zero off the curves.** -/
theorem hasOrder_domainTurn_zero (hV : IsAngularField H V)
    (hh : IsAdaptedHeight H V h C ψ ε₁ ε₂) {ν : H.Surface → ℤ}
    (hν : ∀ p ∈ C, (ν p : ℝ) = ε₁ p * ε₂ p)
    (hφ0 : ∀ p ∉ H.alphaSet ∪ H.betaSet,
      gradientPairing h V p ^ 2 ∈ Complex.slitPlane ∨ ∀ᶠ y in 𝓝 p, φ y = 0)
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    {p : H.Surface} (hp : p ∉ H.alphaSet ∪ H.betaSet) (hz : p ∈ C ∨ V p = 0) :
    HasOrder (fun z => domainTurn H V h φ n ((chartAt ℂ p).symm z)) (chartAt ℂ p p)
      (2 * n p * ((if p ∈ C then -ν p else 0) + fieldDegree V p)) := by
  have h0 := (hh.gradientPairing_eq_zero hp).2 hz
  refine (hasOrder_turnPower (hasOrder_gradientPairing hV hh hν hp) (n p)).congr ?_
  have hev := domainTurn_eventuallyEq (V := V) (h := h) hn hp
    ((hφ0 p hp).resolve_left fun hs => Complex.slitPlane_ne_zero hs (by rw [h0]; simp))
  have hc := ((chartAt ℂ p).continuousAt_symm
    ((chartAt ℂ p).map_source (mem_chart_source ℂ p))).tendsto
  rw [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)] at hc
  exact nhdsWithin_le_nhds (hc.eventually hev)

end BorderedFloer.Strips.Adjunction

end
