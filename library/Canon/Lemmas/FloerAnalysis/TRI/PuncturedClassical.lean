/-
Classical derivatives of sections of the punctured strip.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedTest

/-!
# The jet of a section of class `C¹`

If the representative of a section of the punctured strip is of class `C¹` in the open strip, the
stored jet is `(u, σ ∂u/∂s, σ ∂u/∂t)` there: this holds for the part of the section in each chart,
and at every point one of the partition functions does not vanish.

## Main results

* `FloerAnalysis.Punctured.jet_ae_eq_fderiv`: the stored jet of a section of class `C¹`.
-/

open MeasureTheory Set Filter Topology HeegaardFloer
open scoped Real ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Punctured

variable {C : Finset ℝ} {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hC : IsSpaced C}

/-- The strip and its interior carry the same measure as the weighted one up to null sets. -/
theorem absolutelyContinuous_puncturedMeasure :
    (volume : Measure (ℝ × ℝ)).restrict strip ≪ puncturedMeasure C :=
  withDensity_absolutelyContinuous' (measurable_puncturedDensity C).ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun x =>
      (ENNReal.ofReal_pos.2 (zero_lt_one.trans_le (one_le_puncturedDensity C x))).ne')

/-- The part on the strip of a section, in the open strip. -/
theorem rep_mainPart_eqOn (ξ : PuncturedSections d hC p) :
    EqOn (CR.rep (mainPart ξ)) (fun x => mainCut inner C x • rep ξ x) openStrip := by
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_openStrip
    ((CR.continuousOn_rep _).mono TR.openStrip_subset_strip)
    ((contDiff_mainCut (contDiff_profile _ _) C).continuous.continuousOn.smul
      ((continuousOn_rep ξ).mono (interior_strip_eq_openStrip ▸ interior_strip_subset)))
  rw [restrict_openStrip]
  filter_upwards [CR.rep_ae_eq (mainPart ξ),
    coeFn_mainRestrict hC (ξ : Lp (TR.Jet d) p (puncturedMeasure C)),
    absolutelyContinuous_puncturedMeasure.ae_le (rep_ae_eq ξ), ae_restrict_mem_interior]
    with x h₁ h₂ h₃ hx
  rw [← h₁, ← h₃]
  show (mainRestrict hC (ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x).1 = _
  rw [h₂]
  simp [mainRestrictField]

/-- Where the partition function at a puncture does not vanish the equations of the two sides
determine the derivatives. -/
theorem eq_zero_of_rotation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ψ : ℝ} {k : ℂ}
    (hψ : ψ ≠ 0) (hk : k ≠ 0) {A B : V} (h₁ : ψ • (k.re • A + k.im • B) = 0)
    (h₂ : ψ • ((-k.im) • A + k.re • B) = 0) : A = 0 ∧ B = 0 := by
  rw [smul_eq_zero, or_iff_right hψ] at h₁ h₂
  have hn : k.re * k.re + k.im * k.im ≠ 0 := by
    rw [← Complex.normSq_apply]
    exact (Complex.normSq_pos.2 hk).ne'
  constructor
  · refine (smul_eq_zero.1 (?_ : (k.re * k.re + k.im * k.im) • A = 0)).resolve_left hn
    have := congrArg₂ (fun a b : V => k.re • a - k.im • b) h₁ h₂
    simp only [smul_zero, sub_zero] at this
    rw [← this]
    module
  · refine (smul_eq_zero.1 (?_ : (k.re * k.re + k.im * k.im) • B = 0)).resolve_left hn
    have := congrArg₂ (fun a b : V => k.im • a + k.re • b) h₁ h₂
    simp only [smul_zero, add_zero] at this
    rw [← this]
    module

/-- A change of variable that undoes the scale determines the classical derivatives where its
cutoff does not vanish. -/
theorem derivatives_eq_of_jetPull {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {θ : ℝ}
    {L : ℝ × ℝ →L[ℝ] ℝ} {k : ℂ} {r σ : ℝ} (hθ : θ ≠ 0) (hk : k ≠ 0) (hσ : σ * r = 1)
    {v S T : V} {ab : V × V}
    (h : jetPull θ L (k * r) (v, ab) = (θ • v, θ • (k.re • S + k.im • T) + L (1, 0) • v,
      θ • ((-k.im) • S + k.re • T) + L (0, 1) • v)) :
    ab = (σ • S, σ • T) := by
  simp only [jetPull_apply, Prod.ext_iff, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, zero_add, add_left_inj] at h
  obtain ⟨-, h₁, h₂⟩ := h
  obtain ⟨hA, hB⟩ := eq_zero_of_rotation hθ hk (A := r • ab.1 - S) (B := r • ab.2 - T)
    (by rw [← sub_eq_zero] at h₁; rw [← h₁]; module)
    (by rw [← sub_eq_zero] at h₂; rw [← h₂]; module)
  refine Prod.ext ?_ ?_
  · rw [← sub_eq_zero.1 hA, smul_smul, hσ, one_smul]
  · rw [← sub_eq_zero.1 hB, smul_smul, hσ, one_smul]

/-- Where the partition function at a puncture does not vanish, the derivatives of a section of
class `C¹` are the stored ones. -/
theorem jet_snd_ae_eq_corner (ξ : PuncturedSections d hC p)
    (hξ : ContDiffOn ℝ 1 (rep ξ) openStrip) (c : C) :
    ∀ᵐ x ∂puncturedMeasure C, punctureCut inner c x ≠ 0 →
      ((ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x).2 =
        (scale C x • fderiv ℝ (rep ξ) x (1, 0), scale C x • fderiv ℝ (rep ξ) x (0, 1)) := by
  set η : Lp (TR.Jet d) p (puncturedMeasure C) := (ξ : Lp (TR.Jet d) p (puncturedMeasure C))
  have hRd : ∀ x ∈ openStrip, HasFDerivAt (rep ξ) (fderiv ℝ (rep ξ) x) x := fun x hx =>
    ((hξ.contDiffAt (isOpen_openStrip.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  set τ := holoMap (cornerInv (c : ℝ)) with hτ
  have hψ := contDiff_endCut (P := inner) (contDiff_profile _ _)
  have hT : DifferentiableOn ℂ (cornerInv (c : ℝ)) complexStrip := fun w hw =>
    (hasDerivAt_cornerInv hw).differentiableAt.differentiableWithinAt
  have hτm : MapsTo τ openStrip openStrip := mapsTo_holoMap mapsTo_cornerInv
  have hτd : ∀ y ∈ openStrip, ContDiffAt ℝ 1 τ y := fun y hy => by
    have hz := mem_interior_strip_iff.1 (interior_strip_eq_openStrip.symm ▸ hy)
    exact Complex.equivRealProdCLM.contDiff.contDiffAt.comp y
      (((hT.analyticOnNhd isOpen_complexStrip _ hz).restrictScalars.contDiffAt).comp y
        Complex.equivRealProdCLM.symm.contDiff.contDiffAt)
  have hcut : ∀ y ∈ openStrip, y ∉ endRegion → endCut inner y = 0 := fun y hy hA => by
    refine profile_of_ge (by norm_num) ?_
    have h : ¬Real.exp (2 * π * y.2) < 1 / 12 := fun h =>
      hA ⟨interior_strip_eq_openStrip.symm ▸ hy, h⟩
    linarith [not_lt.1 h]
  have hrestr := (exists_isSubstitution_cornerRestrict (Fin d → ℂ) hC c).choose_spec
  have heqon : EqOn (CR.rep (cornerPart c ξ)) (fun y => endCut inner y • rep ξ (τ y))
      openStrip := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_openStrip
      ((CR.continuousOn_rep _).mono TR.openStrip_subset_strip)
      (hψ.continuous.continuousOn.smul (hξ.continuousOn.comp
        (fun y hy => (hτd y hy).continuousAt.continuousWithinAt) hτm))
    rw [restrict_openStrip]
    filter_upwards [CR.rep_ae_eq (cornerPart c ξ), coeFn_cornerRestrict hC c η,
      hrestr.congr_ae (η' := fun x => (rep ξ x, (η x).2))
        ((rep_ae_eq ξ).mono fun x hx => Prod.ext hx rfl),
      ae_restrict_mem_interior] with y h₁ h₂ h₃ hy
    rw [← h₁]
    show (cornerRestrict hC c η y).1 = _
    rw [h₂]
    by_cases hA : y ∈ endRegion
    · simp only [substitutionFun, indicator_of_mem hA] at h₃
      rw [h₃]
      simp [cornerRestrictField, hτ, endCut]
    · rw [cornerRestrictField_eq_zero fun h => hA ⟨hy, h⟩]
      simp [hcut y (interior_strip_eq_openStrip ▸ hy) hA]
  have h1 : ContDiffOn ℝ 1 (CR.rep (cornerPart c ξ)) openStrip := by
    refine ContDiffOn.congr (fun y hy => ?_) heqon
    exact (((hψ.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt).smul
      ((hξ.contDiffAt (isOpen_openStrip.mem_nhds (hτm hy))).comp y (hτd y hy))).contDiffWithinAt
  have hy : ∀ᵐ y ∂(volume : Measure (ℝ × ℝ)).restrict strip, y ∈ endRegion →
      endCut inner y ≠ 0 → (η (τ y)).2 =
        (scale C (τ y) • fderiv ℝ (rep ξ) (τ y) (1, 0),
          scale C (τ y) • fderiv ℝ (rep ξ) (τ y) (0, 1)) := by
    filter_upwards [TR.jet_ae_eq_fderiv h1, coeFn_cornerRestrict hC c η,
      hrestr.congr_ae (η' := fun x => (rep ξ x, (η x).2))
        ((rep_ae_eq ξ).mono fun x hx => Prod.ext hx rfl),
      ae_restrict_mem_interior] with y h₁ h₂ h₃ hys hA hne
    have hyo : y ∈ openStrip := interior_strip_eq_openStrip ▸ hys
    have hz := mem_interior_strip_iff.1 hys
    set k := deriv (cornerInv (c : ℝ)) (Complex.equivRealProdCLM.symm y) with hk
    have hd : HasFDerivAt (CR.rep (cornerPart c ξ))
        (endCut inner y • (fderiv ℝ (rep ξ) (τ y)).comp (planeMul k) +
          (fderiv ℝ (endCut inner) y).smulRight (rep ξ (τ y))) y :=
      (((hψ.differentiable (by simp)) y).hasFDerivAt.smul
        ((hRd (τ y) (hτm hyo)).comp y (hasFDerivAt_holoMap (hT.differentiableAt
          (isOpen_complexStrip.mem_nhds hz)).hasDerivAt))).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_openStrip.mem_nhds hyo) heqon)
    have heq : cornerRestrictField C c y (rep ξ (τ y), (η (τ y)).2) =
        (CR.rep (cornerPart c ξ) y,
          fderiv ℝ (CR.rep (cornerPart c ξ)) y (1, 0),
          fderiv ℝ (CR.rep (cornerPart c ξ)) y (0, 1)) := by
      rw [← h₁]
      simp only [substitutionFun, indicator_of_mem hA] at h₃
      exact (h₂.trans h₃).symm
    have hkne : k ≠ 0 := by
      rw [hk, (hasDerivAt_cornerInv (c := (c : ℝ)) hz).deriv]
      exact fun h => by simpa [h] using deriv_cornerInv_mul (c := (c : ℝ)) hz
    have hlin : ∀ a b : ℝ, fderiv ℝ (rep ξ) (τ y) (a, b) =
        a • fderiv ℝ (rep ξ) (τ y) (1, 0) + b • fderiv ℝ (rep ξ) (τ y) (0, 1) := fun a b => by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    rw [hd.fderiv, cornerRestrictField, heqon hyo] at heq
    refine derivatives_eq_of_jetPull hne hkne (scale_spec C (τ y)).2.2 (heq.trans ?_)
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, planeMul_apply, one_mul, zero_mul, sub_zero,
      zero_sub, zero_add, add_zero]
    rw [hlin k.re k.im, hlin (-k.im) k.re]
  -- back to the punctured strip
  obtain ⟨k, B, hext⟩ := exists_isSubstitution_cornerExtend (V := Fin d → ℂ) hC c
  have hmap := (Measure.absolutelyContinuous_of_le_smul hext.map_le).ae_le hy
  have hpull := ae_of_ae_map hext.aemeasurable hmap
  rw [ae_restrict_iff' hext.measurableSet] at hpull
  filter_upwards [hpull, ae_mem_interior C] with x hx hxi hne
  have hsz : cornerSize c (Complex.equivRealProdCLM.symm x) < 1 / 12 := by
    by_contra h
    exact hne (profile_of_ge (by norm_num) (by linarith [not_lt.1 h]))
  have hA : x ∈ punctureRegion c := ⟨hxi, hsz⟩
  have hback : τ (holoMap (cornerMap (c : ℝ)) x) = x := by
    simp only [hτ, holoMap, ContinuousLinearEquiv.symm_apply_apply,
      cornerInv_cornerMap (mem_interior_strip_iff.1 hxi),
      ContinuousLinearEquiv.apply_symm_apply]
  have hcut' : endCut inner (holoMap (cornerMap (c : ℝ)) x) = punctureCut inner c x := by
    rw [endCut, punctureCut, exp_holoMap_cornerMap hxi]
  have := hx hA ((mapsTo_regions (c : ℝ)).1 hA) (hcut'.symm ▸ hne)
  rwa [hback] at this

/-- **The jet of a section of class `C¹`.** -/
theorem jet_ae_eq_fderiv (ξ : PuncturedSections d hC p) (hξ : ContDiffOn ℝ 1 (rep ξ) openStrip) :
    ⇑(ξ : Lp (TR.Jet d) p (puncturedMeasure C)) =ᵐ[puncturedMeasure C] fun x =>
      (rep ξ x, scale C x • fderiv ℝ (rep ξ) x (1, 0),
        scale C x • fderiv ℝ (rep ξ) x (0, 1)) := by
  set η : Lp (TR.Jet d) p (puncturedMeasure C) := (ξ : Lp (TR.Jet d) p (puncturedMeasure C))
  have hac : puncturedMeasure C ≪ volume.restrict strip := withDensity_absolutelyContinuous _ _
  have hRd : ∀ x ∈ openStrip, HasFDerivAt (rep ξ) (fderiv ℝ (rep ξ) x) x := fun x hx =>
    ((hξ.contDiffAt (isOpen_openStrip.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  -- on the strip
  have hmain : ∀ᵐ x ∂puncturedMeasure C, mainCut inner C x ≠ 0 →
      (η x).2 = (scale C x • fderiv ℝ (rep ξ) x (1, 0), scale C x • fderiv ℝ (rep ξ) x (0, 1)) := by
    have hχ := contDiff_mainCut (P := inner) (contDiff_profile _ _) C
    have h1 : ContDiffOn ℝ 1 (CR.rep (mainPart ξ)) openStrip :=
      ((hχ.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn.smul hξ).congr (rep_mainPart_eqOn ξ)
    refine hac.ae_le ?_
    filter_upwards [TR.jet_ae_eq_fderiv h1, coeFn_mainRestrict hC η,
      absolutelyContinuous_puncturedMeasure.ae_le (rep_ae_eq ξ), ae_restrict_mem_interior]
      with x h₁ h₂ h₃ hx hne
    have hxo : x ∈ openStrip := interior_strip_eq_openStrip ▸ hx
    have hd : HasFDerivAt (CR.rep (mainPart ξ))
        (mainCut inner C x • fderiv ℝ (rep ξ) x +
          (fderiv ℝ (mainCut inner C) x).smulRight (rep ξ x)) x :=
      (((hχ.differentiable (by simp)) x).hasFDerivAt.smul (hRd x hxo)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_openStrip.mem_nhds hxo) (rep_mainPart_eqOn ξ))
    have heq : mainRestrictField C x (η x) = (CR.rep (mainPart ξ) x,
        fderiv ℝ (CR.rep (mainPart ξ)) x (1, 0), fderiv ℝ (CR.rep (mainPart ξ)) x (0, 1)) := by
      rw [← h₁]
      exact h₂.symm
    obtain ⟨hσ, -, hsc⟩ := scale_spec C x
    rw [hd.fderiv, mainRestrictField, jetPull_apply] at heq
    simp only [Prod.ext_iff, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, one_mul,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_smul, add_zero, neg_zero, zero_add,
      show (η x).1 = rep ξ x from h₃, add_left_inj] at heq
    rw [mul_smul, mul_smul] at heq
    obtain ⟨-, h₄, h₅⟩ := heq
    refine Prod.ext ?_ ?_
    · rw [← smul_right_injective (Fin d → ℂ) hne h₄, smul_smul, hsc, one_smul]
    · rw [← smul_right_injective (Fin d → ℂ) hne h₅, smul_smul, hsc, one_smul]
  have hcorner := fun c : C => jet_snd_ae_eq_corner ξ hξ c
  filter_upwards [rep_ae_eq ξ, hmain, ae_all_iff.2 hcorner] with x h₁ h₂ h₃
  refine Prod.ext h₁ ?_
  by_cases hm : mainCut inner C x = 0
  · obtain ⟨c, hc, hne⟩ : ∃ c ∈ C, punctureCut inner c x ≠ 0 := by
      by_contra h
      push Not at h
      rw [mainCut, Finset.sum_eq_zero h, sub_zero] at hm
      exact one_ne_zero hm
    exact h₃ ⟨c, hc⟩ hne
  · exact h₂ hm

end FloerAnalysis.Punctured
