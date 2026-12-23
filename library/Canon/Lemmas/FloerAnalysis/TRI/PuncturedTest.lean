/-
Test sections of the punctured strip.
-/
import Canon.Lemmas.FloerAnalysis.TR.AugmentedChart
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedRep

/-!
# Test sections of the punctured strip

A map of class `C¹` with compact support in the open strip is a section of the punctured strip,
with stored jet `(f, σ ∂f/∂s, σ ∂f/∂t)`: its part in every chart is again such a map.

## Main results

* `FloerAnalysis.Punctured.exists_testSection`: the section of a test map.
-/

open MeasureTheory Set Filter Topology HeegaardFloer
open scoped Real ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Punctured

variable {C : Finset ℝ} {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A change of variable that undoes the scale, on a scaled classical jet. -/
theorem jetPull_scaled {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {r σ : ℝ}
    (hσ : σ * r = 1) (θ : ℝ) (L : ℝ × ℝ →L[ℝ] ℝ) (k : ℂ) (v a b : V) :
    jetPull θ L (k * r) (v, σ • a, σ • b) =
      (θ • v, θ • (k.re • a + k.im • b) + L (1, 0) • v,
        θ • ((-k.im) • a + k.re • b) + L (0, 1) • v) := by
  have h : ∀ t : ℝ, θ * (t * r) * σ = θ * t := fun t => by
    linear_combination θ * t * hσ
  simp only [jetPull_apply, smul_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, zero_add, smul_add, mul_neg, neg_mul, h]

/-- The open strip is the interior of the strip. -/
theorem interior_strip_eq_openStrip : interior strip = openStrip := by
  rw [strip, interior_prod_eq, interior_Icc, interior_univ, openStrip]

/-- The coordinate at a puncture is continuous on the open strip. -/
theorem continuousOn_holoMap {T : ℂ → ℂ} (hT : DifferentiableOn ℂ T complexStrip) :
    ContinuousOn (holoMap T) openStrip :=
  Complex.equivRealProdCLM.continuous.comp_continuousOn (hT.continuousOn.comp
    Complex.equivRealProdCLM.symm.continuous.continuousOn fun _ hx =>
      mem_interior_strip_iff.1 (interior_strip_eq_openStrip.symm ▸ hx))

/-- The image of a point of the open strip is one, for a map of the open strip to itself. -/
theorem mapsTo_holoMap {T : ℂ → ℂ} (hT : MapsTo T complexStrip complexStrip) :
    MapsTo (holoMap T) openStrip openStrip := fun _ hx => by
  rw [← interior_strip_eq_openStrip] at hx ⊢
  rw [mem_interior_strip_iff, holoMap, ContinuousLinearEquiv.symm_apply_apply]
  exact hT (mem_interior_strip_iff.1 hx)

/-- The weight is continuous on the strip without the punctures. -/
theorem continuousOn_puncturedDensity :
    ContinuousOn (puncturedDensity C) (puncturedStrip C) := by
  refine continuousOn_const.add (continuousOn_finsetSum C fun c hc x hx => ?_)
  have he : Continuous fun y : ℝ × ℝ => cornerExp c (Complex.equivRealProdCLM.symm y) := by
    simp only [cornerExp]
    fun_prop
  refine (((he.continuousAt.div (continuousAt_const.sub he.continuousAt)
    (sub_ne_zero.2 fun e => hx.2 c hc ?_)).norm).pow 2).continuousWithinAt
  simp [cornerSize, ← e]

/-- **Test sections.**  A map of class `C¹` with compact support in the open strip is a section
of the punctured strip with the scaled classical jet. -/
theorem exists_testSection {hC : IsSpaced C} (hp' : p ≠ ⊤) {f : ℝ × ℝ → Fin d → ℂ}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ openStrip) :
    ∃ η : PuncturedSections d hC p,
      ⇑(η : Lp (TR.Jet d) p (puncturedMeasure C)) =ᵐ[puncturedMeasure C] fun x =>
        (f x, scale C x • fderiv ℝ f x (1, 0), scale C x • fderiv ℝ f x (0, 1)) := by
  set j : ℝ × ℝ → TR.Jet d := fun x =>
    (f x, scale C x • fderiv ℝ f x (1, 0), scale C x • fderiv ℝ f x (0, 1)) with hj
  -- the class of the jet
  have hK : IsCompact (tsupport f) := hc
  have hKs : tsupport f ⊆ puncturedStrip C := fun x hx =>
    interior_strip_subset (interior_strip_eq_openStrip.symm ▸ hs hx)
  have hjm : MemLp j p (puncturedMeasure C) := by
    have hd := hf.continuous_fderiv one_ne_zero
    have hσ : Measurable (scale C) := (measurable_scale C).1
    have hm : AEStronglyMeasurable j (puncturedMeasure C) :=
      hf.continuous.aestronglyMeasurable.prodMk
        ((hσ.aestronglyMeasurable.smul (hd.clm_apply continuous_const).aestronglyMeasurable).prodMk
          (hσ.aestronglyMeasurable.smul (hd.clm_apply continuous_const).aestronglyMeasurable))
    obtain ⟨M₀, hM₀⟩ := hc.exists_bound_of_continuous hf.continuous
    obtain ⟨M₁, hM₁⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hd
    have hoff : ∀ x ∉ tsupport f, j x = 0 := fun x hx => by
      simp [hj, image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx]
    have hb : ∀ x, ‖j x‖ ≤ max M₀ M₁ := fun x => by
      have h1 : ∀ v : ℝ × ℝ, ‖v‖ ≤ 1 → ‖scale C x • fderiv ℝ f x v‖ ≤ M₁ := fun v hv => by
        rw [norm_smul, Real.norm_of_nonneg (scale_spec C x).1.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) (scale_spec C x).2.1).trans
          (((fderiv ℝ f x).le_opNorm v).trans
            ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (hM₁ x)))
      refine max_le ((hM₀ x).trans (le_max_left _ _)) (max_le ?_ ?_) <;>
        exact (h1 _ (by simp [Prod.norm_def])).trans (le_max_right _ _)
    obtain ⟨W, hW⟩ := hK.exists_bound_of_continuousOn
      (f := puncturedDensity C) (continuousOn_puncturedDensity.mono hKs)
    have hfin : puncturedMeasure C (tsupport f) < ⊤ := by
      rw [puncturedMeasure, withDensity_apply _ hK.isClosed.measurableSet]
      refine (setLIntegral_mono measurable_const fun x hx =>
        ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hW x hx))).trans_lt ?_
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((Measure.restrict_apply_le _ _).trans_lt hK.measure_lt_top)
    have : IsFiniteMeasure ((puncturedMeasure C).restrict (tsupport f)) :=
      isFiniteMeasure_restrict.2 hfin.ne
    refine MemLp.ae_eq (f := (tsupport f).indicator j) (Eventually.of_forall fun x => ?_) ?_
    · by_cases hx : x ∈ tsupport f <;> simp [hx, hoff]
    · exact (memLp_indicator_iff_restrict hK.isClosed.measurableSet).2
        (MemLp.of_bound hm.restrict _ (Eventually.of_forall hb))
  set ξ : Lp (TR.Jet d) p (puncturedMeasure C) := hjm.toLp _
  refine ⟨⟨ξ, mem_puncturedSpace.2 ⟨?_, fun c => ?_⟩⟩, hjm.coeFn_toLp⟩
  · -- the part on the strip
    have hχ := contDiff_mainCut (P := inner) (contDiff_profile _ _) C
    have hf' : ContDiff ℝ 1 fun x => mainCut inner C x • f x :=
      (hχ.of_le (WithTop.coe_le_coe.2 le_top)).smul hf
    have hoff' : ∀ x ∉ tsupport f, mainCut inner C x • f x = 0 := fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
    have hts : tsupport (fun x => mainCut inner C x • f x) ⊆ tsupport f :=
      closure_minimal (fun x hx => by_contra fun h => hx (hoff' x h)) hK.isClosed
    obtain ⟨η, hη⟩ := TR.exists_testSection (p := p) hp' hf'
      (HasCompactSupport.intro hK hoff') (hts.trans hs)
    suffices he : mainRestrict hC ξ = CR.jet η by
      rw [he]; exact η.2
    refine Lp.ext ?_
    refine (coeFn_mainRestrict hC ξ).trans (EventuallyEq.trans ?_ hη.symm)
    filter_upwards [(exists_isSubstitution_mainRestrict (Fin d → ℂ) hC).choose_spec.congr_ae
      hjm.coeFn_toLp, ae_restrict_mem_interior] with x hx hxs
    simp only [substitutionFun, id, indicator_of_mem (interior_subset hxs)] at hx
    refine hx.trans ?_
    have hd : HasFDerivAt (fun y => mainCut inner C y • f y)
        (mainCut inner C x • fderiv ℝ f x + (fderiv ℝ (mainCut inner C) x).smulRight (f x)) x :=
      ((hχ.differentiable (by simp)) x).hasFDerivAt.smul
        ((hf.differentiable one_ne_zero) x).hasFDerivAt
    rw [hd.fderiv, mainRestrictField, hj, jetPull_scaled (scale_spec C x).2.2]
    simp
  · -- the part at a puncture
    have hT : DifferentiableOn ℂ (cornerInv (c : ℝ)) complexStrip := fun w hw =>
      (hasDerivAt_cornerInv hw).differentiableAt.differentiableWithinAt
    have hS : DifferentiableOn ℂ (cornerMap (c : ℝ)) complexStrip := fun z hz =>
      (hasDerivAt_cornerMap hz).differentiableAt.differentiableWithinAt
    set τ := holoMap (cornerInv (c : ℝ)) with hτ
    set L := holoMap (cornerMap (c : ℝ)) '' tsupport f with hL
    have hLc : IsCompact L := hK.image_of_continuousOn ((continuousOn_holoMap hS).mono hs)
    have hLs : L ⊆ openStrip := image_subset_iff.2 fun x hx =>
      mapsTo_holoMap mapsTo_cornerMap (hs hx)
    have hψ := contDiff_endCut (P := inner) (contDiff_profile _ _)
    classical
    set g : ℝ × ℝ → Fin d → ℂ :=
      fun y => if y ∈ openStrip then endCut inner y • f (τ y) else 0 with hg
    have hgoff : ∀ y ∉ L, g y = 0 := fun y hy => by
      by_cases hys : y ∈ openStrip
      · refine (if_pos hys).trans ?_
        rw [image_eq_zero_of_notMem_tsupport fun h => hy ⟨τ y, h, ?_⟩, smul_zero]
        rw [hτ, holoMap, holoMap, ContinuousLinearEquiv.symm_apply_apply,
          cornerMap_cornerInv (mem_interior_strip_iff.1 (interior_strip_eq_openStrip.symm ▸ hys)),
          ContinuousLinearEquiv.apply_symm_apply]
      · exact if_neg hys
    have hgts : tsupport g ⊆ L :=
      closure_minimal (fun y hy => by_contra fun h => hy (hgoff y h)) hLc.isClosed
    have hgd : ∀ y ∈ openStrip, HasFDerivAt g
        (endCut inner y • (fderiv ℝ f (τ y)).comp
            (planeMul (deriv (cornerInv (c : ℝ)) (Complex.equivRealProdCLM.symm y))) +
          (fderiv ℝ (endCut inner) y).smulRight (f (τ y))) y := fun y hy => by
      have hz := mem_interior_strip_iff.1 (interior_strip_eq_openStrip.symm ▸ hy)
      refine (((hψ.differentiable (by simp)) y).hasFDerivAt.smul
        (((hf.differentiable one_ne_zero) (τ y)).hasFDerivAt.comp y
          (hasFDerivAt_holoMap (hT.differentiableAt
            (isOpen_complexStrip.mem_nhds hz)).hasDerivAt))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_openStrip.mem_nhds hy] with q hq
      exact if_pos hq
    have hg1 : ContDiff ℝ 1 g := contDiff_iff_contDiffAt.2 fun y => by
      by_cases hy : y ∈ openStrip
      · have hz := mem_interior_strip_iff.1 (interior_strip_eq_openStrip.symm ▸ hy)
        have hτd : ContDiffAt ℝ 1 τ y :=
          Complex.equivRealProdCLM.contDiff.contDiffAt.comp y
            (((hT.analyticOnNhd isOpen_complexStrip _ hz).restrictScalars.contDiffAt).comp y
              Complex.equivRealProdCLM.symm.contDiff.contDiffAt)
        refine (((hψ.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt).smul
          (hf.contDiffAt.comp y hτd)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_openStrip.mem_nhds hy] with q hq
        exact if_pos hq
      · exact contDiffAt_const.congr_of_eventuallyEq
          (eventually_of_mem (hLc.isClosed.isOpen_compl.mem_nhds fun h => hy (hLs h)) hgoff)
    obtain ⟨η, hη⟩ := TR.exists_testSection (p := p) hp' hg1
      (HasCompactSupport.intro hLc hgoff) (hgts.trans hLs)
    suffices he : cornerRestrict hC c ξ = CR.jet η by
      rw [he]; exact η.2
    refine Lp.ext ?_
    refine (coeFn_cornerRestrict hC c ξ).trans (EventuallyEq.trans ?_ hη.symm)
    filter_upwards [(exists_isSubstitution_cornerRestrict (Fin d → ℂ) hC c).choose_spec.congr_ae
      hjm.coeFn_toLp, ae_restrict_mem_interior] with y hy hys
    have hyo : y ∈ openStrip := interior_strip_eq_openStrip ▸ hys
    have hgy : g y = endCut inner y • f (τ y) := if_pos hyo
    rw [(hgd y hyo).fderiv, hgy]
    by_cases hA : y ∈ endRegion
    · simp only [substitutionFun, indicator_of_mem hA] at hy
      refine hy.trans ?_
      set k := deriv (cornerInv (c : ℝ)) (Complex.equivRealProdCLM.symm y)
      have hlin : ∀ a b : ℝ, fderiv ℝ f (τ y) (a, b) =
          a • fderiv ℝ f (τ y) (1, 0) + b • fderiv ℝ f (τ y) (0, 1) := fun a b => by
        rw [← map_smul, ← map_smul, ← map_add]
        simp
      rw [cornerRestrictField, hj]
      simp only [← hτ]
      rw [jetPull_scaled (scale_spec C (τ y)).2.2]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, planeMul_apply, one_mul, zero_mul, sub_zero, zero_add,
        zero_sub, add_zero, k]
      rw [hlin (deriv (cornerInv (c : ℝ)) (Complex.equivRealProdCLM.symm y)).re
          (deriv (cornerInv (c : ℝ)) (Complex.equivRealProdCLM.symm y)).im,
        hlin (-(deriv (cornerInv (c : ℝ)) (Complex.equivRealProdCLM.symm y)).im)
          (deriv (cornerInv (c : ℝ)) (Complex.equivRealProdCLM.symm y)).re]
    · refine (?_ : _ = (0 : TR.Jet d)).trans ?_
      · rw [cornerRestrictField_eq_zero fun h => hA ⟨hys, h⟩]
        simp
      have h0 : ¬Real.exp (2 * π * y.2) < 1 / 12 := fun h => hA ⟨hys, h⟩
      have he : endCut inner =ᶠ[𝓝 y] fun _ => 0 :=
        endCut_eventually_eq_zero (a := 1 / 32) (b := 1 / 16) (by norm_num)
          (lt_of_lt_of_le (by norm_num) (not_lt.1 h0))
      simp [he.eq_of_nhds, he.fderiv_eq]
      rfl

end FloerAnalysis.Punctured
