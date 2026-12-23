/-
The Sobolev space of the punctured strip.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOperators

/-!
# The Sobolev space of the punctured strip

The sections of class `W^{1,p}` of the punctured strip with values in a fixed subspace on its
edges are those classes in `L^p` of the cylindrical measure whose restrictions to all charts are
such sections of the strip.  The extensions from the charts land in this space and recover every
element, so the space is a direct summand of finitely many copies of that of the strip: its
completeness and its embedding into the bounded functions are those of the strip.

## Main results

* `FloerAnalysis.Punctured.puncturedSpace`: the space.
* `FloerAnalysis.Punctured.mainExtend_mem`, `FloerAnalysis.Punctured.cornerExtend_mem`: the
  extensions land in it.
* `FloerAnalysis.Punctured.extend_restrict`: the extensions recover every class.
* `FloerAnalysis.Punctured.isClosed_puncturedSpace`, `FloerAnalysis.Punctured.exists_sup_bound`.
-/

open MeasureTheory Set Filter Topology HeegaardFloer
open scoped Real ContDiff ENNReal NNReal

noncomputable section

namespace FloerAnalysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The sum of two changes of variable with the same derivative. -/
theorem jetPull_add (h h' : ℝ) (L L' : ℝ × ℝ →L[ℝ] ℝ) (c : ℂ) :
    jetPull (V := V) h L c + jetPull h' L' c = jetPull (h + h') (L + L') c := by
  ext j <;> (simp [add_smul, add_mul]; try abel)

/-- The trivial change of variable is the identity. -/
theorem jetPull_one : jetPull (V := V) 1 0 1 = ContinuousLinearMap.id ℝ (V × V × V) := by
  ext j <;> simp

namespace Punctured

variable {C : Finset ℝ}

/-- A change of variable read on the open strip. -/
theorem eventually_holoMap_eq {T : ℂ → ℂ} {f g : ℂ → ℝ} (h : ∀ z ∈ complexStrip, f (T z) = g z)
    {x : ℝ × ℝ} (hx : x ∈ interior strip) :
    (fun y => f (Complex.equivRealProdCLM.symm (holoMap T y))) =ᶠ[𝓝 x]
      fun y => g (Complex.equivRealProdCLM.symm y) := by
  filter_upwards [isOpen_interior.mem_nhds hx] with y hy
  simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply]
  exact h _ (mem_interior_strip_iff.1 hy)

/-- The modulus at a puncture along its coordinate, in the plane. -/
theorem cornerSize_holoMap_cornerInv {c : ℝ} {y : ℝ × ℝ} (hy : y ∈ interior strip) :
    cornerSize c (Complex.equivRealProdCLM.symm (holoMap (cornerInv c) y)) =
      Real.exp (2 * π * y.2) := by
  rw [holoMap, ContinuousLinearEquiv.symm_apply_apply,
    cornerSize_cornerInv (mem_interior_strip_iff.1 hy)]
  simp [Complex.equivRealProdCLM_symm_apply]

/-- The height of the coordinate at a puncture, in the plane. -/
theorem exp_holoMap_cornerMap {c : ℝ} {x : ℝ × ℝ} (hx : x ∈ interior strip) :
    Real.exp (2 * π * (holoMap (cornerMap c) x).2) =
      cornerSize c (Complex.equivRealProdCLM.symm x) := by
  rw [← exp_im_cornerMap (mem_interior_strip_iff.1 hx)]
  rfl

/-- At a point near a puncture, the derivative of its coordinate undoes that of the inverse. -/
theorem deriv_cornerInv_holoMap_mul {c : ℝ} {x : ℝ × ℝ} (hx : x ∈ interior strip) :
    deriv (cornerInv c) (Complex.equivRealProdCLM.symm (holoMap (cornerMap c) x)) *
      cornerDeriv c (Complex.equivRealProdCLM.symm x) = 1 := by
  have hz := mem_interior_strip_iff.1 hx
  rw [holoMap, ContinuousLinearEquiv.symm_apply_apply,
    (hasDerivAt_cornerInv (c := c) (mapsTo_cornerMap hz)).deriv]
  have h := deriv_cornerInv_mul (c := c) (mapsTo_cornerMap (c := c) hz)
  rwa [cornerInv_cornerMap hz] at h

/-- The inverse coordinate returns to a point near a puncture. -/
theorem holoMap_cornerInv_cornerMap {c : ℝ} {x : ℝ × ℝ} (hx : x ∈ interior strip) :
    holoMap (cornerInv c) (holoMap (cornerMap c) x) = x := by
  simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply,
    cornerInv_cornerMap (mem_interior_strip_iff.1 hx), ContinuousLinearEquiv.apply_symm_apply]

/-- The identity in the plane. -/
theorem holoMap_id : holoMap id = id :=
  funext fun x => by simp [holoMap]

/-- The chain rule for a cutoff composed with a change of variable. -/
theorem hasFDerivAt_comp_holoMap {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {T : ℂ → ℂ} {c : ℂ}
    {x : ℝ × ℝ} (h : HasDerivAt T c (Complex.equivRealProdCLM.symm x)) :
    HasFDerivAt (fun y => f (holoMap T y))
      ((fderiv ℝ f (holoMap T x)).comp (planeMul c)) x :=
  ((hf.differentiable (by simp)) _).hasFDerivAt.comp x (hasFDerivAt_holoMap h)

variable [CompleteSpace V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Membership in the preimage of a subspace under a continuous linear map. -/
theorem mem_comap_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Submodule ℝ F} {f : E →L[ℝ] F} {x : E} :
    x ∈ S.comap f.toLinearMap ↔ f x ∈ S :=
  Iff.rfl

/-- The maps of class `W^{1,p}` of the strip with values in `R` on both edges. -/
abbrev chartSpace (R : Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (Lp (V × V × V) p (volume.restrict strip)) :=
  stripBoundarySpace (fun _ => R) (fun _ => R) p

/-- The sections of class `W^{1,p}` of the strip without the punctures `C`, with values in `R` on
the edges, as classes of scaled jets for the cylindrical measure. -/
def puncturedSpace (R : Submodule ℝ V) (hC : IsSpaced C) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℝ (Lp (V × V × V) p (puncturedMeasure C)) :=
  (chartSpace R p).comap
      (mainRestrict hC : Lp (V × V × V) p (puncturedMeasure C) →L[ℝ] _).toLinearMap ⊓
    ⨅ c : C, (chartSpace R p).comap
      (cornerRestrict hC c : Lp (V × V × V) p (puncturedMeasure C) →L[ℝ] _).toLinearMap

/-- Membership in the space of the punctured strip. -/
theorem mem_puncturedSpace {R : Submodule ℝ V} {hC : IsSpaced C}
    {ξ : Lp (V × V × V) p (puncturedMeasure C)} :
    ξ ∈ puncturedSpace R hC p ↔
      mainRestrict hC ξ ∈ chartSpace R p ∧ ∀ c : C, cornerRestrict hC c ξ ∈ chartSpace R p := by
  rw [puncturedSpace, Submodule.mem_inf, Submodule.mem_iInf, mem_comap_clm]
  simp only [mem_comap_clm]

variable {R : Submodule ℝ V}

/-- **Extension from the strip lands in the space.** -/
theorem mainExtend_mem (hC : IsSpaced C) {η : Lp (V × V × V) p (volume.restrict strip)}
    (hη : η ∈ chartSpace R p) :
    mainExtend C η ∈ puncturedSpace R hC p := by
  have hχ := contDiff_mainCut (P := inner) (contDiff_profile _ _) C
  have hθ := contDiff_mainCut (P := hole) (contDiff_profile _ _) C
  refine mem_puncturedSpace.2 ⟨?_, fun c => ?_⟩
  · refine mem_stripBoundarySpace_transfer hη (T := id) (S := id) differentiableOn_id
      differentiableOn_id (mapsTo_id _) (mapsTo_id _) (fun _ _ => rfl) (fun _ _ => rfl)
      (O := univ) isOpen_univ ?_ ?_ ?_ (hχ.mul hθ) (subset_univ _) ?_
    · rw [holoMap_id]; exact continuousOn_id
    · rw [holoMap_id]; exact fun x hx => hx.2
    · rw [holoMap_id]; exact fun x _ h => h
    filter_upwards [coeFn_mainRestrict hC (mainExtend C η), ae_restrict_mem_interior,
      (exists_isSubstitution_mainRestrict V hC).choose_spec.congr_ae (coeFn_mainExtend hC η)]
      with x hx hs hx'
    simp only [substitutionFun, id, indicator_of_mem (interior_subset hs)] at hx'
    rw [hx, hx', deriv_id]
    simp only [holoMap_id, id]
    rw [mainRestrictField, mainExtendField, ← ContinuousLinearMap.comp_apply,
      jetPull_comp_unscale (scale_spec C x).2.2,
      (((hχ.differentiable (by simp)) x).hasFDerivAt.fun_mul
        ((hθ.differentiable (by simp)) x).hasFDerivAt).fderiv]
    congr 1
    refine congrArg₂ (jetPull _) ?_ (one_mul _)
    refine ContinuousLinearMap.ext fun v => ?_
    simp
  · have hψ := contDiff_endCut (P := inner) (contDiff_profile _ _)
    have hg := contDiff_const (c := (1 : ℝ)).sub (contDiff_endCut (P := hole) (contDiff_profile _ _))
    refine mem_stripBoundarySpace_transfer hη (T := cornerInv c) (S := cornerMap c)
      (fun w hw => (hasDerivAt_cornerInv hw).differentiableAt.differentiableWithinAt)
      (fun z hz => (hasDerivAt_cornerMap hz).differentiableAt.differentiableWithinAt)
      mapsTo_cornerInv mapsTo_cornerMap cornerMap_cornerInv cornerInv_cornerMap
      (O := {y | Complex.exp (-(π * Complex.I * Complex.equivRealProdCLM.symm y)) ≠ 1})
      (isOpen_ne_fun (by fun_prop) continuous_const) ?_ ?_ ?_ (hψ.mul hg) ?_ ?_
    · exact Complex.equivRealProdCLM.continuous.comp_continuousOn (continuousOn_cornerInv.comp
        Complex.equivRealProdCLM.symm.continuous.continuousOn fun y hy =>
          ⟨by simpa [strip, Complex.equivRealProdCLM_symm_apply] using hy.2.1, hy.1⟩)
    · intro y hy
      refine ⟨(re_cornerInv (c := (c : ℝ)) (w := Complex.equivRealProdCLM.symm y) ?_).1, trivial⟩
      simpa [Complex.equivRealProdCLM_symm_apply] using hy.2.1
    · intro y hy h
      refine (re_cornerInv (c := (c : ℝ)) (w := Complex.equivRealProdCLM.symm y) ?_).2 ?_ <;>
        simpa [Complex.equivRealProdCLM_symm_apply] using (by first | exact hy.2.1 | exact h)
    · rintro y ⟨hy, -⟩ h1
      refine notMem_tsupport_iff_eventuallyEq.2 ?_ hy
      have hexp : Real.exp (2 * π * y.2) = 1 := by
        have := congrArg (fun q : ℂ => ‖q‖ ^ 2) h1
        simp only [Complex.norm_exp, norm_one, one_pow, ← Real.exp_nat_mul] at this
        rw [← this]
        simp [Complex.equivRealProdCLM_symm_apply]
        ring_nf
      filter_upwards [endCut_eventually_eq_zero (a := 1 / 32) (b := 1 / 16) (by norm_num)
        (show (1 / 16 : ℝ) < Real.exp (2 * π * y.2) by rw [hexp]; norm_num)] with z hz
      simp only [inner, hz, zero_mul, Pi.zero_apply]
    filter_upwards [coeFn_cornerRestrict hC c (mainExtend C η), ae_restrict_mem_interior,
      (exists_isSubstitution_cornerRestrict V hC c).choose_spec.congr_ae (coeFn_mainExtend hC η)]
      with y hy hs hy'
    rw [hy]
    have hT := hasDerivAt_cornerInv (c := (c : ℝ)) (mem_interior_strip_iff.1 hs)
    by_cases hA : y ∈ endRegion
    · simp only [substitutionFun, indicator_of_mem hA] at hy'
      rw [hy', cornerRestrictField, mainExtendField, ← ContinuousLinearMap.comp_apply,
        jetPull_comp_unscale (scale_spec C _).2.2, mul_one]
      have hev : (fun z => mainCut hole C (holoMap (cornerInv c) z)) =ᶠ[𝓝 y]
          fun z => 1 - endCut hole z := by
        filter_upwards [(isOpen_interior.inter (isOpen_lt (show Continuous fun z : ℝ × ℝ =>
          Real.exp (2 * π * z.2) by fun_prop) (continuous_const (y := (1 / 12 : ℝ))))).mem_nhds hA]
          with z hz
        have hsz := cornerSize_holoMap_cornerInv (c := (c : ℝ)) hz.1
        rw [mainCut, hC.sum_punctureCut (P := hole) (b := 1 / 64) (by norm_num)
          (fun t ht => profile_of_ge (by norm_num) ht) c.2 (hsz ▸ hz.2), punctureCut, hsz]
        rfl
      have hd := ((hasFDerivAt_comp_holoMap hθ hT).congr_of_eventuallyEq hev.symm).unique
        ((hg.differentiable (by simp)) y).hasFDerivAt
      rw [(((hψ.differentiable (by simp)) y).hasFDerivAt.fun_mul
        ((hg.differentiable (by simp)) y).hasFDerivAt).fderiv, hev.eq_of_nhds, hT.deriv]
      rw [← hd]
    · have h0 : ¬Real.exp (2 * π * y.2) < 1 / 12 := fun h => hA ⟨hs, h⟩
      rw [cornerRestrictField_eq_zero h0, zero_apply]
      have he : (fun z => endCut inner z * (1 - endCut hole z)) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [endCut_eventually_eq_zero (a := 1 / 32) (b := 1 / 16) (by norm_num)
          (lt_of_lt_of_le (by norm_num) (not_lt.1 h0))] with z hz
        simp only [inner, hz, zero_mul]
      rw [he.fderiv_eq, he.eq_of_nhds, fderiv_fun_const, Pi.zero_apply, jetPull_zero, zero_apply]

/-- **Extension from a puncture lands in the space.** -/
theorem cornerExtend_mem (hC : IsSpaced C) (d : C) {η : Lp (V × V × V) p (volume.restrict strip)}
    (hη : η ∈ chartSpace R p) :
    cornerExtend hC d η ∈ puncturedSpace R hC p := by
  have hθ := contDiff_punctureCut (P := outer) (contDiff_profile _ _) (d : ℝ)
  refine mem_puncturedSpace.2 ⟨?_, fun c => ?_⟩
  · have hχ := contDiff_mainCut (P := inner) (contDiff_profile _ _) C
    refine mem_stripBoundarySpace_transfer hη (T := cornerMap d) (S := cornerInv d)
      (fun z hz => (hasDerivAt_cornerMap hz).differentiableAt.differentiableWithinAt)
      (fun w hw => (hasDerivAt_cornerInv hw).differentiableAt.differentiableWithinAt)
      mapsTo_cornerMap mapsTo_cornerInv cornerInv_cornerMap cornerMap_cornerInv
      (O := {x | cornerSize d (Complex.equivRealProdCLM.symm x) ≠ 0})
      (isOpen_ne_fun (contDiff_cornerSize _).continuous continuous_const) ?_ ?_ ?_ (hχ.mul hθ)
      ?_ ?_
    · exact Complex.equivRealProdCLM.continuous.comp_continuousOn (continuousOn_cornerMap.comp
        Complex.equivRealProdCLM.symm.continuous.continuousOn fun y hy =>
          ⟨by simpa [strip, Complex.equivRealProdCLM_symm_apply] using hy.2.1, hy.1⟩)
    · intro y hy
      refine ⟨re_cornerMap_mem (c := (d : ℝ)) (z := Complex.equivRealProdCLM.symm y) ?_, trivial⟩
      simpa [Complex.equivRealProdCLM_symm_apply] using hy.2.1
    · intro y _ h
      refine re_cornerMap_eq_zero_or_one (c := (d : ℝ)) (z := Complex.equivRealProdCLM.symm y) ?_
      simpa [Complex.equivRealProdCLM_symm_apply] using h
    · rintro y ⟨hy, -⟩ h1
      refine notMem_tsupport_iff_eventuallyEq.2 ?_ hy
      filter_upwards [mainCut_eventually_eq_zero hC (a := 1 / 32) (b := 1 / 16) (by norm_num)
        (by norm_num) d.2 (show cornerSize d _ < 1 / 32 by rw [h1]; norm_num)] with z hz
      simp only [inner, hz, zero_mul, Pi.zero_apply]
    filter_upwards [coeFn_mainRestrict hC (cornerExtend hC d η), ae_restrict_mem_interior,
      (exists_isSubstitution_mainRestrict V hC).choose_spec.congr_ae
        (coeFn_cornerExtend hC d η)] with x hx hs hx'
    simp only [substitutionFun, id, indicator_of_mem (interior_subset hs)] at hx'
    rw [hx, hx', (hasDerivAt_cornerMap (mem_interior_strip_iff.1 hs)).deriv, mainRestrictField,
      cornerExtendField, ← ContinuousLinearMap.comp_apply,
      jetPull_comp_unscale (scale_spec C x).2.2,
      (((hχ.differentiable (by simp)) x).hasFDerivAt.fun_mul
        ((hθ.differentiable (by simp)) x).hasFDerivAt).fderiv]
    congr 1
    refine congrArg₂ (jetPull _) ?_ (one_mul _)
    refine ContinuousLinearMap.ext fun v => ?_
    simp
  · have hψ := contDiff_endCut (P := inner) (contDiff_profile _ _)
    by_cases hcd : c = d
    · subst hcd
      have hg := contDiff_endCut (P := outer) (contDiff_profile _ _)
      refine mem_stripBoundarySpace_transfer hη (T := id) (S := id) differentiableOn_id
        differentiableOn_id (mapsTo_id _) (mapsTo_id _) (fun _ _ => rfl) (fun _ _ => rfl)
        (O := univ) isOpen_univ ?_ ?_ ?_ (hψ.mul hg) (subset_univ _) ?_
      · rw [holoMap_id]; exact continuousOn_id
      · rw [holoMap_id]; exact fun x hx => hx.2
      · rw [holoMap_id]; exact fun x _ h => h
      filter_upwards [coeFn_cornerRestrict hC c (cornerExtend hC c η), ae_restrict_mem_interior,
        (exists_isSubstitution_cornerRestrict V hC c).choose_spec.congr_ae
          (coeFn_cornerExtend hC c η)] with y hy hs hy'
      rw [hy, deriv_id]
      simp only [holoMap_id, id]
      by_cases hA : y ∈ endRegion
      · have hT := hasDerivAt_cornerInv (c := (c : ℝ)) (mem_interior_strip_iff.1 hs)
        simp only [substitutionFun, indicator_of_mem hA] at hy'
        rw [hy']
        have hmapinv : holoMap (cornerMap (c : ℝ)) (holoMap (cornerInv c) y) = y := by
          simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply,
            cornerMap_cornerInv (mem_interior_strip_iff.1 hs),
            ContinuousLinearEquiv.apply_symm_apply]
        rw [hmapinv, cornerRestrictField, cornerExtendField, ← ContinuousLinearMap.comp_apply,
          jetPull_comp_unscale (scale_spec C _).2.2]
        have hev : (fun z => punctureCut outer c (holoMap (cornerInv c) z)) =ᶠ[𝓝 y]
            endCut outer := by
          filter_upwards [isOpen_interior.mem_nhds hs] with z hz
          rw [punctureCut, cornerSize_holoMap_cornerInv hz]
          rfl
        have hd := ((hasFDerivAt_comp_holoMap hθ hT).congr_of_eventuallyEq hev.symm).unique
          ((hg.differentiable (by simp)) y).hasFDerivAt
        have hinv := deriv_cornerInv_mul (c := (c : ℝ)) (mem_interior_strip_iff.1 hs)
        rw [(((hψ.differentiable (by simp)) y).hasFDerivAt.fun_mul
          ((hg.differentiable (by simp)) y).hasFDerivAt).fderiv, hev.eq_of_nhds, hT.deriv, ← hd]
        congr 1
        refine congrArg₂ (jetPull _) rfl ?_
        rw [holoMap, ContinuousLinearEquiv.symm_apply_apply, hinv]
      · have h0 : ¬Real.exp (2 * π * y.2) < 1 / 12 := fun h => hA ⟨hs, h⟩
        rw [cornerRestrictField_eq_zero h0, zero_apply]
        have he : (fun z => endCut inner z * endCut outer z) =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [endCut_eventually_eq_zero (a := 1 / 32) (b := 1 / 16) (by norm_num)
            (lt_of_lt_of_le (by norm_num) (not_lt.1 h0))] with z hz
          simp only [inner, hz, zero_mul]
        rw [he.fderiv_eq, he.eq_of_nhds, fderiv_fun_const, Pi.zero_apply, jetPull_zero,
          zero_apply]
    · have h0 : cornerRestrict hC c (cornerExtend hC d η) = 0 := by
        refine Lp.ext ?_
        filter_upwards [coeFn_cornerRestrict hC c (cornerExtend hC d η), ae_restrict_mem_interior,
          (exists_isSubstitution_cornerRestrict V hC c).choose_spec.congr_ae
            (coeFn_cornerExtend hC d η), Lp.coeFn_zero (V × V × V) p (volume.restrict strip)]
          with y hy hs hy' hz
        rw [hy, hz, Pi.zero_apply]
        by_cases hA : y ∈ endRegion
        · simp only [substitutionFun, indicator_of_mem hA] at hy'
          rw [hy', cornerExtendField_eq_zero, zero_apply, map_zero]
          exact not_lt.2 (hC.le_cornerSize c.2 d.2 (fun h => hcd (Subtype.ext h))
            ((cornerSize_holoMap_cornerInv hs).trans_lt hA.2))
        · rw [cornerRestrictField_eq_zero fun h => hA ⟨hs, h⟩, zero_apply]
      rw [h0]
      exact zero_mem _

omit [CompleteSpace V] in
/-- **The extensions recover every class.** -/
theorem extend_restrict (hC : IsSpaced C) (ξ : Lp (V × V × V) p (puncturedMeasure C)) :
    mainExtend C (mainRestrict hC ξ) + ∑ c : C, cornerExtend hC c (cornerRestrict hC c ξ) = ξ := by
  have hac : puncturedMeasure C ≪ volume.restrict strip := withDensity_absolutelyContinuous _ _
  have hχ := contDiff_mainCut (P := inner) (contDiff_profile _ _) C
  have hθ := contDiff_mainCut (P := hole) (contDiff_profile _ _) C
  refine Lp.ext ?_
  have hall : ∀ᵐ x ∂puncturedMeasure C, ∀ c : C,
      cornerExtend hC c (cornerRestrict hC c ξ) x =
        jetPull (punctureCut inner c x) (scale C x • fderiv ℝ (punctureCut inner c) x) 1 (ξ x) := by
    refine ae_all_iff.2 fun c => ?_
    filter_upwards [coeFn_cornerExtend hC c (cornerRestrict hC c ξ), ae_mem_interior C,
      (exists_isSubstitution_cornerExtend V hC c).choose_spec.choose_spec.congr_ae
        (coeFn_cornerRestrict hC c ξ)] with x hx hs hx'
    rw [hx]
    by_cases hA : x ∈ punctureRegion c
    · have hz := mem_interior_strip_iff.1 hs
      simp only [substitutionFun, indicator_of_mem hA] at hx'
      rw [hx']
      have hinvmap : holoMap (cornerInv (c : ℝ)) (holoMap (cornerMap c) x) = x := by
        simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply, cornerInv_cornerMap hz,
          ContinuousLinearEquiv.apply_symm_apply]
      rw [hinvmap, cornerExtendField, cornerRestrictField, hinvmap, ← ContinuousLinearMap.comp_apply,
        jetPull_scale_comp (scale_spec C x).2.2]
      have hθ' := contDiff_punctureCut (P := outer) (contDiff_profile _ _) (c : ℝ)
      have hψ := contDiff_endCut (P := inner) (contDiff_profile _ _)
      have hev : (fun z => punctureCut outer c z * endCut inner (holoMap (cornerMap c) z)) =ᶠ[𝓝 x]
          punctureCut inner c := by
        filter_upwards [isOpen_interior.mem_nhds hs] with z hz
        rw [endCut, exp_holoMap_cornerMap hz, punctureCut, punctureCut]
        by_cases h : (1 / 16 : ℝ) ≤ cornerSize c (Complex.equivRealProdCLM.symm z)
        · rw [inner, profile_of_ge (by norm_num) h, mul_zero]
        · rw [outer, profile_of_le (by norm_num) (by linarith), one_mul]
      have hκ := hasDerivAt_cornerMap (c := (c : ℝ)) hz
      have hd := (((hθ'.differentiable (by simp)) x).hasFDerivAt.fun_mul
        (hasFDerivAt_comp_holoMap hψ hκ)).congr_of_eventuallyEq hev.symm
      rw [hd.fderiv, ← hev.eq_of_nhds]
      congr 2
      rw [holoMap, ContinuousLinearEquiv.symm_apply_apply,
        (hasDerivAt_cornerInv (c := (c : ℝ)) (mapsTo_cornerMap hz)).deriv, mul_comm]
      have h := deriv_cornerInv_mul (c := (c : ℝ)) (w := cornerMap c (Complex.equivRealProdCLM.symm x))
        (mapsTo_cornerMap hz)
      rwa [cornerInv_cornerMap hz] at h
    · have h0 : ¬cornerSize c (Complex.equivRealProdCLM.symm x) < 1 / 12 := fun h => hA ⟨hs, h⟩
      have he := punctureCut_eventually_eq_zero (a := 1 / 32) (b := 1 / 16) (c := (c : ℝ))
        (by norm_num) (lt_of_lt_of_le (by norm_num) (not_lt.1 h0))
      rw [cornerExtendField_eq_zero h0, show inner = profile (1 / 32) (1 / 16) from rfl,
        he.fderiv_eq, he.eq_of_nhds, fderiv_fun_const, Pi.zero_apply, smul_zero, jetPull_zero,
        zero_apply, zero_apply]
  filter_upwards [Lp.coeFn_add (mainExtend C (mainRestrict hC ξ))
      (∑ c : C, cornerExtend hC c (cornerRestrict hC c ξ)),
    Lp.coeFn_finsetSum Finset.univ fun c : C => cornerExtend hC c (cornerRestrict hC c ξ),
    coeFn_mainExtend hC (mainRestrict hC ξ), hac.ae_le (coeFn_mainRestrict hC ξ), hall]
    with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, Pi.add_apply, h₂, Finset.sum_apply, h₃, h₄, Finset.sum_congr rfl fun c _ => h₅ c,
    mainExtendField, mainRestrictField, ← ContinuousLinearMap.comp_apply,
    jetPull_scale_comp (scale_spec C x).2.2, mul_one]
  have hev : (fun z => mainCut hole C z * mainCut inner C z) =ᶠ[𝓝 x] mainCut inner C := by
    refine Eventually.of_forall fun z => ?_
    by_cases h : mainCut inner C z = 0
    · simp [h]
    · have h1 : mainCut hole C z = 1 := by
        rw [mainCut, Finset.sum_eq_zero fun c hc => show punctureCut hole c z = 0 from
          profile_of_ge (by norm_num) (not_lt.1 fun hlt => h ((mainCut_eventually_eq_zero hC (a := 1 / 32) (b := 1 / 16)
            (by norm_num) (by norm_num) hc (hlt.trans (by norm_num))).eq_of_nhds)), sub_zero]
      simp [h1]
  have hd := (((hθ.differentiable (by simp)) x).hasFDerivAt.fun_mul
    ((hχ.differentiable (by simp)) x).hasFDerivAt).congr_of_eventuallyEq hev.symm
  have hsum : jetPull (V := V) (mainCut inner C x) (scale C x • fderiv ℝ (mainCut inner C) x) 1 +
      ∑ c : C, jetPull (punctureCut inner c x) (scale C x • fderiv ℝ (punctureCut inner c) x) 1 =
      ContinuousLinearMap.id ℝ (V × V × V) := by
    rw [← jetPull_one]
    have hind : ∀ s : Finset C, jetPull (V := V) (mainCut inner C x)
          (scale C x • fderiv ℝ (mainCut inner C) x) 1 +
        ∑ c ∈ s, jetPull (punctureCut inner c x)
          (scale C x • fderiv ℝ (punctureCut inner c) x) 1 =
        jetPull (mainCut inner C x + ∑ c ∈ s, punctureCut inner c x)
          (scale C x • (fderiv ℝ (mainCut inner C) x +
            ∑ c ∈ s, fderiv ℝ (punctureCut inner c) x)) 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, add_left_comm, ih, jetPull_add, Finset.sum_insert ha,
          Finset.sum_insert ha, smul_add, smul_add, smul_add]
        congr 1 <;> abel
    rw [hind]
    have hdm : HasFDerivAt (mainCut inner C) (-∑ c : C, fderiv ℝ (punctureCut inner c) x) x := by
      have h := HasFDerivAt.fun_sum (u := Finset.univ) fun (c : C) _ =>
        (((contDiff_punctureCut (P := inner) (contDiff_profile _ _) (c : ℝ)).differentiable
          (by simp)) x).hasFDerivAt
      have hm : mainCut inner C = fun y => 1 - ∑ c : C, punctureCut inner c y := funext fun y => by
        rw [mainCut, Finset.sum_coe_sort C fun c => punctureCut inner c y]
      rw [hm]
      exact h.const_sub 1
    rw [hdm.fderiv, neg_add_cancel, smul_zero, mainCut,
      Finset.sum_coe_sort C fun c => punctureCut inner c x, sub_add_cancel]
  have := congrArg (fun M => M (ξ x)) hsum
  simp only [add_apply, sum_apply, ContinuousLinearMap.id_apply] at this
  refine Eq.trans ?_ this
  congr 2
  refine congrArg₂ (fun a b => jetPull (V := V) a b 1) hev.eq_of_nhds ?_
  conv_rhs => rw [hd.fderiv]
  congr 1
  refine ContinuousLinearMap.ext fun v => ?_
  simp

/-- The space is closed when that of the strip is. -/
theorem isClosed_puncturedSpace (hC : IsSpaced C)
    (h : IsClosed (chartSpace R p :
      Set (Lp (V × V × V) p (volume.restrict strip)))) :
    IsClosed (puncturedSpace R hC p : Set (Lp (V × V × V) p (puncturedMeasure C))) := by
  simp only [puncturedSpace, Submodule.coe_inf, Submodule.coe_iInf]
  exact (h.preimage (ContinuousLinearMap.continuous _)).inter
    (isClosed_iInter fun c => h.preimage (ContinuousLinearMap.continuous _))

/-- Values of the space are bounded by the norm when those of the space of the strip are. -/
theorem exists_sup_bound (hC : IsSpaced C) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ ζ ∈ chartSpace R p,
      ∀ᵐ x ∂volume.restrict strip, ‖(ζ x).1‖ ≤ K * ‖ζ‖) :
    ∃ K' ≥ 0, ∀ ξ ∈ puncturedSpace R hC p,
      ∀ᵐ x ∂puncturedMeasure C, ‖(ξ x).1‖ ≤ K' * ‖ξ‖ := by
  have hac : puncturedMeasure C ≪ volume.restrict strip := withDensity_absolutelyContinuous _ _
  refine ⟨K * ((C.card + 1) * ‖(mainRestrict hC : Lp (V × V × V) p (puncturedMeasure C) →L[ℝ] _)‖ +
    ∑ c : C, ‖(cornerRestrict hC c : Lp (V × V × V) p (puncturedMeasure C) →L[ℝ] _)‖), ?_,
    fun ξ hξ => ?_⟩
  · positivity
  have hξ' := mem_puncturedSpace.1 hξ
  have hall : ∀ᵐ x ∂puncturedMeasure C, ∀ c : C,
      ‖(cornerExtend hC c (cornerRestrict hC c ξ) x).1‖ ≤
        K * ‖cornerRestrict hC c ξ‖ := by
    refine ae_all_iff.2 fun c => ?_
    set ζ := cornerRestrict hC c ξ
    set f : ℝ × ℝ → V × V × V := fun y => if ‖(ζ y).1‖ ≤ K * ‖ζ‖ then ζ y else 0
    filter_upwards [coeFn_cornerExtend hC c ζ, ae_mem_interior C,
      (exists_isSubstitution_cornerExtend V hC c).choose_spec.choose_spec.congr_ae
        (η := (ζ : ℝ × ℝ → V × V × V)) (η' := f)
        ((h _ (hξ'.2 c)).mono fun y hy => (if_pos hy).symm)] with x hx hs hx'
    rw [hx]
    by_cases hA : x ∈ punctureRegion c
    · simp only [substitutionFun, indicator_of_mem hA] at hx'
      rw [hx', cornerExtendField, jetPull_apply]
      have hb : ‖(f (holoMap (cornerMap (c : ℝ)) x)).1‖ ≤ K * ‖ζ‖ := by
        simp only [f]
        split_ifs with hy
        · exact hy
        · simpa using mul_nonneg hK (norm_nonneg ζ)
      rw [norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hb
      rw [Real.norm_eq_abs, abs_le]
      have hp := profile_mem_Icc (17 / 256) (9 / 128)
        (cornerSize c (Complex.equivRealProdCLM.symm x))
      exact ⟨le_trans (by norm_num) hp.1, hp.2⟩
    · rw [cornerExtendField_eq_zero fun h => hA ⟨hs, h⟩]
      simpa using mul_nonneg hK (norm_nonneg ζ)
  have he := extend_restrict hC ξ
  filter_upwards [Lp.coeFn_add (mainExtend C (mainRestrict hC ξ))
      (∑ c : C, cornerExtend hC c (cornerRestrict hC c ξ)),
    Lp.coeFn_finsetSum Finset.univ fun c : C => cornerExtend hC c (cornerRestrict hC c ξ),
    coeFn_mainExtend hC (mainRestrict hC ξ), hac.ae_le (h _ hξ'.1), hall]
    with x h₁ h₂ h₃ h₄ h₅
  rw [he] at h₁
  rw [h₁, Pi.add_apply, h₂, Finset.sum_apply, Prod.fst_add, Prod.fst_sum, h₃, mainExtendField,
    jetPull_apply]
  have hH : |mainCut hole C x| ≤ C.card + 1 := by
    have h0 : ∀ c ∈ C, punctureCut hole c x ∈ Icc (0 : ℝ) 1 := fun c _ => profile_mem_Icc _ _ _
    have h1 : ∑ c ∈ C, punctureCut hole c x ≤ C.card := by
      simpa using Finset.sum_le_card_nsmul C _ 1 fun c hc => (h0 c hc).2
    have h2 := Finset.sum_nonneg fun c hc => (h0 c hc).1
    rw [mainCut, abs_le]
    constructor <;> linarith
  refine (norm_add_le _ _).trans ?_
  calc ‖mainCut hole C x • (mainRestrict hC ξ x).1‖ +
        ‖∑ c : C, (cornerExtend hC c (cornerRestrict hC c ξ) x).1‖
      ≤ (C.card + 1) * (K * (‖(mainRestrict hC : Lp (V × V × V) p (puncturedMeasure C) →L[ℝ] _)‖ *
          ‖ξ‖)) + ∑ c : C, K * (‖(cornerRestrict hC c :
            Lp (V × V × V) p (puncturedMeasure C) →L[ℝ] _)‖ * ‖ξ‖) := by
        refine add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ =>
          (h₅ c).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hK)))
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hH (h₄.trans (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.le_opNorm _ _) hK)) (norm_nonneg _) (by positivity)
    _ = _ := by
        rw [mul_add, add_mul, Finset.mul_sum, add_mul, Finset.sum_mul]
        refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun c _ => by ring)

end Punctured

end FloerAnalysis
