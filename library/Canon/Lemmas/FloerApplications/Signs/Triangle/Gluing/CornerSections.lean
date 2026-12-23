/-
Sections of the strip read at the middle corner of the triangle, exactly in its coordinates.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gluing.CornerMaps
import Canon.Lemmas.FloerAnalysis.TRI.DiscPiece

/-!
# Sections read at the middle corner

A section of the strip that is seen before the time `-4` alone gives a section of the triangle
whose value at a point is its value at the coordinates of the point at the middle corner; a
section of the triangle gives one of the strip in the same way.  Both maps are bounded and are
composites of the changes to the coordinate at the puncture.

## Main definitions

* `FarFloer.Signs.earlyCut`: the fixed cut-off of early times.
* `FarFloer.Signs.earlyCornerZone`: the points early at the middle corner.
* `FarFloer.Signs.cornerScale`, `FarFloer.Signs.cornerBack`: the derivatives in scaled jets.
* `FarFloer.Signs.cornerExtension`, `FarFloer.Signs.cornerRestriction`: the two maps.

## Main results

* `FarFloer.Signs.coeFn_cornerExtension`, `FarFloer.Signs.coeFn_cornerRestriction`: their values.
* `FarFloer.Signs.rep_cornerExtension`, `FarFloer.Signs.rep_cornerRestriction`: up to the edges.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip)
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured
open FarFloer.ContactIndependence (triangleStrip halfPlanePoint cornerPoint cornerCoordinate
  cornerDerivative)
open Complex (equivRealProdCLM)
open scoped Real ENNReal NNReal ContDiff

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- One before the time `-3`, zero from the time `-2` on. -/
def earlyCut (t : ℝ) : ℝ :=
  Real.smoothTransition (-2 - t)

/-- The interior points early at the middle corner. -/
def earlyCornerZone : Set (ℝ × ℝ) :=
  {x | x ∈ interior strip ∧ (cornerCoordinate x).2 < -4}

/-- The derivative of the coordinates of the middle corner in scaled jets. -/
def cornerScale (x : ℝ × ℝ) : ℂ :=
  scale ({0} : Finset ℝ) x * (cornerDerivative (cornerCoordinate x))⁻¹

/-- The derivative of the change backwards in scaled jets. -/
def cornerBack (u : ℝ × ℝ) : ℂ :=
  cornerDerivative u * unscale ({0} : Finset ℝ) (cornerPoint u)

/-- The cut-off is smooth, and one and zero where it should be. -/
theorem earlyCut_spec :
    ContDiff ℝ ∞ earlyCut ∧ (∀ t, |earlyCut t| ≤ 1) ∧ (∀ t ≤ -3, earlyCut t = 1) ∧
      ∀ t, -2 ≤ t → earlyCut t = 0 :=
  ⟨Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id), fun t =>
    abs_le.2 ⟨(by linarith [Real.smoothTransition.nonneg (-2 - t)] :
      -1 ≤ Real.smoothTransition (-2 - t)), Real.smoothTransition.le_one _⟩,
    fun t ht => Real.smoothTransition.one_of_one_le (by linarith),
    fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith)⟩

/-- What holds almost everywhere on the strip holds at the images of almost all points under a
biholomorphism of the open strip. -/
theorem ae_holoMap_strip {T S : ℂ → ℂ} (hS : DifferentiableOn ℂ S complexStrip)
    (hTm : MapsTo T complexStrip complexStrip) (hST : LeftInvOn S T complexStrip)
    {P : ℝ × ℝ → Prop} (h : ∀ᵐ x ∂volume.restrict strip, P x) :
    ∀ᵐ x ∂volume.restrict strip, P (holoMap T x) :=
  (ae_comp_holoMap hS hTm hST (f := fun x => P x) (g := fun _ => True)
    (h.mono fun _ hx => eq_true hx)).mono fun _ hx => of_eq_true hx

/-- What holds almost everywhere on the strip holds so without the origin, and conversely. -/
theorem ae_zero_iff {P : ℝ × ℝ → Prop} :
    (∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), P x) ↔ ∀ᵐ x ∂volume.restrict strip, P x :=
  ⟨fun h => (restrict_strip_absolutelyContinuous _).ae_le h,
    fun h => (withDensity_absolutelyContinuous _ _).ae_le h⟩

/-- What holds almost everywhere on the strip holds at the coordinates at the middle corner of
almost all points of the triangle. -/
theorem ae_cornerCoordinate {P : ℝ × ℝ → Prop}
    (h : ∀ᵐ u ∂puncturedMeasure (∅ : Finset ℝ), P u) :
    ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), P (cornerCoordinate x) := by
  rw [← holoMap_cornerRead]
  exact ae_zero_iff.2 (ae_holoMap_strip (fun z hz =>
    (cornerWrite_spec.2.2 z hz).differentiableAt.differentiableWithinAt) cornerRead_spec.1
    cornerRead_spec.2.1 (ae_empty_iff.1 h))

/-- What holds almost everywhere on the triangle holds at almost all points given by their
coordinates at the middle corner. -/
theorem ae_cornerPoint {P : ℝ × ℝ → Prop}
    (h : ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), P x) :
    ∀ᵐ u ∂puncturedMeasure (∅ : Finset ℝ), P (cornerPoint u) := by
  rw [← holoMap_cornerWrite]
  exact ae_empty_iff.2 (ae_holoMap_strip (fun z hz =>
    (cornerRead_spec.2.2 z hz).differentiableAt.differentiableWithinAt) cornerWrite_spec.1
    cornerWrite_spec.2.1 (ae_zero_iff.1 h))

/-- Maps continuous on the part of the strip in an open set that agree almost everywhere there
agree there. -/
theorem eqOn_strip_of_ae {F : Type*} [TopologicalSpace F] [T2Space F] {f g : ℝ × ℝ → F}
    {N : Set (ℝ × ℝ)} (hN : IsOpen N) (hf : ContinuousOn f (strip ∩ N))
    (hg : ContinuousOn g (strip ∩ N)) (h : ∀ᵐ x ∂volume.restrict strip, x ∈ N → f x = g x) :
    EqOn f g (strip ∩ N) := by
  have hsub : interior strip ∩ N ⊆ strip ∩ N := inter_subset_inter_left _ interior_subset
  have hint : EqOn f g (interior strip ∩ N) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (isOpen_interior.inter hN) (hf.mono hsub)
      (hg.mono hsub)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (inter_subset_left.trans interior_subset) h,
      ae_restrict_mem (isOpen_interior.inter hN).measurableSet] with x h₁ hx using h₁ hx.2
  refine hint.of_subset_closure hf hg hsub ?_
  rw [inter_comm strip, inter_comm (interior strip)]
  exact (inter_subset_inter_right _ CR.closure_interior_strip.ge).trans hN.inter_closure

/-- Early in the coordinate at the puncture a point is close to it. -/
theorem exp_height_le {t : ℝ} (ht : t ≤ -1) : Real.exp (2 * π * t) ≤ 1 / 16 := by
  calc Real.exp (2 * π * t) ≤ Real.exp (-π + -π) :=
        Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    _ ≤ (1 / 4) * (1 / 4) := by
        rw [Real.exp_add]
        have h : Real.exp (-π) ≤ 1 / 4 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by norm_num) four_le_exp_pi
        exact mul_le_mul h h (Real.exp_pos _).le (by norm_num)
    _ = 1 / 16 := by norm_num

/-- Deep at the middle corner the coordinate at the puncture is early, the point is close to the
puncture, and the coordinates are those of the composite. -/
theorem earlyCornerZone_spec {x : ℝ × ℝ} (hx : x ∈ interior strip)
    (hq : (cornerCoordinate x).2 ≤ -1) :
    holoMap endWrite (cornerCoordinate x) = holoMap (cornerMap 0) x ∧
      holoMap endRead (holoMap (cornerMap 0) x) = cornerCoordinate x ∧
      (holoMap (cornerMap 0) x).2 ≤ (cornerCoordinate x).2 + 1 ∧
      cornerSize 0 (equivRealProdCLM.symm x) = Real.exp (2 * π * (holoMap (cornerMap 0) x).2) := by
  have h₁ : holoMap endWrite (cornerCoordinate x) = holoMap (cornerMap 0) x := by
    simp only [holoMap, endWrite, cornerWrite, ContinuousLinearEquiv.apply_symm_apply,
      cornerPoint_cornerCoordinate_interior hx]
  refine ⟨h₁, ?_, h₁ ▸ (endWrite_height (cornerCoordinate_interior hx).1 hq).2, ?_⟩
  · simp only [holoMap, endRead, ContinuousLinearEquiv.symm_apply_apply,
      cornerInv_cornerMap (mem_interior_strip_iff.1 hx), cornerRead,
      ContinuousLinearEquiv.apply_symm_apply]
  · rw [← exp_im_cornerMap (mem_interior_strip_iff.1 hx)]
    simp [holoMap, Complex.equivRealProdCLM_apply]

/-- **An early transfer.**  A biholomorphism of the open strip that is continuous up to the edges
at negative times, keeps them and has derivatives between `1/2` and `2` before the time `-1`
moves sections of the strip, cut off by the fixed cut-off. -/
theorem exists_earlyTransfer {T S : ℂ → ℂ} (hT : DifferentiableOn ℂ T complexStrip)
    (hS : DifferentiableOn ℂ S complexStrip) (hTm : MapsTo T complexStrip complexStrip)
    (hSm : MapsTo S complexStrip complexStrip) (hST : LeftInvOn S T complexStrip)
    (hTS : LeftInvOn T S complexStrip)
    (hTo : ContinuousOn (holoMap T) ({x : ℝ × ℝ | x.2 < 0} ∩ strip) ∧
      MapsTo (holoMap T) ({x : ℝ × ℝ | x.2 < 0} ∩ strip) strip ∧
      ∀ x ∈ {x : ℝ × ℝ | x.2 < 0} ∩ strip, x.1 = 0 ∨ x.1 = 1 →
        (holoMap T x).1 = 0 ∨ (holoMap T x).1 = 1)
    (hb : ∀ x ∈ interior strip, x.2 < -1 →
      1 / 2 ≤ ‖deriv T (equivRealProdCLM.symm x)‖ ∧ ‖deriv T (equivRealProdCLM.symm x)‖ ≤ 2) :
    ∃ M : chartSpace (CR.realSubspace d) p →L[ℝ] chartSpace (CR.realSubspace d) p,
      ∀ η, ∀ᵐ x ∂volume.restrict strip,
        (M η : Lp (TR.Jet d) p (volume.restrict strip)) x =
          jetPull (earlyCut x.2) (fderiv ℝ (fun y : ℝ × ℝ => earlyCut y.2) x)
            (deriv T (equivRealProdCLM.symm x))
            ((η : Lp (TR.Jet d) p (volume.restrict strip)) (holoMap T x)) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  obtain ⟨hc, hc1, -, hc0⟩ := earlyCut_spec
  set h : ℝ × ℝ → ℝ := fun y => earlyCut y.2
  have hh : ContDiff ℝ ∞ h := hc.comp contDiff_snd
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ t, |deriv earlyCut t| ≤ K := by
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-4 : ℝ)) (b := -1)).exists_bound_of_continuousOn
      (hc.continuous_deriv (by simp)).continuousOn
    refine ⟨max K 0, fun t => ?_⟩
    by_cases ht : t ∈ Icc (-4 : ℝ) (-1)
    · exact (hK t ht).trans (le_max_left _ _)
    refine le_of_eq_of_le ?_ (le_max_right K 0)
    rw [abs_eq_zero]
    rcases not_and_or.1 ht with h' | h'
    · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)) ?_, deriv_const]
      filter_upwards [Iio_mem_nhds (show t < -3 by linarith)] with s hs using
        earlyCut_spec.2.2.1 s hs.le
    · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) ?_, deriv_const]
      filter_upwards [Ioi_mem_nhds (show -2 < t by linarith)] with s hs using hc0 s hs.le
  set A : Set (ℝ × ℝ) := interior strip ∩ {x | x.2 < -1}
  have hA : MeasurableSet A :=
    (isOpen_interior.inter (isOpen_lt continuous_snd continuous_const)).measurableSet
  have hd : ∀ x ∈ interior strip,
      HasFDerivAt (holoMap T) (planeMul (deriv T (equivRealProdCLM.symm x))) x := fun x hx =>
    hasFDerivAt_holoMap ((hT _ (mem_interior_strip_iff.1 hx)).differentiableAt
      (isOpen_complexStrip.mem_nhds (mem_interior_strip_iff.1 hx))).hasDerivAt
  have hfield : ∀ x ∈ A, ‖jetPull (V := Fin d → ℂ) (h x) (fderiv ℝ h x)
      (deriv T (equivRealProdCLM.symm x))‖ ≤ 1 + 2 * (1 * 2) + |K| := fun x hx => by
    refine (norm_jetPull_le _ _ _).trans (add_le_add (add_le_add (hc1 _) ?_) ?_)
    · exact mul_le_mul_of_nonneg_left (mul_le_mul (hc1 _) (hb x hx.1 hx.2).2 (norm_nonneg _)
        zero_le_one) zero_le_two
    · rw [(hasFDerivAt_comp_snd (hc.differentiable (by simp)) x).fderiv, norm_smul,
        Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)).trans ((hK _).trans (le_abs_self K))
  have hs : IsSubstitution (volume.restrict strip) (volume.restrict strip) A (holoMap T)
      (fun x => jetPull (V := Fin d → ℂ) (h x) (fderiv ℝ h x)
        (deriv T (equivRealProdCLM.symm x))) (4 : ℝ≥0) (1 + 2 * (1 * 2) + |K|).toNNReal := by
    have hAS : (volume.restrict strip).restrict A = volume.restrict A :=
      Measure.restrict_restrict_of_subset fun x hx => interior_subset hx.1
    refine ⟨hA, ?_, ?_, ?_, ?_⟩
    · exact ContinuousOn.aemeasurable (fun x hx =>
        (hd x hx.1).continuousAt.continuousWithinAt) hA
    · rw [hAS]
      refine (map_restrict_le_smul_of_le_det (B := strip) hA
        (fun x hx => (hd x hx.1).hasFDerivWithinAt)
        (fun x hx y hy e => ?_) (fun x hx => ?_) (δ := 1 / 4) (by norm_num)
        fun x hx => ?_).trans (le_of_eq ?_)
      · have := congrArg (fun w => S (equivRealProdCLM.symm w)) e
        simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply,
          hST (mem_interior_strip_iff.1 hx.1), hST (mem_interior_strip_iff.1 hy.1)] at this
        exact equivRealProdCLM.symm.injective this
      · refine interior_subset (mem_interior_strip_iff.2 ?_)
        rw [holoMap, ContinuousLinearEquiv.symm_apply_apply]
        exact hTm (mem_interior_strip_iff.1 hx.1)
      · rw [det_planeMul, abs_of_nonneg (sq_nonneg _)]
        nlinarith [(hb x hx.1 hx.2).1]
      · rw [← ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
    · exact (stronglyMeasurable_jetPull hh.continuous.measurable
        (fun v => ((hh.continuous_fderiv (by simp)).clm_apply continuous_const).measurable)
        ((measurable_deriv T).comp
          equivRealProdCLM.symm.continuous.measurable)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hA] with x hx
      rw [← norm_toNNReal]
      exact Real.toNNReal_le_toNNReal (hfield x hx)
  have hval : ∀ η : chartSpace (CR.realSubspace d) p, ∀ᵐ x ∂volume.restrict strip,
      substitution hs (η : Lp (TR.Jet d) p (volume.restrict strip)) x =
        jetPull (h x) (fderiv ℝ h x) (deriv T (equivRealProdCLM.symm x))
          ((η : Lp (TR.Jet d) p (volume.restrict strip)) (holoMap T x)) := fun η => by
    filter_upwards [coeFn_substitution hs (η : Lp (TR.Jet d) p (volume.restrict strip)),
      ae_restrict_mem_interior] with x hx hi
    refine hx.trans ?_
    by_cases hxA : x ∈ A
    · exact indicator_of_mem hxA _
    have h2 : -2 < x.2 := by
      by_contra h'
      exact hxA ⟨hi, show x.2 < -1 by linarith [not_lt.1 h']⟩
    have he : h =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h2] with y hy using
        hc0 _ hy.le
    rw [substitutionFun, indicator_of_notMem hxA, he.fderiv_eq, he.eq_of_nhds,
      fderiv_fun_const, Pi.zero_apply, jetPull_zero, zero_apply]
  refine ⟨((substitution hs).comp (Submodule.subtypeL _)).codRestrict _ fun η => ?_,
    fun η => hval η⟩
  refine mem_stripBoundarySpace_transfer η.2 hT hS hTm hSm hST hTS
    (isOpen_lt continuous_snd continuous_const) hTo.1 hTo.2.1 hTo.2.2 hh (fun x hx => ?_) (hval η)
  have hsub : tsupport h ⊆ {y : ℝ × ℝ | y.2 ≤ -2} := closure_minimal
    (fun y hy => show y.2 ≤ -2 from not_lt.1 fun h' => hy (hc0 _ h'.le))
    (isClosed_le continuous_snd continuous_const)
  exact show x.2 < 0 by linarith [show x.2 ≤ -2 from hsub hx.1]

/-- Where the cut-off is one its jet is trivial. -/
theorem earlyCut_jet {x : ℝ × ℝ} (hx : x.2 < -3) :
    earlyCut x.2 = 1 ∧ fderiv ℝ (fun y : ℝ × ℝ => earlyCut y.2) x = 0 := by
  refine ⟨earlyCut_spec.2.2.1 _ hx.le, ?_⟩
  have he : (fun y : ℝ × ℝ => earlyCut y.2) =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hx] with y hy using
      earlyCut_spec.2.2.1 _ hy.le
  rw [he.fderiv_eq, fderiv_fun_const, Pi.zero_apply]

/-- Early at the corner the derivative of the change is that at the puncture times the quotient. -/
theorem cornerDeriv_cornerPoint {u : ℝ × ℝ} (hu : u ∈ interior strip) (ht : u.2 < 0) :
    cornerDeriv 0 (equivRealProdCLM.symm (cornerPoint u)) ≠ 0 ∧
      cornerRatio u ≠ 0 ∧
      cornerDerivative u =
        cornerRatio u * (cornerDeriv 0 (equivRealProdCLM.symm (cornerPoint u)))⁻¹ := by
  refine ⟨?_, div_ne_zero (Complex.exp_ne_zero _) (ContactIndependence.add_one_ne_zero ht),
    cornerDerivative_eq ht⟩
  rw [cornerDeriv, cornerExp_zero]
  exact div_ne_zero (Complex.exp_ne_zero _)
    (halfPlanePoint_interior_ne (cornerPoint_interior hu).1).2.2

/-- **Extension exists.** -/
theorem exists_cornerExtension :
    ∃ M : PuncturedSections d isSpaced_empty p →L[ℝ] PuncturedSections d isSpaced_zero p,
      ∀ η : PuncturedSections d isSpaced_empty p,
        (∀ᵐ u ∂puncturedMeasure (∅ : Finset ℝ), -4 ≤ u.2 →
          (η : Lp (TR.Jet d) p (puncturedMeasure (∅ : Finset ℝ))) u = 0) →
        ⇑(M η : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ)))
          =ᵐ[puncturedMeasure ({0} : Finset ℝ)] earlyCornerZone.indicator fun x =>
            jetPull 1 0 (cornerScale x)
              ((η : Lp (TR.Jet d) p (puncturedMeasure (∅ : Finset ℝ))) (cornerCoordinate x)) := by
  obtain ⟨hwm, hrm, hrw, hwr, hwd, hrd⟩ := endWrite_spec
  have hb : ∀ y ∈ interior strip, y.2 < -1 →
      1 / 2 ≤ ‖deriv endRead (equivRealProdCLM.symm y)‖ ∧
        ‖deriv endRead (equivRealProdCLM.symm y)‖ ≤ 2 := fun y hy ht => by
    obtain ⟨-, hl, -⟩ := endRead_height hy ht.le
    have hl' : (equivRealProdCLM (endRead (equivRealProdCLM.symm y))).2 ≤ -1 := hl.trans ht.le
    rw [(hasDerivAt_endRead (mem_interior_strip_iff.1 hy) (by linarith)).deriv, norm_inv]
    obtain ⟨n₁, n₂⟩ := norm_cornerRatio_le hl'
    exact ⟨(le_inv_comm₀ (by norm_num) (by linarith)).2 (n₂.trans (by norm_num)),
      (inv_le_comm₀ (by linarith) two_pos).2 (le_trans (by norm_num) n₁)⟩
  obtain ⟨M₁, hM₁⟩ := exists_earlyTransfer (d := d) (p := p) hrd hwd hrm hwm hwr hrw
    continuousOn_endRead hb
  set c₀ : ({0} : Finset ℝ) := ⟨0, Finset.mem_singleton_self 0⟩
  refine ⟨(((cornerExtend isSpaced_zero c₀).comp
    ((Submodule.subtypeL _).comp M₁)).codRestrict _
      fun η => cornerExtend_mem isSpaced_zero c₀ (M₁ η).2).comp mainPart, fun η hη => ?_⟩
  have hpull : ∀ {P : ℝ × ℝ → Prop}, (∀ᵐ y ∂volume.restrict strip, P y) →
      ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), P (holoMap (cornerMap 0) x) := fun {P} hP =>
    ae_zero_iff.2 (ae_holoMap_strip (fun z hz =>
      (hasDerivAt_cornerInv hz).differentiableAt.differentiableWithinAt) mapsTo_cornerMap
      cornerInv_cornerMap hP)
  filter_upwards [coeFn_cornerExtend isSpaced_zero c₀
      (M₁ (mainPart η) : Lp (TR.Jet d) p (volume.restrict strip)),
    hpull (hM₁ (mainPart η)),
    ae_cornerCoordinate (ae_empty_iff.2 (coeFn_mainPart_empty η)), ae_cornerCoordinate hη,
    Punctured.ae_mem_interior ({0} : Finset ℝ)] with x h₁ h₂ h₃ h₄ hx
  refine h₁.trans ?_
  have hy : holoMap endRead (holoMap (cornerMap 0) x) = cornerCoordinate x := by
    simp only [holoMap, endRead, ContinuousLinearEquiv.symm_apply_apply,
      cornerInv_cornerMap (mem_interior_strip_iff.1 hx), cornerRead,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [show ((c₀ : ℝ)) = 0 from rfl, h₂, hy, h₃]
  by_cases hq : (cornerCoordinate x).2 < -4
  swap
  · rw [h₄ (not_lt.1 hq), map_zero, map_zero,
      indicator_of_notMem fun h => hq h.2]
  obtain ⟨-, -, hle, hsize⟩ := earlyCornerZone_spec hx (by linarith)
  rw [indicator_of_mem (s := earlyCornerZone) ⟨hx, hq⟩]
  obtain ⟨e₀, e₁⟩ := earlyCut_jet (x := holoMap (cornerMap 0) x) (by linarith)
  have hsmall : cornerSize 0 (equivRealProdCLM.symm x) < 17 / 256 := by
    rw [hsize]
    exact (exp_height_le (by linarith)).trans_lt (by norm_num)
  have he : punctureCut outer 0 =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [(isOpen_lt (contDiff_cornerSize 0).continuous continuous_const).mem_nhds
      hsmall] with z hz
    exact profile_of_le (by norm_num) hz.le
  rw [e₀, e₁, cornerExtendField, he.fderiv_eq, he.eq_of_nhds, fderiv_fun_const, Pi.zero_apply,
    smul_zero, ← ContinuousLinearMap.comp_apply, jetPull_comp, mul_one,
    ContinuousLinearMap.zero_comp, smul_zero, zero_add]
  have hz := mem_interior_strip_iff.1 hx
  have hread : equivRealProdCLM (endRead
      (equivRealProdCLM.symm (holoMap (cornerMap 0) x))) = cornerCoordinate x := hy
  have hy' : equivRealProdCLM.symm (holoMap (cornerMap 0) x) ∈ complexStrip := by
    rw [holoMap, ContinuousLinearEquiv.symm_apply_apply]
    exact mapsTo_cornerMap hz
  rw [(hasDerivAt_endRead hy' (by rw [hread]; linarith)).deriv, hread]
  obtain ⟨hne, -, heq⟩ := cornerDeriv_cornerPoint (cornerCoordinate_interior hx).1
    (show (cornerCoordinate x).2 < 0 by linarith)
  rw [cornerPoint_cornerCoordinate_interior hx] at hne heq
  congr 2
  rw [cornerScale, heq, mul_inv, inv_inv]
  ring

/-- A section of the strip seen early, read at the middle corner. -/
def cornerExtension (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    PuncturedSections d isSpaced_empty p →L[ℝ] PuncturedSections d isSpaced_zero p :=
  exists_cornerExtension.choose

/-- **The values of an extended section.** -/
theorem coeFn_cornerExtension {η : PuncturedSections d isSpaced_empty p}
    (hη : ∀ᵐ u ∂puncturedMeasure (∅ : Finset ℝ), -4 ≤ u.2 →
      (η : Lp (TR.Jet d) p (puncturedMeasure (∅ : Finset ℝ))) u = 0) :
    ⇑(cornerExtension d p η : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ)))
      =ᵐ[puncturedMeasure ({0} : Finset ℝ)] earlyCornerZone.indicator fun x =>
        jetPull 1 0 (cornerScale x)
          ((η : Lp (TR.Jet d) p (puncturedMeasure (∅ : Finset ℝ))) (cornerCoordinate x)) :=
  exists_cornerExtension.choose_spec η hη

/-- **Restriction exists.** -/
theorem exists_cornerRestriction :
    ∃ M : PuncturedSections d isSpaced_zero p →L[ℝ] PuncturedSections d isSpaced_empty p,
      ∀ w : PuncturedSections d isSpaced_zero p, ∀ᵐ u ∂puncturedMeasure (∅ : Finset ℝ),
        u.2 < -4 → (M w : Lp (TR.Jet d) p (puncturedMeasure (∅ : Finset ℝ))) u =
          jetPull 1 0 (cornerBack u)
            ((w : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) (cornerPoint u)) := by
  obtain ⟨hwm, hrm, hrw, hwr, hwd, hrd⟩ := endWrite_spec
  have hder : ∀ u ∈ interior strip, u.2 < 0 →
      deriv endWrite (equivRealProdCLM.symm u) = cornerRatio u := fun u hu ht => by
    have h := hasDerivAt_endWrite (mem_interior_strip_iff.1 hu)
      (by rw [ContinuousLinearEquiv.apply_symm_apply]; exact ht)
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.deriv
  obtain ⟨M₁, hM₁⟩ := exists_earlyTransfer (d := d) (p := p) hwd hrd hwm hrm hrw hwr
    continuousOn_endWrite fun u hu ht => by
      rw [hder u hu (by linarith)]
      exact norm_cornerRatio_le ht.le
  set c₀ : ({0} : Finset ℝ) := ⟨0, Finset.mem_singleton_self 0⟩
  refine ⟨ofStrip.comp (M₁.comp (cornerPart c₀)), fun w => ?_⟩
  have hpull : ∀ {P : ℝ × ℝ → Prop}, (∀ᵐ y ∂volume.restrict strip, P y) →
      ∀ᵐ u ∂volume.restrict strip, P (holoMap endWrite u) := fun {P} hP =>
    ae_holoMap_strip hrd hwm hrw hP
  filter_upwards [ae_empty_iff.2 (coeFn_ofStrip (M₁ (cornerPart c₀ w))),
    ae_empty_iff.2 (hM₁ (cornerPart c₀ w)),
    ae_empty_iff.2 (hpull (coeFn_cornerRestrict isSpaced_zero c₀
      (w : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))))),
    Punctured.ae_mem_interior (∅ : Finset ℝ)] with u h₁ h₂ h₃ hu ht
  refine h₁.trans ?_
  rw [h₂, hder u hu (by linarith)]
  refine (congrArg _ h₃).trans ?_
  obtain ⟨e₀, e₁⟩ := earlyCut_jet (x := u) (by linarith)
  have hy := (endWrite_height hu (by linarith)).2
  have hsmall : Real.exp (2 * π * (holoMap endWrite u).2) < 1 / 32 := by
    calc Real.exp (2 * π * (holoMap endWrite u).2)
        ≤ Real.exp (2 * π * (-1) + 2 * π * (-1)) :=
          Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
      _ ≤ 1 / 16 * (1 / 16) := by
          rw [Real.exp_add]
          exact mul_le_mul (exp_height_le le_rfl) (exp_height_le le_rfl) (Real.exp_pos _).le
            (by norm_num)
      _ < 1 / 32 := by norm_num
  have he : endCut inner =ᶠ[𝓝 (holoMap endWrite u)] fun _ => 1 := by
    filter_upwards [(isOpen_lt (show Continuous fun z : ℝ × ℝ => Real.exp (2 * π * z.2) by
      fun_prop) continuous_const).mem_nhds hsmall] with z hz
    exact profile_of_le (by norm_num) hz.le
  have hz := (cornerPoint_interior hu).1
  have hp : holoMap (cornerInv (c₀ : ℝ)) (holoMap endWrite u) = cornerPoint u := by
    have h := mem_interior_strip_iff.1 hz
    simp only [holoMap, endWrite, cornerWrite, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.apply_symm_apply, c₀]
    rw [cornerInv_cornerMap h, ContinuousLinearEquiv.apply_symm_apply]
  rw [e₀, e₁, cornerRestrictField, he.fderiv_eq, he.eq_of_nhds, fderiv_fun_const, Pi.zero_apply,
    hp, ← ContinuousLinearMap.comp_apply, jetPull_comp, mul_one, ContinuousLinearMap.zero_comp,
    smul_zero, zero_add]
  congr 2
  have hz' := mem_interior_strip_iff.1 hz
  rw [show equivRealProdCLM.symm (holoMap endWrite u) =
    cornerMap 0 (equivRealProdCLM.symm (cornerPoint u)) by
      simp only [holoMap, endWrite, cornerWrite, ContinuousLinearEquiv.symm_apply_apply,
        ContinuousLinearEquiv.apply_symm_apply],
    (hasDerivAt_cornerInv (c := (c₀ : ℝ)) (mapsTo_cornerMap hz')).deriv]
  have hmul := deriv_cornerInv_mul (c := (0 : ℝ)) (mapsTo_cornerMap (c := 0) hz')
  rw [cornerInv_cornerMap hz'] at hmul
  obtain ⟨hne, -, heq⟩ := cornerDeriv_cornerPoint hu (by linarith)
  rw [eq_inv_of_mul_eq_one_left hmul, cornerBack, heq]
  ring

/-- A section of the triangle read in the coordinates of the middle corner. -/
def cornerRestriction (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    PuncturedSections d isSpaced_zero p →L[ℝ] PuncturedSections d isSpaced_empty p :=
  exists_cornerRestriction.choose

/-- **The values of a restricted section.** -/
theorem coeFn_cornerRestriction (w : PuncturedSections d isSpaced_zero p) :
    ∀ᵐ u ∂puncturedMeasure (∅ : Finset ℝ), u.2 < -4 →
      (cornerRestriction d p w : Lp (TR.Jet d) p (puncturedMeasure (∅ : Finset ℝ))) u =
        jetPull 1 0 (cornerBack u)
          ((w : Lp (TR.Jet d) p (puncturedMeasure ({0} : Finset ℝ))) (cornerPoint u)) :=
  exists_cornerRestriction.choose_spec w

/-- Early points of the closed strip give points of the triangle. -/
theorem cornerPoint_mem_puncturedStrip {u : ℝ × ℝ} (hu : u ∈ strip) (ht : u.2 < 0) :
    cornerPoint u ∈ puncturedStrip ({0} : Finset ℝ) := by
  rw [puncturedStrip_zero]
  exact (cornerPoint_mem hu ht).1

/-- **The representative of a restricted section.** -/
theorem rep_cornerRestriction (w : PuncturedSections d isSpaced_zero p) {u : ℝ × ℝ}
    (hu : u ∈ strip) (ht : u.2 < -4) :
    rep (cornerRestriction d p w) u = rep w (cornerPoint u) := by
  refine eqOn_strip_of_ae (f := rep (cornerRestriction d p w))
    (g := fun y => rep w (cornerPoint y)) (isOpen_lt continuous_snd continuous_const)
    ((continuousOn_rep _).mono fun y hy => ⟨hy.1, by simp⟩) ?_ ?_
    (show u ∈ strip ∩ {y | y.2 < -4} from ⟨hu, ht⟩)
  · exact (continuousOn_rep w).comp (contDiffOn_cornerPoint.continuousOn.mono fun y hy =>
      show y.2 < 0 by linarith [show y.2 < -4 from hy.2])
      fun y hy => cornerPoint_mem_puncturedStrip hy.1 (by linarith [show y.2 < -4 from hy.2])
  · refine ae_empty_iff.1 ?_
    filter_upwards [rep_ae_eq (cornerRestriction d p w), ae_cornerPoint (rep_ae_eq w),
      coeFn_cornerRestriction w] with y h₁ h₂ h₃ hy
    rw [← h₁, h₃ hy, jetPull_apply, one_smul, h₂]

/-- **The representative of an extended section** deep at the corner. -/
theorem rep_cornerExtension {η : PuncturedSections d isSpaced_empty p}
    (hη : ∀ᵐ u ∂puncturedMeasure (∅ : Finset ℝ), -4 ≤ u.2 →
      (η : Lp (TR.Jet d) p (puncturedMeasure (∅ : Finset ℝ))) u = 0) {u : ℝ × ℝ}
    (hu : u ∈ strip) (ht : u.2 < -4) :
    rep (cornerExtension d p η) (cornerPoint u) = rep η u := by
  refine eqOn_strip_of_ae (f := fun y => rep (cornerExtension d p η) (cornerPoint y))
    (isOpen_lt continuous_snd continuous_const) ?_
    ((continuousOn_rep _).mono fun y hy => ⟨hy.1, by simp⟩) ?_
    (show u ∈ strip ∩ {y | y.2 < -4} from ⟨hu, ht⟩)
  · exact (continuousOn_rep _).comp (contDiffOn_cornerPoint.continuousOn.mono fun y hy =>
      show y.2 < 0 by linarith [show y.2 < -4 from hy.2])
      fun y hy => cornerPoint_mem_puncturedStrip hy.1 (by linarith [show y.2 < -4 from hy.2])
  · refine ae_empty_iff.1 ?_
    filter_upwards [rep_ae_eq η, ae_cornerPoint (rep_ae_eq (cornerExtension d p η)),
      ae_cornerPoint (coeFn_cornerExtension hη), Punctured.ae_mem_interior (∅ : Finset ℝ)]
      with y h₁ h₂ h₃ hy hy4
    have e := cornerCoordinate_cornerPoint_interior hy
    rw [← h₁, ← h₂, h₃, indicator_of_mem (s := earlyCornerZone)
      ⟨(cornerPoint_interior hy).1, by rw [e]; exact hy4⟩, jetPull_apply, one_smul, e]

/-- **An extended section vanishes away from the corner**: at the points whose size at the
puncture exceeds that of the latest times where the section is seen. -/
theorem rep_cornerExtension_eq_zero {η : PuncturedSections d isSpaced_empty p} {a : ℝ}
    (ha : a ≤ -4) (hη : ∀ᵐ u ∂puncturedMeasure (∅ : Finset ℝ), a ≤ u.2 →
      (η : Lp (TR.Jet d) p (puncturedMeasure (∅ : Finset ℝ))) u = 0) {x : ℝ × ℝ}
    (hx : x ∈ strip)
    (hs : Real.exp (2 * π * (a + 1)) < cornerSize 0 (equivRealProdCLM.symm x)) :
    rep (cornerExtension d p η) x = 0 := by
  set N := {z : ℝ × ℝ | Real.exp (2 * π * (a + 1)) < cornerSize 0 (equivRealProdCLM.symm z)}
  refine eqOn_strip_of_ae (N := N) (g := fun _ => 0)
    (isOpen_lt continuous_const (contDiff_cornerSize 0).continuous)
    ((continuousOn_rep _).mono fun z hz => ⟨hz.1, fun c hc => ?_⟩) continuousOn_const ?_ ⟨hx, hs⟩
  · obtain rfl := Finset.mem_singleton.1 hc
    exact (lt_trans (Real.exp_pos _) hz.2).ne'
  refine ae_zero_iff.1 ?_
  filter_upwards [rep_ae_eq (cornerExtension d p η),
    coeFn_cornerExtension (hη.mono fun u hu h4 => hu (ha.trans h4)), ae_cornerCoordinate hη,
    Punctured.ae_mem_interior ({0} : Finset ℝ)] with z h₁ h₂ h₃ hz hzN
  rw [← h₁, h₂]
  by_cases hq : z ∈ earlyCornerZone
  swap
  · simp [hq]
  obtain ⟨-, -, hle, hsize⟩ := earlyCornerZone_spec hz (by linarith [hq.2])
  have hgt : a ≤ (cornerCoordinate z).2 := by
    by_contra h
    have : Real.exp (2 * π * (holoMap (cornerMap 0) z).2) ≤ Real.exp (2 * π * (a + 1)) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    have hzN' : Real.exp (2 * π * (a + 1)) < cornerSize 0 (equivRealProdCLM.symm z) := hzN
    linarith
  simp [indicator_of_mem hq, h₃ hgt]

end FarFloer.Signs
