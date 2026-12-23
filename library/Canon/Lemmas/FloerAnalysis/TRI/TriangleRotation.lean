/-
The automorphism of order three of the strip with one puncture, on scaled jets.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedRep

/-!
# The turn of the punctured strip

The coordinate at the puncture `0` is an automorphism of the open strip of order three, which
permutes the puncture and the two ends.  It changes the cylindrical measure and scale by bounded
factors, so it acts on scaled jets as a continuous linear equivalence.  This preserves the space
of sections, and the representative of a turned section is the turned representative.

## Main results

* `FloerAnalysis.cornerMap_cornerMap`: applied twice the coordinate is its inverse.
* `FloerAnalysis.Punctured.turnFactor`: the derivative of the turn in scaled jets.
* `FloerAnalysis.Punctured.turn`: the operator, with `turn_turn_turn` and `coeFn_turn`.
* `FloerAnalysis.Punctured.turn_mem`, `FloerAnalysis.Punctured.turnSections`,
  `FloerAnalysis.Punctured.rep_turnSections`: the action on sections.
-/

open MeasureTheory Set Filter Topology HeegaardFloer
open scoped Real ContDiff ENNReal NNReal

noncomputable section

namespace FloerAnalysis

/-- The height exponential of the coordinate at the puncture `0`. -/
theorem exp_neg_cornerMap {z : ℂ} (hz : z ∈ complexStrip) :
    Complex.exp (-(π * Complex.I * cornerMap 0 z)) = 1 - cornerExp 0 z := by
  have h := cornerExp_cornerInv (c := 0) (exp_neg_ne_one (mapsTo_cornerMap (c := 0) hz))
  rw [cornerInv_cornerMap hz] at h
  linear_combination h

/-- The exponential of a turned point. -/
theorem cornerExp_cornerMap {z : ℂ} (hz : z ∈ complexStrip) :
    cornerExp 0 (cornerMap 0 z) = (1 - cornerExp 0 z)⁻¹ := by
  rw [← exp_neg_cornerMap hz, Complex.exp_neg, inv_inv, cornerExp]
  simp

/-- **The coordinate at the puncture has order three.** -/
theorem cornerMap_cornerMap {z : ℂ} (hz : z ∈ complexStrip) :
    cornerMap 0 (cornerMap 0 z) = cornerInv 0 z := by
  have h1 := mapsTo_cornerMap (c := 0) hz
  set q := cornerExp 0 z with hq
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hq1 : 1 - q ≠ 0 := by
    rw [← exp_neg_cornerMap hz]
    exact Complex.exp_ne_zero _
  have e : Complex.exp (-(π * Complex.I * z)) = q⁻¹ := by
    rw [hq, cornerExp, Complex.exp_neg]
    simp
  have key : cornerExp 0 (cornerMap 0 (cornerMap 0 z)) = cornerExp 0 (cornerInv 0 z) := by
    rw [cornerExp_cornerMap h1, cornerExp_cornerMap hz, ← hq,
      cornerExp_cornerInv (exp_neg_ne_one hz), e]
    have : (1 - (1 - q)⁻¹) = -q / (1 - q) := by field_simp; ring
    rw [this, inv_div]
    field_simp
    ring
  have him : ∀ w ∈ complexStrip, (π * Complex.I * (w - (0 : ℝ) * Complex.I)).im ∈
      Ioc (-π) π := fun w hw => by
    simp
    exact ⟨by nlinarith [Real.pi_pos, hw.1], by nlinarith [Real.pi_pos, hw.2]⟩
  have h2 := congrArg Complex.log key
  have ha := him _ (mapsTo_cornerMap (c := 0) h1)
  have hb := him _ (mapsTo_cornerInv (c := 0) hz)
  rw [cornerExp, cornerExp, Complex.log_exp ha.1 ha.2, Complex.log_exp hb.1 hb.2] at h2
  have hπ : (π : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
  simpa using mul_left_cancel₀ hπ h2

/-- The derivative of the coordinate applied twice. -/
theorem cornerDeriv_cornerMap_mul {z : ℂ} (hz : z ∈ complexStrip) :
    cornerDeriv 0 (cornerMap 0 z) * cornerDeriv 0 z =
      Complex.exp (-(π * Complex.I * z)) / (1 - Complex.exp (-(π * Complex.I * z))) := by
  refine ((hasDerivAt_cornerMap (c := 0) (mapsTo_cornerMap hz)).comp z
    (hasDerivAt_cornerMap hz)).unique
      ((hasDerivAt_cornerInv (c := 0) hz).congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_complexStrip.mem_nhds hz] with w hw
  exact cornerMap_cornerMap hw

/-- Over three turns the derivatives multiply to one. -/
theorem cornerDeriv_cornerInv_mul {z : ℂ} (hz : z ∈ complexStrip) :
    cornerDeriv 0 (cornerInv 0 z) * (cornerDeriv 0 (cornerMap 0 z) * cornerDeriv 0 z) = 1 := by
  rw [cornerDeriv_cornerMap_mul hz, mul_comm]
  exact deriv_cornerInv_mul hz

namespace Punctured

/-- The strip with one puncture is spaced. -/
theorem isSpaced_singleton : IsSpaced ({0} : Finset ℝ) := fun _ ha _ hb h =>
  absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) h

/-- The weight with one puncture. -/
theorem puncturedDensity_singleton (x : ℝ × ℝ) :
    puncturedDensity {0} x =
      1 + ‖cornerDeriv 0 (Complex.equivRealProdCLM.symm x)‖ ^ 2 := by
  simp [puncturedDensity]

/-- The weights at a point of the open strip and at its turn, compared. -/
theorem density_turn_le {x : ℝ × ℝ} (hx : x ∈ interior strip) :
    puncturedDensity {0} x ≤ 3 * (puncturedDensity {0} (holoMap (cornerMap 0) x) *
        ‖cornerDeriv 0 (Complex.equivRealProdCLM.symm x)‖ ^ 2) ∧
      puncturedDensity {0} (holoMap (cornerMap 0) x) *
          ‖cornerDeriv 0 (Complex.equivRealProdCLM.symm x)‖ ^ 2 ≤
        3 * puncturedDensity {0} x := by
  have hz := mem_interior_strip_iff.1 hx
  rw [puncturedDensity_singleton, puncturedDensity_singleton, holoMap,
    ContinuousLinearEquiv.symm_apply_apply]
  set z := Complex.equivRealProdCLM.symm x
  set q := cornerExp 0 z with hq
  have hq1 : 1 - q ≠ 0 := by
    rw [← exp_neg_cornerMap hz]
    exact Complex.exp_ne_zero _
  have hm : 0 < ‖1 - q‖ := norm_pos_iff.2 hq1
  have e : Complex.exp (-(π * Complex.I * z)) = q⁻¹ := by
    rw [hq, cornerExp, Complex.exp_neg]
    simp
  have hn : 0 < ‖q‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
  have h2 : ‖cornerDeriv 0 (cornerMap 0 z)‖ * ‖cornerDeriv 0 z‖ = 1 / ‖1 - q‖ := by
    rw [← norm_mul, cornerDeriv_cornerMap_mul hz, e, norm_div, norm_inv]
    have : (1 : ℂ) - q⁻¹ = -(1 - q) / q := by
      field_simp [norm_pos_iff.1 hn]
      ring
    rw [this, norm_div, norm_neg]
    field_simp
  have h1 : ‖cornerDeriv 0 z‖ = ‖q‖ / ‖1 - q‖ := by rw [cornerDeriv, norm_div]
  have h3 : (1 + ‖cornerDeriv 0 (cornerMap 0 z)‖ ^ 2) * ‖cornerDeriv 0 z‖ ^ 2 =
      (‖q‖ ^ 2 + 1) / ‖1 - q‖ ^ 2 := by
    rw [add_mul, one_mul, ← mul_pow, h2, h1]
    field_simp
  have h4 : 1 + (‖q‖ / ‖1 - q‖) ^ 2 = (‖1 - q‖ ^ 2 + ‖q‖ ^ 2) / ‖1 - q‖ ^ 2 := by
    field_simp
  have t1 : ‖1 - q‖ ≤ 1 + ‖q‖ := (norm_sub_le _ _).trans_eq (by rw [norm_one])
  have t2 : 1 ≤ ‖1 - q‖ + ‖q‖ := by
    simpa using norm_add_le (1 - q) q
  rw [h3, h1, h4]
  constructor
  · rw [← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith [sq_nonneg (‖q‖ - 1), norm_nonneg q]
  · rw [← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
    nlinarith [sq_nonneg (‖1 - q‖ - ‖q‖), norm_nonneg q]

/-- A biholomorphism of the open strip that changes the weight by at most `M` carries the
punctured measure to at most `M` times itself. -/
theorem map_holoMap_le {C : Finset ℝ} {T T' S : ℂ → ℂ}
    (hT : ∀ z ∈ complexStrip, HasDerivAt T (T' z) z) (hTm : MapsTo T complexStrip complexStrip)
    (hST : LeftInvOn S T complexStrip) {M : ℝ≥0}
    (hw : ∀ x ∈ interior strip, puncturedDensity C x ≤ M * (puncturedDensity C (holoMap T x) *
      ‖T' (Complex.equivRealProdCLM.symm x)‖ ^ 2)) :
    Measure.map (holoMap T) ((puncturedMeasure C).restrict (interior strip)) ≤
      (M : ℝ≥0∞) • puncturedMeasure C := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hd : ∀ x ∈ interior strip, HasFDerivAt (holoMap T)
      (planeMul (T' (Complex.equivRealProdCLM.symm x))) x := fun x hx =>
    hasFDerivAt_holoMap (hT _ (mem_interior_strip_iff.1 hx))
  have hm : AEMeasurable (holoMap T) ((puncturedMeasure C).restrict (interior strip)) :=
    ContinuousOn.aemeasurable (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      isOpen_interior.measurableSet
  have hi : InjOn (holoMap T) (interior strip) := fun x hx x' hx' he => by
    have := congrArg (fun w => S (Complex.equivRealProdCLM.symm w)) he
    simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply,
      hST (mem_interior_strip_iff.1 hx), hST (mem_interior_strip_iff.1 hx')] at this
    exact Complex.equivRealProdCLM.symm.injective this
  refine Measure.le_iff.2 fun s hs => ?_
  obtain ⟨t, htA, htm, hts⟩ : ∃ t, t ⊆ interior strip ∩ holoMap T ⁻¹' s ∧ MeasurableSet t ∧
      (puncturedMeasure C).restrict (interior strip) (holoMap T ⁻¹' s) =
        puncturedMeasure C t := by
    obtain ⟨t, hts, ht, hte⟩ := (hm.nullMeasurable hs).exists_measurable_subset_ae_eq
    refine ⟨interior strip ∩ t, inter_subset_inter_right _ hts,
      isOpen_interior.measurableSet.inter ht, ?_⟩
    rw [← measure_congr hte, Measure.restrict_apply ht, inter_comm]
  rw [Measure.map_apply_of_aemeasurable hm hs, hts, Measure.smul_apply, smul_eq_mul,
    puncturedMeasure, withDensity_apply _ htm, withDensity_apply _ hs,
    Measure.restrict_restrict_of_subset fun x hx => interior_subset (htA hx).1,
    Measure.restrict_restrict hs]
  calc ∫⁻ x in t, ENNReal.ofReal (puncturedDensity C x)
      ≤ ∫⁻ x in t, (M : ℝ≥0∞) *
          (ENNReal.ofReal |(planeMul (T' (Complex.equivRealProdCLM.symm x))).det| *
            ENNReal.ofReal (puncturedDensity C (holoMap T x))) := by
        refine setLIntegral_mono' htm fun x hx => ?_
        rw [det_planeMul, abs_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
          ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul M.coe_nonneg,
          mul_comm (‖_‖ ^ 2)]
        exact ENNReal.ofReal_le_ofReal (hw x (htA hx).1)
    _ = (M : ℝ≥0∞) * ∫⁻ y in holoMap T '' t, ENNReal.ofReal (puncturedDensity C y) := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          lintegral_image_eq_lintegral_abs_det_fderiv_mul volume htm
            (fun x hx => (hd x (htA hx).1).hasFDerivWithinAt) (hi.mono fun x hx => (htA hx).1)]
    _ ≤ _ := by
        refine mul_le_mul_right (lintegral_mono_set (image_subset_iff.2 fun x hx => ?_)) _
        refine ⟨(htA hx).2, interior_subset (mem_interior_strip_iff.2 ?_)⟩
        rw [holoMap, ContinuousLinearEquiv.symm_apply_apply]
        exact hTm (mem_interior_strip_iff.1 (htA hx).1)

/-- The derivative of the turn in scaled jets. -/
def turnFactor (x : ℝ × ℝ) : ℂ :=
  cornerDeriv 0 (Complex.equivRealProdCLM.symm x) *
    (scale {0} x * unscale {0} (holoMap (cornerMap 0) x))

/-- The turn in the plane keeps the open strip. -/
theorem turn_mem_interior {x : ℝ × ℝ} (hx : x ∈ interior strip) :
    holoMap (cornerMap 0) x ∈ interior strip := by
  rw [mem_interior_strip_iff, holoMap, ContinuousLinearEquiv.symm_apply_apply]
  exact mapsTo_cornerMap (mem_interior_strip_iff.1 hx)

/-- The factor is measurable. -/
theorem measurable_turnFactor :
    Measurable turnFactor ∧ Measurable (holoMap (cornerMap 0)) := by
  have he : Measurable fun z : ℂ => cornerExp 0 z :=
    (show Continuous fun z : ℂ => cornerExp 0 z by simp only [cornerExp]; fun_prop).measurable
  have hκ : Measurable (cornerMap 0) := measurable_const.add (measurable_const.mul
    (Complex.measurable_log.comp (he.sub measurable_const)))
  have hT : Measurable (holoMap (cornerMap 0)) :=
    Complex.equivRealProdCLM.continuous.measurable.comp
      (hκ.comp Complex.equivRealProdCLM.symm.continuous.measurable)
  exact ⟨((he.div (measurable_const.sub he)).comp
    Complex.equivRealProdCLM.symm.continuous.measurable).mul
      ((Complex.measurable_ofReal.comp (measurable_scale {0}).1).mul
        (Complex.measurable_ofReal.comp ((measurable_scale {0}).2.comp hT))), hT⟩

/-- The squared modulus of the factor is the ratio of the weights. -/
theorem norm_turnFactor_sq (x : ℝ × ℝ) :
    ‖turnFactor x‖ ^ 2 * puncturedDensity {0} x =
      puncturedDensity {0} (holoMap (cornerMap 0) x) *
        ‖cornerDeriv 0 (Complex.equivRealProdCLM.symm x)‖ ^ 2 := by
  have h1 := one_le_puncturedDensity ({0} : Finset ℝ) x
  rw [turnFactor, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, scale, inv_pow, unscale, unscale,
    Real.sq_sqrt (by linarith),
    Real.sq_sqrt (zero_le_one.trans (one_le_puncturedDensity _ _))]
  field_simp

/-- On the open strip the factor lies between two positive constants. -/
theorem norm_turnFactor_le {x : ℝ × ℝ} (hx : x ∈ interior strip) :
    ‖turnFactor x‖ ≤ 2 ∧ 1 / 2 ≤ ‖turnFactor x‖ := by
  have h1 := one_le_puncturedDensity ({0} : Finset ℝ) x
  obtain ⟨h, h'⟩ := density_turn_le hx
  rw [← norm_turnFactor_sq] at h h'
  have h0 : 0 < puncturedDensity {0} x := zero_lt_one.trans_le h1
  have hu : ‖turnFactor x‖ ^ 2 ≤ 3 := le_of_mul_le_mul_right h' h0
  have hl : 1 ≤ 3 * ‖turnFactor x‖ ^ 2 :=
    le_of_mul_le_mul_right (by rw [one_mul, mul_assoc]; exact h) h0
  constructor <;> nlinarith [norm_nonneg (turnFactor x)]

/-- Three factors along a turn multiply to one. -/
theorem turnFactor_mul_three {x : ℝ × ℝ} (hx : x ∈ interior strip) :
    turnFactor (holoMap (cornerMap 0) (holoMap (cornerMap 0) x)) *
      (turnFactor (holoMap (cornerMap 0) x) * turnFactor x) = 1 := by
  set x₁ := holoMap (cornerMap 0) x with hx₁
  set x₂ := holoMap (cornerMap 0) x₁ with hx₂
  have hz := mem_interior_strip_iff.1 hx
  have h3 : holoMap (cornerMap 0) x₂ = x := by
    simp only [hx₂, hx₁, holoMap, ContinuousLinearEquiv.symm_apply_apply]
    rw [cornerMap_cornerMap hz, cornerMap_cornerInv hz, ContinuousLinearEquiv.apply_symm_apply]
  have hd : cornerDeriv 0 (Complex.equivRealProdCLM.symm x₂) *
      (cornerDeriv 0 (Complex.equivRealProdCLM.symm x₁) *
        cornerDeriv 0 (Complex.equivRealProdCLM.symm x)) = 1 := by
    simp only [hx₂, hx₁, holoMap, ContinuousLinearEquiv.symm_apply_apply]
    rw [cornerMap_cornerMap hz]
    exact cornerDeriv_cornerInv_mul hz
  have hs : ∀ y, (scale {0} y : ℂ) * unscale {0} y = 1 := fun y => by
    exact_mod_cast (scale_spec {0} y).2.2
  rw [turnFactor, turnFactor, turnFactor, h3, ← hx₁, ← hx₂]
  linear_combination (((scale {0} x₂ : ℂ) * unscale {0} x₂) *
    ((scale {0} x₁ : ℂ) * unscale {0} x₁) * ((scale {0} x : ℂ) * unscale {0} x)) * hd +
    ((scale {0} x₁ : ℂ) * unscale {0} x₁) * ((scale {0} x : ℂ) * unscale {0} x) * hs x₂ +
    ((scale {0} x : ℂ) * unscale {0} x) * hs x₁ + hs x

section Operator

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The turn is a substitution. -/
theorem exists_isSubstitution_turn :
    ∃ k B : ℝ≥0, IsSubstitution (puncturedMeasure ({0} : Finset ℝ))
      (puncturedMeasure ({0} : Finset ℝ)) (interior strip) (holoMap (cornerMap 0))
      (fun x => jetPull (V := V) 1 0 (turnFactor x)) k B := by
  refine ⟨3, 5, ⟨isOpen_interior.measurableSet, measurable_turnFactor.2.aemeasurable,
    map_holoMap_le (fun z hz => hasDerivAt_cornerMap hz) mapsTo_cornerMap cornerInv_cornerMap
      fun x hx => (density_turn_le hx).1,
    (stronglyMeasurable_jetPull measurable_const (fun _ => measurable_const)
      measurable_turnFactor.1).aestronglyMeasurable, ?_⟩⟩
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  refine (norm_jetPull_le _ _ _).trans ?_
  rw [abs_one, one_mul, norm_zero, add_zero]
  push_cast
  linarith [(norm_turnFactor_le hx).1]

variable {V} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The turn of scaled jets. -/
def turn : Lp (V × V × V) p (puncturedMeasure ({0} : Finset ℝ)) →L[ℝ]
    Lp (V × V × V) p (puncturedMeasure ({0} : Finset ℝ)) :=
  substitution (exists_isSubstitution_turn V).choose_spec.choose_spec

/-- The values of a turned class. -/
theorem coeFn_turn (ξ : Lp (V × V × V) p (puncturedMeasure ({0} : Finset ℝ))) :
    turn ξ =ᵐ[puncturedMeasure ({0} : Finset ℝ)]
      fun x => jetPull 1 0 (turnFactor x) (ξ (holoMap (cornerMap 0) x)) := by
  filter_upwards [coeFn_substitution (exists_isSubstitution_turn V).choose_spec.choose_spec ξ,
    ae_mem_interior {0}] with x hx hs
  exact hx.trans (indicator_of_mem hs _)

/-- What holds almost everywhere holds almost everywhere at the turned points. -/
theorem ae_turn {q : ℝ × ℝ → Prop} (h : ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), q x) :
    ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), q (holoMap (cornerMap 0) x) := by
  obtain ⟨_, _, hs⟩ := exists_isSubstitution_turn ℝ
  filter_upwards [(ae_restrict_iff' hs.measurableSet).1 (ae_of_ae_map hs.aemeasurable
    ((Measure.absolutelyContinuous_of_le_smul hs.map_le).ae_le h)), ae_mem_interior {0}]
    with x hx hi using hx hi

/-- **Three turns are the identity.** -/
theorem turn_turn_turn (ξ : Lp (V × V × V) p (puncturedMeasure ({0} : Finset ℝ))) :
    turn (turn (turn ξ)) = ξ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_turn (turn (turn ξ)), ae_turn (coeFn_turn (turn ξ)),
    ae_turn (ae_turn (coeFn_turn ξ)), ae_mem_interior {0}] with x h₁ h₂ h₃ hs
  rw [h₁, h₂, h₃, ← ContinuousLinearMap.comp_apply, jetPull_comp, ← ContinuousLinearMap.comp_apply,
    jetPull_comp, mul_comm (turnFactor x) (turnFactor _),
    show turnFactor (holoMap (cornerMap 0) x) * turnFactor x *
        turnFactor (holoMap (cornerMap 0) (holoMap (cornerMap 0) x)) = 1 by
      rw [mul_comm, ← turnFactor_mul_three hs]]
  simp only [one_mul, smul_zero, ContinuousLinearMap.zero_comp, add_zero, jetPull_one,
    ContinuousLinearMap.id_apply]
  congr 1
  simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply]
  rw [cornerMap_cornerMap (mem_interior_strip_iff.1 hs),
    cornerMap_cornerInv (mem_interior_strip_iff.1 hs), ContinuousLinearEquiv.apply_symm_apply]

end Operator

section Sections

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The set where the coordinate at the puncture `0` and its inverse are regular. -/
def turnRegular : Set (ℝ × ℝ) :=
  {x | cornerSize 0 (Complex.equivRealProdCLM.symm x) ≠ 0}

/-- It is open. -/
theorem isOpen_turnRegular : IsOpen turnRegular :=
  isOpen_ne_fun (contDiff_cornerSize 0).continuous continuous_const

/-- The squared modulus of the derivative of the turn, as a function on the plane, is smooth
there. -/
theorem contDiffAt_normSq_cornerDeriv {x : ℝ × ℝ} (hx : x ∈ turnRegular) :
    ContDiffAt ℝ ∞ (fun y => Complex.normSq (cornerDeriv 0 (Complex.equivRealProdCLM.symm y)))
      x := by
  have he : ContDiff ℝ ∞ fun y : ℝ × ℝ => cornerExp 0 (Complex.equivRealProdCLM.symm y) :=
    (((by unfold cornerExp; fun_prop : ContDiff ℂ ∞ (cornerExp 0)).restrict_scalars ℝ).comp
      Complex.equivRealProdCLM.symm.contDiff)
  have hn : ContDiff ℝ ∞ fun y : ℝ × ℝ =>
      Complex.normSq (cornerExp 0 (Complex.equivRealProdCLM.symm y)) := by
    simp only [Complex.normSq_apply]
    exact ((Complex.reCLM.contDiff.comp he).mul (Complex.reCLM.contDiff.comp he)).add
      ((Complex.imCLM.contDiff.comp he).mul (Complex.imCLM.contDiff.comp he))
  have e : (fun y : ℝ × ℝ =>
      Complex.normSq (cornerDeriv 0 (Complex.equivRealProdCLM.symm y))) = fun y =>
      Complex.normSq (cornerExp 0 (Complex.equivRealProdCLM.symm y)) /
        cornerSize 0 (Complex.equivRealProdCLM.symm y) := funext fun y => by
    rw [cornerDeriv, map_div₀, cornerSize]
    congr 1
    rw [← Complex.normSq_neg, neg_sub]
  rw [e]
  exact hn.contDiffAt.div (contDiff_cornerSize 0).contDiffAt hx

/-- The modulus at the puncture of a turned point. -/
theorem cornerSize_cornerMap {z : ℂ} (hz : z ∈ complexStrip) :
    cornerSize 0 (cornerMap 0 z) = Complex.normSq (cornerDeriv 0 z) := by
  have hq1 : 1 - cornerExp 0 z ≠ 0 := by
    rw [← exp_neg_cornerMap hz]
    exact Complex.exp_ne_zero _
  rw [cornerSize, cornerExp_cornerMap hz, cornerDeriv]
  congr 1
  field_simp
  ring

/-- The coordinate at the puncture `0` and its inverse up to the edges. -/
theorem turn_closedStrip :
    (ContinuousOn (holoMap (cornerMap 0)) (turnRegular ∩ strip) ∧
      MapsTo (holoMap (cornerMap 0)) (turnRegular ∩ strip) strip ∧
      ∀ x ∈ turnRegular ∩ strip, x.1 = 0 ∨ x.1 = 1 →
        (holoMap (cornerMap 0) x).1 = 0 ∨ (holoMap (cornerMap 0) x).1 = 1) ∧
    (ContinuousOn (holoMap (cornerInv 0)) (turnRegular ∩ strip) ∧
      MapsTo (holoMap (cornerInv 0)) (turnRegular ∩ strip) strip ∧
      ∀ x ∈ turnRegular ∩ strip, x.1 = 0 ∨ x.1 = 1 →
        (holoMap (cornerInv 0) x).1 = 0 ∨ (holoMap (cornerInv 0) x).1 = 1) := by
  have hre : ∀ x : ℝ × ℝ, (Complex.equivRealProdCLM.symm x).re = x.1 := fun x => by
    simp [Complex.equivRealProdCLM_symm_apply]
  have hne : ∀ x ∈ turnRegular,
      Complex.exp (-(π * Complex.I * Complex.equivRealProdCLM.symm x)) ≠ 1 := fun x hx h => by
    rw [Complex.exp_neg, inv_eq_one] at h
    exact hx (by simp [cornerSize, cornerExp, h])
  refine ⟨⟨?_, fun x hx => ⟨?_, trivial⟩, fun x _ h => ?_⟩,
    ⟨?_, fun x hx => ⟨?_, trivial⟩, fun x hx h => ?_⟩⟩
  · exact Complex.equivRealProdCLM.continuous.comp_continuousOn (continuousOn_cornerMap.comp
      Complex.equivRealProdCLM.symm.continuous.continuousOn fun x hx =>
        ⟨by rw [hre]; exact hx.2.1, hx.1⟩)
  · exact re_cornerMap_mem (c := 0) (z := Complex.equivRealProdCLM.symm x)
      (by rw [hre]; exact hx.2.1)
  · exact re_cornerMap_eq_zero_or_one (c := 0) (z := Complex.equivRealProdCLM.symm x)
      (by rw [hre]; exact h)
  · exact Complex.equivRealProdCLM.continuous.comp_continuousOn (continuousOn_cornerInv.comp
      Complex.equivRealProdCLM.symm.continuous.continuousOn fun x hx =>
        ⟨by rw [hre]; exact hx.2.1, hne x hx.1⟩)
  · exact (re_cornerInv (c := 0) (w := Complex.equivRealProdCLM.symm x)
      (by rw [hre]; exact hx.2.1)).1
  · exact (re_cornerInv (c := 0) (w := Complex.equivRealProdCLM.symm x)
      (by rw [hre]; exact hx.2.1)).2 (by rw [hre]; exact h)

variable [CompleteSpace V] {R : Submodule ℝ V}
  {η : Lp (V × V × V) p (volume.restrict strip)}

/-- A restriction to a chart of the turn of an extension from a chart is in the space of the
strip. -/
theorem restrict_turn_extend_mem (hη : η ∈ chartSpace R p)
    {res : Lp (V × V × V) p (puncturedMeasure ({0} : Finset ℝ)) →L[ℝ]
      Lp (V × V × V) p (volume.restrict strip)}
    {ext : Lp (V × V × V) p (volume.restrict strip) →L[ℝ]
      Lp (V × V × V) p (puncturedMeasure ({0} : Finset ℝ))}
    {τ σ τ' T S : ℂ → ℂ} {h θ g : ℝ × ℝ → ℝ}
    (hτ : ∀ z ∈ complexStrip, HasDerivAt τ (deriv τ z) z)
    (hτm : MapsTo τ complexStrip complexStrip) (hσ : DifferentiableOn ℂ σ complexStrip)
    (hστ : LeftInvOn σ τ complexStrip)
    (hτ' : DifferentiableOn ℂ τ' complexStrip)
    (hres : ∀ ξ, ∀ᵐ y ∂volume.restrict strip, res ξ y = jetPull (h y) (fderiv ℝ h y)
      (deriv τ (Complex.equivRealProdCLM.symm y) * unscale {0} (holoMap τ y)) (ξ (holoMap τ y)))
    (hext : ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), ext η x = jetPull (θ x)
      (scale {0} x • fderiv ℝ θ x) (scale {0} x * deriv τ' (Complex.equivRealProdCLM.symm x))
      (η (holoMap τ' x)))
    (hT : DifferentiableOn ℂ T complexStrip) (hS : DifferentiableOn ℂ S complexStrip)
    (hTm : MapsTo T complexStrip complexStrip) (hSm : MapsTo S complexStrip complexStrip)
    (hST : LeftInvOn S T complexStrip) (hTS : LeftInvOn T S complexStrip)
    (hTeq : ∀ z ∈ complexStrip, T z = τ' (cornerMap 0 (τ z)))
    (hTo : ContinuousOn (holoMap T) (turnRegular ∩ strip) ∧
      MapsTo (holoMap T) (turnRegular ∩ strip) strip ∧
      ∀ x ∈ turnRegular ∩ strip, x.1 = 0 ∨ x.1 = 1 →
        (holoMap T x).1 = 0 ∨ (holoMap T x).1 = 1)
    (hh : ContDiff ℝ ∞ h) (hh0 : ∀ x ∉ turnRegular, h =ᶠ[𝓝 x] 0) (hθ : ContDiff ℝ ∞ θ)
    (hg : ∀ x ∈ turnRegular, ContDiffAt ℝ ∞ g x)
    (hgeq : ∀ y ∈ interior strip, g y = θ (holoMap (cornerMap 0) (holoMap τ y))) :
    res (turn (ext η)) ∈ chartSpace R p := by
  have hH : ContDiff ℝ ∞ fun y => h y * g y := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ turnRegular
    · exact hh.contDiffAt.mul (hg y hy)
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        ((hh0 y hy).mono fun z hz => by simp [hz])
  refine mem_stripBoundarySpace_transfer hη hT hS hTm hSm hST hTS isOpen_turnRegular hTo.1
    hTo.2.1 hTo.2.2 hH (fun x hx => by_contra fun hn => notMem_tsupport_iff_eventuallyEq.2
      ((hh0 x hn).mono fun z hz => by simp [hz]) hx.1) ?_
  have hpull : ∀ {q : ℝ × ℝ → Prop}, (∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), q x) →
      ∀ᵐ y ∂volume.restrict strip, q (holoMap τ y) := fun {q} hq => by
    have hv : ∀ᵐ x ∂volume.restrict strip, q x := by
      have hle := map_id_main_le ({0} : Finset ℝ) (A := univ)
      rw [Measure.map_id, Measure.restrict_univ] at hle
      exact (Measure.absolutelyContinuous_of_le_smul hle).ae_le hq
    have := ae_comp_holoMap (T := τ) (S := σ) hσ hτm hστ
      (f := fun x => q x) (g := fun _ => True) (hv.mono fun x hx => eq_true hx)
    exact this.mono fun y hy => of_eq_true hy
  filter_upwards [hres (turn (ext η)), hpull (coeFn_turn (ext η)), hpull (ae_turn hext),
    ae_restrict_mem_interior] with y h₁ h₂ h₃ hs
  have hz := mem_interior_strip_iff.1 hs
  set z := Complex.equivRealProdCLM.symm y with hz_def
  set x := holoMap τ y with hx
  set x₁ := holoMap (cornerMap 0) x with hx₁
  have hxs : Complex.equivRealProdCLM.symm x = τ z := by
    rw [hx, holoMap, ContinuousLinearEquiv.symm_apply_apply]
  have hxs₁ : Complex.equivRealProdCLM.symm x₁ = cornerMap 0 (τ z) := by
    rw [hx₁, holoMap, ContinuousLinearEquiv.symm_apply_apply, hxs]
  have hTx : holoMap τ' x₁ = holoMap T y := by
    rw [holoMap, holoMap, hxs₁, ← hz_def, hTeq z hz]
  have hs₁ : (scale {0} x : ℂ) * unscale {0} x = 1 := by
    exact_mod_cast (scale_spec {0} x).2.2
  have hev : (fun w => g w) =ᶠ[𝓝 y] fun w => θ (holoMap (fun q => cornerMap 0 (τ q)) w) := by
    filter_upwards [isOpen_interior.mem_nhds hs] with w hw
    rw [hgeq w hw]
    simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply]
  have hcomp := ((hasDerivAt_cornerMap (c := 0) (hτm hz)).comp z (hτ z hz))
  have hdg : HasFDerivAt g ((fderiv ℝ θ x₁).comp
      (planeMul (cornerDeriv 0 (τ z) * deriv τ z))) y := by
    have := (hasFDerivAt_comp_holoMap hθ (T := fun q => cornerMap 0 (τ q)) (x := y)
      hcomp).congr_of_eventuallyEq hev
    rwa [show holoMap (fun q => cornerMap 0 (τ q)) y = x₁ by
      simp only [hx₁, hx, holoMap, ContinuousLinearEquiv.symm_apply_apply]] at this
  have hderiv : deriv T z =
      deriv τ' (cornerMap 0 (τ z)) * (cornerDeriv 0 (τ z) * deriv τ z) := by
    refine (HasDerivAt.congr_of_eventuallyEq (((hτ' _ (mapsTo_cornerMap (hτm hz))).differentiableAt
      (isOpen_complexStrip.mem_nhds (mapsTo_cornerMap (hτm hz)))).hasDerivAt.comp z hcomp) ?_).deriv
    filter_upwards [isOpen_complexStrip.mem_nhds hz] with w hw using hTeq w hw
  have hfac : deriv τ z * unscale {0} x * turnFactor x =
      deriv τ z * cornerDeriv 0 (τ z) * unscale {0} x₁ := by
    rw [turnFactor, hxs, ← hx₁]
    linear_combination (deriv τ z * cornerDeriv 0 (τ z) * (unscale {0} x₁ : ℂ)) * hs₁
  rw [h₁, h₂, h₃, ← hTx, hxs₁, ← ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply, jetPull_comp, mul_one, ContinuousLinearMap.zero_comp,
    smul_zero, one_smul, zero_add, hfac,
    jetPull_comp_unscale (scale_spec {0} x₁).2.2,
    ((hh.differentiable (by simp) y).hasFDerivAt.fun_mul hdg).fderiv, hev.eq_of_nhds]
  have hg1 : θ (holoMap (fun q => cornerMap 0 (τ q)) y) = θ x₁ := by
    simp only [hx₁, hx, holoMap, ContinuousLinearEquiv.symm_apply_apply]
  rw [hg1, hderiv]
  congr 1
  refine congrArg₂ (fun a b => jetPull (V := V) (h y * θ x₁) a b) ?_ (by ring)
  rw [mul_comm (deriv τ z)]

/-- The cutoffs of the restrictions vanish near the singular points of the turn. -/
theorem restrictCut_eventually_eq_zero {x : ℝ × ℝ} (hx : x ∉ turnRegular) :
    mainCut inner {0} =ᶠ[𝓝 x] 0 ∧ endCut inner =ᶠ[𝓝 x] 0 := by
  simp only [turnRegular, mem_ofPred_eq, not_not] at hx
  refine ⟨mainCut_eventually_eq_zero isSpaced_singleton (a := 1 / 32) (b := 1 / 16) (by norm_num)
    (by norm_num) (Finset.mem_singleton_self 0) (by rw [hx]; norm_num),
    endCut_eventually_eq_zero (a := 1 / 32) (b := 1 / 16) (by norm_num) ?_⟩
  rw [cornerSize, Complex.normSq_eq_zero, sub_eq_zero] at hx
  have h1 := congrArg (fun q : ℂ => ‖q‖) hx
  simp only [cornerExp_eq, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    norm_one, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_eq_one_iff] at h1
  have h2 : x.2 = 0 := by simpa [Real.pi_ne_zero] using h1
  rw [h2, mul_zero, Real.exp_zero]
  norm_num

/-- The turn preserves the space of sections of the punctured strip. -/
theorem turn_mem {ξ : Lp (V × V × V) p (puncturedMeasure ({0} : Finset ℝ))}
    (hξ : ξ ∈ puncturedSpace R isSpaced_singleton p) :
    turn ξ ∈ puncturedSpace R isSpaced_singleton p := by
  set hC := isSpaced_singleton
  obtain ⟨hm, hc⟩ := mem_puncturedSpace.1 hξ
  have hid : ∀ z ∈ complexStrip, HasDerivAt (id : ℂ → ℂ) (deriv id z) z := fun z _ =>
    differentiableAt_id.hasDerivAt
  have hinv : ∀ z ∈ complexStrip, HasDerivAt (cornerInv 0) (deriv (cornerInv 0) z) z :=
    fun z hz => (hasDerivAt_cornerInv hz).differentiableAt.hasDerivAt
  have hdinv : DifferentiableOn ℂ (cornerInv 0) complexStrip := fun z hz =>
    (hasDerivAt_cornerInv hz).differentiableAt.differentiableWithinAt
  have hdmap : DifferentiableOn ℂ (cornerMap 0) complexStrip := fun z hz =>
    (hasDerivAt_cornerMap hz).differentiableAt.differentiableWithinAt
  have hidT : ContinuousOn (holoMap id) (turnRegular ∩ strip) ∧
      MapsTo (holoMap id) (turnRegular ∩ strip) strip ∧
      ∀ x ∈ turnRegular ∩ strip, x.1 = 0 ∨ x.1 = 1 →
        (holoMap id x).1 = 0 ∨ (holoMap id x).1 = 1 := by
    rw [holoMap_id]
    exact ⟨continuousOn_id, fun x hx => hx.2, fun x _ h => h⟩
  have hdc : ∀ x : ℝ × ℝ, x ∈ interior strip →
      deriv (cornerMap 0) (Complex.equivRealProdCLM.symm x) =
        cornerDeriv 0 (Complex.equivRealProdCLM.symm x) := fun x hx =>
    (hasDerivAt_cornerMap (mem_interior_strip_iff.1 hx)).deriv
  have hextM : ∀ η : Lp (V × V × V) p (volume.restrict strip),
      ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ), mainExtend {0} η x =
        jetPull (mainCut hole {0} x) (scale {0} x • fderiv ℝ (mainCut hole {0}) x)
          (scale {0} x * deriv id (Complex.equivRealProdCLM.symm x)) (η (holoMap id x)) :=
    fun η => (coeFn_mainExtend hC η).mono fun x hx => by
      rw [hx, deriv_id, holoMap_id]; rfl
  have hextC : ∀ η : Lp (V × V × V) p (volume.restrict strip),
      ∀ᵐ x ∂puncturedMeasure ({0} : Finset ℝ),
        cornerExtend hC ⟨0, Finset.mem_singleton_self 0⟩ η x = jetPull (punctureCut outer 0 x)
          (scale {0} x • fderiv ℝ (punctureCut outer 0) x)
          (scale {0} x * deriv (cornerMap 0) (Complex.equivRealProdCLM.symm x))
          (η (holoMap (cornerMap 0) x)) := fun η => by
    filter_upwards [coeFn_cornerExtend hC ⟨0, Finset.mem_singleton_self 0⟩ η,
      ae_mem_interior {0}] with x hx hs
    rw [hx, hdc x hs]
    rfl
  have hresM : ∀ ζ : Lp (V × V × V) p (puncturedMeasure ({0} : Finset ℝ)),
      ∀ᵐ y ∂volume.restrict strip, mainRestrict hC ζ y =
        jetPull (mainCut inner {0} y) (fderiv ℝ (mainCut inner {0}) y)
          (deriv id (Complex.equivRealProdCLM.symm y) * unscale {0} (holoMap id y))
          (ζ (holoMap id y)) := fun ζ => (coeFn_mainRestrict hC ζ).mono fun y hy => by
    rw [hy, deriv_id, holoMap_id]; rfl
  have hresC : ∀ ζ : Lp (V × V × V) p (puncturedMeasure ({0} : Finset ℝ)),
      ∀ᵐ y ∂volume.restrict strip, cornerRestrict hC ⟨0, Finset.mem_singleton_self 0⟩ ζ y =
        jetPull (endCut inner y) (fderiv ℝ (endCut inner) y)
          (deriv (cornerInv 0) (Complex.equivRealProdCLM.symm y) *
            unscale {0} (holoMap (cornerInv 0) y)) (ζ (holoMap (cornerInv 0) y)) := fun ζ =>
    (coeFn_cornerRestrict hC ⟨0, Finset.mem_singleton_self 0⟩ ζ).mono fun y hy => hy
  have hχ := contDiff_mainCut (P := inner) (contDiff_profile _ _) {0}
  have hψ := contDiff_endCut (P := inner) (contDiff_profile _ _)
  have hθ := contDiff_mainCut (P := hole) (contDiff_profile _ _) {0}
  have hω := contDiff_punctureCut (P := outer) (contDiff_profile _ _) 0
  have hz : ∀ y ∈ interior strip,
      Complex.equivRealProdCLM.symm y ∈ complexStrip := fun y hy => mem_interior_strip_iff.1 hy
  have e := extend_restrict hC ξ
  rw [← e, map_add, map_sum]
  refine add_mem ?_ (sum_mem fun c _ => ?_)
  · set η := mainRestrict hC ξ
    refine mem_puncturedSpace.2 ⟨?_, fun c => ?_⟩
    · exact restrict_turn_extend_mem hm (res := mainRestrict hC) (ext := mainExtend {0})
        (τ := id) (σ := id) (τ' := id) (T := cornerMap 0) (S := cornerInv 0)
        (g := fun y => 1 - hole (Complex.normSq
          (cornerDeriv 0 (Complex.equivRealProdCLM.symm y))))
        hid (mapsTo_id _) differentiableOn_id (fun _ _ => rfl) differentiableOn_id
        hresM (hextM η) hdmap hdinv mapsTo_cornerMap mapsTo_cornerInv cornerInv_cornerMap
        cornerMap_cornerInv (fun _ _ => rfl) turn_closedStrip.1 hχ
        (fun x hx => (restrictCut_eventually_eq_zero hx).1) hθ
        (fun x hx => contDiffAt_const.sub ((contDiff_profile _ _).contDiffAt.comp x
          (contDiffAt_normSq_cornerDeriv hx)))
        (fun y hy => by
          simp only [mainCut, Finset.sum_singleton, punctureCut, holoMap, id,
            ContinuousLinearEquiv.symm_apply_apply, cornerSize_cornerMap (hz y hy)])
    · obtain ⟨c, hc0⟩ := c
      obtain rfl := Finset.mem_singleton.1 hc0
      exact restrict_turn_extend_mem hm (res := cornerRestrict hC ⟨0, hc0⟩)
        (ext := mainExtend {0})
        (τ := cornerInv 0) (σ := cornerMap 0) (τ' := id) (T := id) (S := id)
        (g := mainCut hole {0})
        hinv mapsTo_cornerInv hdmap cornerMap_cornerInv differentiableOn_id
        hresC (hextM η) differentiableOn_id differentiableOn_id (mapsTo_id _) (mapsTo_id _)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun z h => (cornerMap_cornerInv h).symm) hidT hψ
        (fun x hx => (restrictCut_eventually_eq_zero hx).2) hθ
        (fun x _ => hθ.contDiffAt)
        (fun y hy => by
          simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply,
            cornerMap_cornerInv (hz y hy), ContinuousLinearEquiv.apply_symm_apply])
  · obtain ⟨d, hd0⟩ := c
    obtain rfl := Finset.mem_singleton.1 hd0
    set η := cornerRestrict hC ⟨0, hd0⟩ ξ
    refine mem_puncturedSpace.2 ⟨?_, fun c => ?_⟩
    · exact restrict_turn_extend_mem (hc _) (res := mainRestrict hC)
        (ext := cornerExtend hC ⟨0, hd0⟩)
        (τ := id) (σ := id) (τ' := cornerMap 0) (T := cornerInv 0) (S := cornerMap 0)
        (g := fun y => outer (Complex.normSq
          (cornerDeriv 0 (Complex.equivRealProdCLM.symm y))))
        hid (mapsTo_id _) differentiableOn_id (fun _ _ => rfl) hdmap
        hresM (hextC η) hdinv hdmap mapsTo_cornerInv mapsTo_cornerMap cornerMap_cornerInv
        cornerInv_cornerMap (fun z h => (cornerMap_cornerMap h).symm) turn_closedStrip.2 hχ
        (fun x hx => (restrictCut_eventually_eq_zero hx).1) hω
        (fun x hx => (contDiff_profile _ _).contDiffAt.comp x (contDiffAt_normSq_cornerDeriv hx))
        (fun y hy => by
          simp only [punctureCut, holoMap, id, ContinuousLinearEquiv.symm_apply_apply,
            cornerSize_cornerMap (hz y hy)])
    · obtain ⟨c, hc0⟩ := c
      obtain rfl := Finset.mem_singleton.1 hc0
      exact restrict_turn_extend_mem (hc _) (res := cornerRestrict hC ⟨0, hc0⟩)
        (ext := cornerExtend hC ⟨0, hd0⟩)
        (τ := cornerInv 0) (σ := cornerMap 0) (τ' := cornerMap 0) (T := cornerMap 0)
        (S := cornerInv 0) (g := punctureCut outer 0)
        hinv mapsTo_cornerInv hdmap cornerMap_cornerInv hdmap
        hresC (hextC η) hdmap hdinv mapsTo_cornerMap mapsTo_cornerInv cornerInv_cornerMap
        cornerMap_cornerInv (fun z h => by rw [cornerMap_cornerInv h]) turn_closedStrip.1 hψ
        (fun x hx => (restrictCut_eventually_eq_zero hx).2) hω
        (fun x _ => hω.contDiffAt)
        (fun y hy => by
          simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply,
            cornerMap_cornerInv (hz y hy), ContinuousLinearEquiv.apply_symm_apply])

end Sections

section Representative

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The turn of the sections of the strip with one puncture. -/
def turnSections : PuncturedSections d isSpaced_singleton p ≃L[ℝ]
    PuncturedSections d isSpaced_singleton p :=
  letI f : PuncturedSections d isSpaced_singleton p →L[ℝ]
      PuncturedSections d isSpaced_singleton p :=
    (turn.comp (Submodule.subtypeL _)).codRestrict _ fun ξ => turn_mem ξ.2
  ContinuousLinearEquiv.equivOfInverse f (f.comp f)
    (fun _ => Subtype.ext (turn_turn_turn _)) (fun _ => Subtype.ext (turn_turn_turn _))

/-- The class of a turned section. -/
theorem coe_turnSections (ξ : PuncturedSections d isSpaced_singleton p) :
    (turnSections ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
      (puncturedMeasure ({0} : Finset ℝ))) =
      turn (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
        (puncturedMeasure ({0} : Finset ℝ))) := rfl

/-- The turn in the plane keeps the strip without the puncture. -/
theorem turn_mapsTo_puncturedStrip :
    MapsTo (holoMap (cornerMap 0)) (puncturedStrip {0}) (puncturedStrip {0}) := by
  intro x hx
  have hr : x ∈ turnRegular := hx.2 0 (Finset.mem_singleton_self 0)
  refine ⟨turn_closedStrip.1.2.1 ⟨hr, hx.1⟩, fun c hc h => ?_⟩
  obtain rfl := Finset.mem_singleton.1 hc
  set z := Complex.equivRealProdCLM.symm x
  have hz : z.re ∈ Icc (0 : ℝ) 1 := by
    simpa [z, Complex.equivRealProdCLM_symm_apply] using hx.1.1
  rw [holoMap, ContinuousLinearEquiv.symm_apply_apply,
    cornerSize_eq_zero_iff (re_cornerMap_mem hz)] at h
  have hne : cornerExp 0 z - 1 ≠ 0 := fun e => hr (by simp [cornerSize, z, e])
  have h1 : Complex.log (cornerExp 0 z - 1) = Complex.log (-1 : ℂ) := by
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    rw [Complex.log_neg_one]
    rw [cornerMap] at h
    field_simp at h
    push_cast at h
    linear_combination (-Complex.I) * h + Complex.log (cornerExp 0 z - 1) * Complex.I_mul_I
  have h2 := congrArg Complex.exp h1
  rw [Complex.exp_log hne, Complex.exp_log (by norm_num)] at h2
  exact Complex.exp_ne_zero _ (show cornerExp 0 z = 0 by linear_combination h2)

/-- The representative of a turned section is the turned representative. -/
theorem rep_turnSections (ξ : PuncturedSections d isSpaced_singleton p) :
    EqOn (rep (turnSections ξ)) (fun x => rep ξ (holoMap (cornerMap 0) x))
      (puncturedStrip {0}) := by
  have hc : ContinuousOn (fun x => rep ξ (holoMap (cornerMap 0) x)) (puncturedStrip {0}) :=
    (continuousOn_rep ξ).comp (turn_closedStrip.1.1.mono fun x hx =>
      ⟨hx.2 0 (Finset.mem_singleton_self 0), hx.1⟩) turn_mapsTo_puncturedStrip
  have hint : EqOn (rep (turnSections ξ)) (fun x => rep ξ (holoMap (cornerMap 0) x))
      (interior strip) := by
    refine Measure.eqOn_of_ae_eq (μ := volume) ?_ ((continuousOn_rep _).mono interior_strip_subset)
      (hc.mono interior_strip_subset) ?_
    · have hae : (fun x => rep (turnSections ξ) x) =ᵐ[puncturedMeasure ({0} : Finset ℝ)]
          fun x => rep ξ (holoMap (cornerMap 0) x) := by
        filter_upwards [rep_ae_eq (turnSections ξ), ae_turn (rep_ae_eq ξ),
          coeFn_turn (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
            (puncturedMeasure ({0} : Finset ℝ)))] with x h₁ h₂ h₃
        rw [← h₁, coe_turnSections, h₃, jetPull_apply, one_smul]
        exact h₂
      have hle := map_id_main_le ({0} : Finset ℝ) (A := univ)
      rw [Measure.map_id, Measure.restrict_univ] at hle
      exact ae_restrict_of_ae_restrict_of_subset interior_subset
        ((Measure.absolutelyContinuous_of_le_smul hle).ae_le hae)
    · rw [isOpen_interior.interior_eq]
      exact subset_closure
  refine hint.of_subset_closure (continuousOn_rep _) hc interior_strip_subset fun x hx => ?_
  rw [strip, interior_prod_eq, closure_prod_eq, interior_Icc, interior_univ, closure_univ,
    closure_Ioo zero_ne_one]
  exact ⟨hx.1.1, trivial⟩

end Representative

end Punctured

end FloerAnalysis
