/-
The measure of the punctured strip and cutoff functions at its punctures.
-/
import Canon.Lemmas.FloerAnalysis.TRI.CornerMap
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The punctured strip

Let `C` be a finite set of heights, spaced at least one apart, and remove the points `c i`, `c ∈ C`,
from the left edge of the strip.  The weight `1 + ∑ |cornerDeriv c|²` is that of the cylindrical
metric at all ends up to bounded factors; the measure with this density is the one of the Sobolev
spaces of polygons.  Cutoffs are functions of `cornerSize c`, hence of the height alone in the
coordinate at the puncture.

## Main results

* `FloerAnalysis.punctureCut`, `FloerAnalysis.mainCut`, `FloerAnalysis.endCut`: the cutoffs.
* `FloerAnalysis.puncturedMeasure`: the measure.
* `FloerAnalysis.exists_density_le`, `FloerAnalysis.exists_density_le_mul_corner`: the weight
  away from the punctures and near one of them.
* `FloerAnalysis.map_id_main_le`, `FloerAnalysis.map_id_punctured_le`,
  `FloerAnalysis.map_cornerInv_le`, `FloerAnalysis.map_cornerMap_le`: the changes of measure.
-/

open MeasureTheory Set Filter Topology HeegaardFloer
open scoped Real ContDiff ENNReal NNReal

noncomputable section

namespace FloerAnalysis

/-- The heights of the punctures are at least a fifth apart.  Two punctures as close as
`log 2 / π > 1 / 5` are the rectangle that is its own quarter turn. -/
def IsSpaced (C : Finset ℝ) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a ≠ b → 1 / 5 ≤ |a - b|

/-- A smooth function that is one up to `a` and zero from `b` on, for `a < b`. -/
def profile (a b x : ℝ) : ℝ :=
  1 - Real.smoothTransition ((x - a) / (b - a))

/-- The profile is smooth. -/
theorem contDiff_profile (a b : ℝ) : ContDiff ℝ ∞ (profile a b) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

/-- The profile is one up to `a`. -/
theorem profile_of_le {a b x : ℝ} (hab : a < b) (h : x ≤ a) : profile a b x = 1 := by
  rw [profile, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_nonneg.2 hab.le)), sub_zero]

/-- The profile is zero from `b` on. -/
theorem profile_of_ge {a b x : ℝ} (hab : a < b) (h : b ≤ x) : profile a b x = 0 := by
  rw [profile, Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.2 hab)).2 (by linarith)), sub_self]

/-- The cutoff with profile `P` at the puncture `c i`. -/
def punctureCut (P : ℝ → ℝ) (c : ℝ) (x : ℝ × ℝ) : ℝ :=
  P (cornerSize c (Complex.equivRealProdCLM.symm x))

/-- The cutoff away from all punctures with profile `P`. -/
def mainCut (P : ℝ → ℝ) (C : Finset ℝ) (x : ℝ × ℝ) : ℝ :=
  1 - ∑ c ∈ C, punctureCut P c x

/-- The cutoff at a puncture in the coordinate there. -/
def endCut (P : ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  P (Real.exp (2 * π * x.2))

/-- The modulus at a puncture is smooth. -/
theorem contDiff_cornerSize (c : ℝ) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => cornerSize c (Complex.equivRealProdCLM.symm x) := by
  have h : ContDiff ℂ ∞ fun z : ℂ => cornerExp c z - 1 :=
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).cexp.sub contDiff_const
  have h' : ContDiff ℝ ∞ fun x : ℝ × ℝ => cornerExp c (Complex.equivRealProdCLM.symm x) - 1 :=
    (h.restrict_scalars ℝ).comp Complex.equivRealProdCLM.symm.contDiff
  simp only [cornerSize, Complex.normSq_apply]
  exact ((Complex.reCLM.contDiff.comp h').mul (Complex.reCLM.contDiff.comp h')).add
      ((Complex.imCLM.contDiff.comp h').mul (Complex.imCLM.contDiff.comp h'))

variable {P : ℝ → ℝ}

/-- The cutoff at a puncture is smooth. -/
theorem contDiff_punctureCut (hP : ContDiff ℝ ∞ P) (c : ℝ) : ContDiff ℝ ∞ (punctureCut P c) :=
  hP.comp (contDiff_cornerSize c)

/-- The cutoff away from the punctures is smooth. -/
theorem contDiff_mainCut (hP : ContDiff ℝ ∞ P) (C : Finset ℝ) : ContDiff ℝ ∞ (mainCut P C) :=
  contDiff_const.sub (ContDiff.sum fun c _ => contDiff_punctureCut hP c)

/-- The cutoff in the coordinate at a puncture is smooth. -/
theorem contDiff_endCut (hP : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (endCut P) :=
  hP.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd))

/-- Near one puncture the moduli at the others are at least `1/12`: the moduli of the exponential
coordinates differ by a factor of at least `exp (π / 5) ≥ 1.85`. -/
theorem IsSpaced.le_cornerSize {C : Finset ℝ} (hC : IsSpaced C) {c d : ℝ} (hc : c ∈ C)
    (hd : d ∈ C) (hne : c ≠ d) {z : ℂ} (h : cornerSize c z < 1 / 12) :
    1 / 12 ≤ cornerSize d z := by
  by_contra hlt
  have hE : ∀ e, cornerSize e z < 1 / 12 →
      289 / 1000 > |Real.exp (-(π * (z.im - e))) - 1| := fun e he => by
    have hn : ‖cornerExp e z‖ = Real.exp (-(π * (z.im - e))) := by
      rw [cornerExp_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 := abs_norm_sub_norm_le (cornerExp e z) 1
    rw [norm_one, hn] at h1
    rw [cornerSize, Complex.normSq_eq_norm_sq] at he
    nlinarith [norm_nonneg (cornerExp e z - 1), abs_nonneg (Real.exp (-(π * (z.im - e))) - 1)]
  have hx : (1.85 : ℝ) ≤ Real.exp (π * |c - d|) := by
    have h1 : (1.3632 : ℝ) ≤ Real.exp (π / 10) := by
      nlinarith [Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ π / 10 by positivity),
        Real.pi_gt_d2]
    have h2 : Real.exp (π / 10) * Real.exp (π / 10) ≤ Real.exp (π * |c - d|) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [hC c hc d hd hne, Real.pi_pos])
    nlinarith
  have h1 := abs_lt.1 (hE c h)
  have h2 := abs_lt.1 (hE d (not_le.1 hlt))
  rcases abs_cases (c - d) with ⟨e, -⟩ | ⟨e, -⟩
  · have : Real.exp (-(π * (z.im - d))) * Real.exp (π * |c - d|) =
        Real.exp (-(π * (z.im - c))) := by rw [← Real.exp_add, e]; ring_nf
    nlinarith [Real.exp_pos (-(π * (z.im - d)))]
  · have : Real.exp (-(π * (z.im - c))) * Real.exp (π * |c - d|) =
        Real.exp (-(π * (z.im - d))) := by rw [← Real.exp_add, e]; ring_nf
    nlinarith [Real.exp_pos (-(π * (z.im - c)))]

/-- Near a puncture the sum of the cutoffs is the cutoff there. -/
theorem IsSpaced.sum_punctureCut {C : Finset ℝ} (hC : IsSpaced C) {b : ℝ} (hb : b ≤ 1 / 12)
    (hP : ∀ x, b ≤ x → P x = 0) {c : ℝ} (hc : c ∈ C) {x : ℝ × ℝ}
    (h : cornerSize c (Complex.equivRealProdCLM.symm x) < 1 / 12) :
    ∑ d ∈ C, punctureCut P d x = punctureCut P c x :=
  Finset.sum_eq_single_of_mem c hc fun _ hd hne =>
    hP _ (hb.trans (hC.le_cornerSize hc hd hne.symm h))

/-- A continuous function that vanishes in the strip off a bounded band of heights is bounded on
the strip. -/
theorem exists_bound_of_eq_zero_off_band {E : Type*} [NormedAddCommGroup E] {f : ℝ × ℝ → E}
    (hf : Continuous f) {a b : ℝ} (h : ∀ x ∈ strip, x.2 ∉ Icc a b → f x = 0) :
    ∃ M, ∀ x ∈ strip, ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max M 0, fun x hx => ?_⟩
  by_cases hb : x.2 ∈ Icc a b
  · exact (hM x ⟨hx.1, hb⟩).trans (le_max_left _ _)
  · rw [h x hx hb, norm_zero]
    exact le_max_right _ _

/-- The weight of the cylindrical metric. -/
def puncturedDensity (C : Finset ℝ) (x : ℝ × ℝ) : ℝ :=
  1 + ∑ c ∈ C, ‖cornerDeriv c (Complex.equivRealProdCLM.symm x)‖ ^ 2

/-- The weight is at least one. -/
theorem one_le_puncturedDensity (C : Finset ℝ) (x : ℝ × ℝ) : 1 ≤ puncturedDensity C x :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The weight is measurable. -/
theorem measurable_puncturedDensity (C : Finset ℝ) : Measurable (puncturedDensity C) := by
  refine measurable_const.add (Finset.measurable_sum _ fun c _ => ?_)
  have h : Measurable fun x : ℝ × ℝ => cornerExp c (Complex.equivRealProdCLM.symm x) :=
    (show Continuous fun x : ℝ × ℝ => cornerExp c (Complex.equivRealProdCLM.symm x) by
      simp only [cornerExp]; fun_prop).measurable
  exact ((h.div (measurable_const.sub h)).norm).pow_const 2

/-- The measure of the punctured strip. -/
def puncturedMeasure (C : Finset ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict strip).withDensity fun x => ENNReal.ofReal (puncturedDensity C x)

/-- The punctured measure and the plain one have the same null sets. -/
theorem Punctured.restrict_strip_absolutelyContinuous (C : Finset ℝ) :
    volume.restrict strip ≪ puncturedMeasure C :=
  withDensity_absolutelyContinuous' (measurable_puncturedDensity C).ennreal_ofReal.aemeasurable
    (.of_forall fun x => (ENNReal.ofReal_pos.2
      (zero_lt_one.trans_le (one_le_puncturedDensity C x))).ne')

/-- Away from a puncture its part of the weight is bounded. -/
theorem norm_cornerDeriv_le {c δ : ℝ} (hδ : 0 < δ) {z : ℂ} (h : δ ^ 2 ≤ cornerSize c z) :
    ‖cornerDeriv c z‖ ≤ 1 + 1 / δ := by
  rw [cornerSize, Complex.normSq_eq_norm_sq, sq_le_sq₀ hδ.le (norm_nonneg _)] at h
  rw [cornerDeriv, norm_div, norm_sub_rev, div_le_iff₀ (hδ.trans_le h)]
  have h1 := norm_le_norm_add_norm_sub' (cornerExp c z) 1
  rw [norm_one] at h1
  have h2 : 1 ≤ 1 / δ * ‖cornerExp c z - 1‖ := by
    rw [one_div_mul_eq_div, one_le_div hδ]; exact h
  linarith

/-- Away from all punctures the weight is bounded. -/
theorem exists_density_le (C : Finset ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M > 0, ∀ x : ℝ × ℝ, (∀ c ∈ C, δ ^ 2 ≤ cornerSize c (Complex.equivRealProdCLM.symm x)) →
      puncturedDensity C x ≤ M := by
  refine ⟨1 + ∑ _c ∈ C, (1 + 1 / δ) ^ 2, by positivity, fun x hx => add_le_add le_rfl ?_⟩
  exact Finset.sum_le_sum fun c hc =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_cornerDeriv_le hδ (hx c hc)) 2

/-- Near a puncture the derivative of its coordinate has modulus at least `1/3`. -/
theorem one_third_le_norm_cornerDeriv {c : ℝ} {z : ℂ} (h : cornerSize c z < 1 / 2)
    (h0 : cornerSize c z ≠ 0) : 1 / 3 ≤ ‖cornerDeriv c z‖ := by
  have hne : cornerExp c z - 1 ≠ 0 := fun e => h0 (by simp [cornerSize, e])
  rw [cornerSize, Complex.normSq_eq_norm_sq] at h
  have h1 : ‖cornerExp c z - 1‖ < 3 / 4 := by nlinarith [norm_nonneg (cornerExp c z - 1)]
  rw [cornerDeriv, norm_div, norm_sub_rev, le_div_iff₀ (norm_pos_iff.2 hne)]
  have h2 := norm_le_norm_add_norm_sub (cornerExp c z) 1
  rw [norm_one] at h2
  linarith

/-- Near a puncture the weight is at most a multiple of the squared derivative there. -/
theorem exists_density_le_mul_corner {C : Finset ℝ} (hC : IsSpaced C) :
    ∃ M : ℝ≥0, ∀ c ∈ C, ∀ x : ℝ × ℝ, cornerSize c (Complex.equivRealProdCLM.symm x) < 1 / 12 →
      cornerSize c (Complex.equivRealProdCLM.symm x) ≠ 0 →
      puncturedDensity C x ≤ M * ‖cornerDeriv c (Complex.equivRealProdCLM.symm x)‖ ^ 2 := by
  refine ⟨10 + 225 * C.card, fun c hc x hx hx0 => ?_⟩
  have h9 : 1 ≤ 9 * ‖cornerDeriv c (Complex.equivRealProdCLM.symm x)‖ ^ 2 := by
    have := one_third_le_norm_cornerDeriv (hx.trans (by norm_num)) hx0
    nlinarith [norm_nonneg (cornerDeriv c (Complex.equivRealProdCLM.symm x))]
  have hrest : ∑ d ∈ C.erase c, ‖cornerDeriv d (Complex.equivRealProdCLM.symm x)‖ ^ 2 ≤
      C.card * 25 := by
    calc _ ≤ ∑ _d ∈ C.erase c, (25 : ℝ) := Finset.sum_le_sum fun d hd => by
            have h0 := hC.le_cornerSize hc (Finset.mem_of_mem_erase hd)
              (Finset.ne_of_mem_erase hd).symm hx
            have h1 := norm_cornerDeriv_le (c := d) (δ := 1 / 4) (by norm_num)
              (show (1 / 4 : ℝ) ^ 2 ≤ cornerSize d (Complex.equivRealProdCLM.symm x) by
                norm_num; linarith)
            norm_num at h1
            nlinarith [norm_nonneg (cornerDeriv d (Complex.equivRealProdCLM.symm x))]
      _ ≤ _ := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right
              (Nat.cast_le.2 (Finset.card_le_card (Finset.erase_subset c C))) (by norm_num)
  rw [puncturedDensity, ← Finset.add_sum_erase C _ hc]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) C.card]

/-- The derivative of a change of variable of the plane by a holomorphic map. -/
theorem hasFDerivAt_holoMap {T : ℂ → ℂ} {c : ℂ} {x : ℝ × ℝ}
    (h : HasDerivAt T c (Complex.equivRealProdCLM.symm x)) :
    HasFDerivAt (holoMap T) (planeMul c) x :=
  Complex.equivRealProdCLM.hasFDerivAt.comp x
    ((h.hasFDerivAt.restrictScalars ℝ).comp x Complex.equivRealProdCLM.symm.hasFDerivAt)

/-- Its determinant is the squared modulus of the derivative. -/
theorem det_planeMul (c : ℂ) : (planeMul c).det = ‖c‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← det_mul_complex c]
  exact LinearMap.det_conj _ Complex.equivRealProdCLM.toLinearEquiv

/-- The identity does not increase the measure from the punctured to the plain strip. -/
theorem map_id_main_le (C : Finset ℝ) {A : Set (ℝ × ℝ)} :
    Measure.map id ((volume.restrict strip).restrict A) ≤ (1 : ℝ≥0∞) • puncturedMeasure C := by
  rw [Measure.map_id, one_smul]
  refine Measure.restrict_le_self.trans (Measure.le_iff.2 fun s hs => ?_)
  rw [puncturedMeasure, withDensity_apply _ hs, ← setLIntegral_one]
  exact setLIntegral_mono ((measurable_puncturedDensity C).ennreal_ofReal) fun x _ =>
    ENNReal.one_le_ofReal.2 (one_le_puncturedDensity C x)

/-- Where the weight is at most `M` the identity carries the punctured measure to at most `M`
times the plain one. -/
theorem map_id_punctured_le {C : Finset ℝ} {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) {M : ℝ≥0}
    (h : ∀ x ∈ A, puncturedDensity C x ≤ M) :
    Measure.map id ((puncturedMeasure C).restrict A) ≤ (M : ℝ≥0∞) • volume.restrict strip := by
  rw [Measure.map_id]
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.restrict_apply hs, puncturedMeasure, withDensity_apply _ (hs.inter hA),
    Measure.smul_apply, smul_eq_mul]
  calc ∫⁻ x in s ∩ A, ENNReal.ofReal (puncturedDensity C x) ∂volume.restrict strip
      ≤ ∫⁻ _ in s ∩ A, (M : ℝ≥0∞) ∂volume.restrict strip :=
        setLIntegral_mono measurable_const fun x hx =>
          (ENNReal.ofReal_le_ofReal (h x hx.2)).trans_eq (ENNReal.ofReal_coe_nnreal)
    _ ≤ _ := by
        rw [setLIntegral_const]
        exact mul_le_mul_right (measure_mono inter_subset_left) _

/-- The part of the open strip below a puncture in its coordinate. -/
def endRegion : Set (ℝ × ℝ) :=
  {y | y ∈ interior strip ∧ Real.exp (2 * π * y.2) < 1 / 12}

/-- The part of the open strip near the puncture `c i`. -/
def punctureRegion (c : ℝ) : Set (ℝ × ℝ) :=
  {x | x ∈ interior strip ∧ cornerSize c (Complex.equivRealProdCLM.symm x) < 1 / 12}

/-- The two regions are measurable. -/
theorem measurableSet_regions (c : ℝ) :
    MeasurableSet endRegion ∧ MeasurableSet (punctureRegion c) :=
  ⟨(isOpen_interior.inter (isOpen_lt (show Continuous fun y : ℝ × ℝ => Real.exp (2 * π * y.2) by
      fun_prop) (continuous_const (y := (1 / 12 : ℝ))))).measurableSet,
    (isOpen_interior.inter (isOpen_lt (contDiff_cornerSize c).continuous
      (continuous_const (y := (1 / 12 : ℝ))))).measurableSet⟩

/-- The coordinate at the puncture carries the second region into the first and its inverse the
first into the second. -/
theorem mapsTo_regions (c : ℝ) :
    MapsTo (holoMap (cornerMap c)) (punctureRegion c) endRegion ∧
      MapsTo (holoMap (cornerInv c)) endRegion (punctureRegion c) := by
  refine ⟨fun x hx => ⟨?_, ?_⟩, fun y hy => ⟨?_, ?_⟩⟩
  · rw [mem_interior_strip_iff, holoMap, ContinuousLinearEquiv.symm_apply_apply]
    exact mapsTo_cornerMap (mem_interior_strip_iff.1 hx.1)
  · simpa [holoMap, exp_im_cornerMap (mem_interior_strip_iff.1 hx.1),
      Complex.equivRealProdCLM_apply] using hx.2
  · rw [mem_interior_strip_iff, holoMap, ContinuousLinearEquiv.symm_apply_apply]
    exact mapsTo_cornerInv (mem_interior_strip_iff.1 hy.1)
  · rw [holoMap, ContinuousLinearEquiv.symm_apply_apply,
      cornerSize_cornerInv (mem_interior_strip_iff.1 hy.1)]
    simpa [Complex.equivRealProdCLM_symm_apply] using hy.2

/-- The inverse coordinate carries the plain measure to at most the punctured one. -/
theorem map_cornerInv_le {C : Finset ℝ} {c : ℝ} (hc : c ∈ C) :
    Measure.map (holoMap (cornerInv c)) ((volume.restrict strip).restrict endRegion) ≤
      (1 : ℝ≥0∞) • puncturedMeasure C := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hopen : ∀ y ∈ endRegion, HasFDerivAt (holoMap (cornerInv c)) _ y := fun y hy =>
    hasFDerivAt_holoMap (hasDerivAt_cornerInv (mem_interior_strip_iff.1 hy.1))
  have hm : AEMeasurable (holoMap (cornerInv c)) ((volume.restrict strip).restrict endRegion) :=
    ContinuousOn.aemeasurable (fun y hy => (hopen y hy).continuousAt.continuousWithinAt)
      (measurableSet_regions c).1
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.map_apply_of_aemeasurable hm hs, one_smul]
  have hsub : holoMap (cornerInv c) ⁻¹' s ∩ endRegion ⊆
      holoMap (cornerMap c) '' (s ∩ punctureRegion c) := fun y hy => by
    refine ⟨holoMap (cornerInv c) y, ⟨hy.1, (mapsTo_regions c).2 hy.2⟩, ?_⟩
    simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply,
      cornerMap_cornerInv (mem_interior_strip_iff.1 hy.2.1), ContinuousLinearEquiv.apply_symm_apply]
  have hms : MeasurableSet (s ∩ punctureRegion c) := hs.inter (measurableSet_regions c).2
  rw [Measure.restrict_apply₀' (measurableSet_regions c).1.nullMeasurableSet]
  refine (Measure.restrict_apply_le _ _).trans ((measure_mono hsub).trans ?_)
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hms
    (f' := fun x => planeMul (cornerDeriv c (Complex.equivRealProdCLM.symm x)))
    (fun x hx => (hasFDerivAt_holoMap (hasDerivAt_cornerMap
      (mem_interior_strip_iff.1 hx.2.1))).hasFDerivWithinAt)
    fun x hx x' hx' he => ?_]
  · have hle : ∫⁻ x in s ∩ punctureRegion c,
        ENNReal.ofReal |(planeMul (cornerDeriv c (Complex.equivRealProdCLM.symm x))).det| ≤
        ∫⁻ x in s ∩ punctureRegion c, ENNReal.ofReal (puncturedDensity C x) :=
      setLIntegral_mono (measurable_puncturedDensity C).ennreal_ofReal fun x _ => by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [det_planeMul, abs_of_nonneg (sq_nonneg _), puncturedDensity]
        refine le_add_of_nonneg_of_le zero_le_one ?_
        exact Finset.single_le_sum (f := fun d =>
          ‖cornerDeriv d (Complex.equivRealProdCLM.symm x)‖ ^ 2) (fun d _ => sq_nonneg _) hc
    refine hle.trans ?_
    rw [puncturedMeasure, withDensity_apply _ hs, Measure.restrict_restrict hs]
    exact lintegral_mono_set (inter_subset_inter_right _
      fun x hx => interior_subset hx.1)
  · have := congrArg (fun w => cornerInv c (Complex.equivRealProdCLM.symm w)) he
    simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply,
      cornerInv_cornerMap (mem_interior_strip_iff.1 hx.2.1),
      cornerInv_cornerMap (mem_interior_strip_iff.1 hx'.2.1)] at this
    exact Complex.equivRealProdCLM.symm.injective this

/-- The coordinate at a puncture carries the punctured measure near it to at most a multiple of
the plain one. -/
theorem map_cornerMap_le {C : Finset ℝ} {c : ℝ} {M : ℝ≥0}
    (hM : ∀ x ∈ punctureRegion c, puncturedDensity C x ≤
      M * ‖cornerDeriv c (Complex.equivRealProdCLM.symm x)‖ ^ 2) :
    Measure.map (holoMap (cornerMap c)) ((puncturedMeasure C).restrict (punctureRegion c)) ≤
      (M : ℝ≥0∞) • volume.restrict strip := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hd : ∀ x ∈ punctureRegion c, HasFDerivAt (holoMap (cornerMap c))
      (planeMul (cornerDeriv c (Complex.equivRealProdCLM.symm x))) x := fun x hx =>
    hasFDerivAt_holoMap (hasDerivAt_cornerMap (mem_interior_strip_iff.1 hx.1))
  have hA := (measurableSet_regions c).2
  have hm : AEMeasurable (holoMap (cornerMap c))
      ((puncturedMeasure C).restrict (punctureRegion c)) :=
    ContinuousOn.aemeasurable (fun x hx => (hd x hx).continuousAt.continuousWithinAt) hA
  refine Measure.le_iff.2 fun s hs => ?_
  obtain ⟨t, htA, htm, hts⟩ : ∃ t, t ⊆ punctureRegion c ∩ holoMap (cornerMap c) ⁻¹' s ∧
      MeasurableSet t ∧ (puncturedMeasure C).restrict (punctureRegion c)
        (holoMap (cornerMap c) ⁻¹' s) = puncturedMeasure C t := by
    obtain ⟨t, hts, ht, hte⟩ := (hm.nullMeasurable hs).exists_measurable_subset_ae_eq
    refine ⟨punctureRegion c ∩ t, inter_subset_inter_right _ hts, hA.inter ht, ?_⟩
    rw [← measure_congr hte, Measure.restrict_apply ht, inter_comm]
  rw [Measure.map_apply_of_aemeasurable hm hs, hts, Measure.smul_apply, smul_eq_mul,
    puncturedMeasure, withDensity_apply _ htm, Measure.restrict_restrict_of_subset
      fun x hx => interior_subset (htA hx).1.1]
  calc ∫⁻ x in t, ENNReal.ofReal (puncturedDensity C x)
      ≤ ∫⁻ x in t, (M : ℝ≥0∞) *
          ENNReal.ofReal |(planeMul (cornerDeriv c (Complex.equivRealProdCLM.symm x))).det| := by
        refine setLIntegral_mono' htm fun x hx => ?_
        rw [det_planeMul, abs_of_nonneg (sq_nonneg _), ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul M.coe_nonneg]
        exact ENNReal.ofReal_le_ofReal (hM x (htA hx).1)
    _ = (M : ℝ≥0∞) * ∫⁻ x in t,
          ENNReal.ofReal |(planeMul (cornerDeriv c (Complex.equivRealProdCLM.symm x))).det| :=
        lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ = (M : ℝ≥0∞) * volume (holoMap (cornerMap c) '' t) := by
        rw [lintegral_abs_det_fderiv_eq_addHaar_image volume htm
          (fun x hx => (hd x (htA hx).1).hasFDerivWithinAt) fun x hx x' hx' he => ?_]
        have := congrArg (fun w => cornerInv c (Complex.equivRealProdCLM.symm w)) he
        simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply,
          cornerInv_cornerMap (mem_interior_strip_iff.1 (htA hx).1.1),
          cornerInv_cornerMap (mem_interior_strip_iff.1 (htA hx').1.1)] at this
        exact Complex.equivRealProdCLM.symm.injective this
    _ ≤ _ := by
        rw [Measure.restrict_apply hs]
        have himg : holoMap (cornerMap c) '' t ⊆ s ∩ strip := image_subset_iff.2 fun x hx =>
          ⟨(htA hx).2, interior_subset ((mapsTo_regions c).1 (htA hx).1).1⟩
        exact mul_le_mul_right (measure_mono himg) _

end FloerAnalysis
