/-
Restriction to the charts of the punctured strip and extension from them.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedMeasure
import Canon.Lemmas.FloerAnalysis.TRI.Substitution

/-!
# The charts of the punctured strip

A section of the punctured strip is recorded by `(v, σ ∂ₛv, σ ∂ₜv)` in `L^p` of the cylindrical
measure, `σ` the inverse square root of its density.  It is cut into a part on the strip itself and
one in the coordinate at every puncture by bounded restriction maps; bounded extension maps put the
parts back, with composite the identity.

## Main results

* `FloerAnalysis.Punctured.mainRestrict`, `FloerAnalysis.Punctured.cornerRestrict`,
  `FloerAnalysis.Punctured.mainExtend`, `FloerAnalysis.Punctured.cornerExtend`: the four maps, with
  their values in `coeFn_mainRestrict` and its companions.
* `FloerAnalysis.jetPull_comp_unscale`, `FloerAnalysis.jetPull_scale_comp`: their composites on
  jets.
-/

open MeasureTheory Set Filter Topology HeegaardFloer
open scoped Real ContDiff ENNReal NNReal

noncomputable section

namespace FloerAnalysis

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An unscaled change of variable after a scaled one: the scale cancels. -/
theorem jetPull_comp_unscale {r σ : ℝ} (hσ : σ * r = 1) (h θ : ℝ) (L D : ℝ × ℝ →L[ℝ] ℝ)
    (c c' : ℂ) :
    (jetPull (V := V) h L (c * r)).comp (jetPull θ (σ • D) (σ * c')) =
      jetPull (h * θ) (h • D.comp (planeMul c) + θ • L) (c * c') := by
  rw [jetPull_comp]
  congr 1
  · refine ContinuousLinearMap.ext fun x => ?_
    have hx : planeMul (c * r) x = r • planeMul c x := by
      ext <;> simp <;> ring
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, hx, map_smul]
    linear_combination (h * D (planeMul c x)) * hσ
  · have : (σ : ℂ) * r = 1 := by exact_mod_cast hσ
    linear_combination (c * c') * this

/-- A scaled change of variable after an unscaled one: the scale stays on the differential. -/
theorem jetPull_scale_comp {r σ : ℝ} (hσ : σ * r = 1) (h θ : ℝ) (L D : ℝ × ℝ →L[ℝ] ℝ)
    (c c' : ℂ) :
    (jetPull (V := V) θ (σ • D) (σ * c')).comp (jetPull h L (c * r)) =
      jetPull (θ * h) (σ • (θ • L.comp (planeMul c') + h • D)) (c' * c) := by
  rw [jetPull_comp]
  congr 1
  · refine ContinuousLinearMap.ext fun x => ?_
    have hx : planeMul ((σ : ℂ) * c') x = σ • planeMul c' x := by
      ext <;> simp <;> ring
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, hx, map_smul]
    ring
  · have : (σ : ℂ) * r = 1 := by exact_mod_cast hσ
    linear_combination (c * c') * this

/-- A field of changes of variable with measurable data is strongly measurable. -/
theorem stronglyMeasurable_jetPull {α : Type*} [MeasurableSpace α] {h : α → ℝ}
    {L : α → ℝ × ℝ →L[ℝ] ℝ} {c : α → ℂ} (hh : Measurable h)
    (hL : ∀ v, Measurable fun x => L x v) (hc : Measurable c) :
    StronglyMeasurable fun x => jetPull (V := V) (h x) (L x) (c x) := by
  set A := jetPull (V := V) 1 0 0
  set B₁ := jetPull (V := V) 1 0 1 - A
  set B₂ := jetPull (V := V) 1 0 Complex.I - A
  set E₁ := jetPull (V := V) 0 (ContinuousLinearMap.fst ℝ ℝ ℝ) 0
  set E₂ := jetPull (V := V) 0 (ContinuousLinearMap.snd ℝ ℝ ℝ) 0
  have he : (fun x => jetPull (V := V) (h x) (L x) (c x)) = fun x => h x • A +
      (h x * (c x).re) • B₁ + (h x * (c x).im) • B₂ + L x (1, 0) • E₁ + L x (0, 1) • E₂ := by
    refine funext fun x => ContinuousLinearMap.ext fun j => ?_
    simp [A, B₁, B₂, E₁, E₂, sub_eq_add_neg]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (simp; try abel)
  rw [he]
  exact ((((hh.stronglyMeasurable.smul_const _).add
    ((hh.mul (Complex.measurable_re.comp hc)).stronglyMeasurable.smul_const _)).add
    ((hh.mul (Complex.measurable_im.comp hc)).stronglyMeasurable.smul_const _)).add
    ((hL _).stronglyMeasurable.smul_const _)).add ((hL _).stronglyMeasurable.smul_const _)

/-- A profile has values in `[0, 1]`. -/
theorem profile_mem_Icc (a b x : ℝ) : profile a b x ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

namespace Punctured

/-- The partition profile at a puncture. -/
def inner : ℝ → ℝ := profile (1 / 32) (1 / 16)

/-- A profile that is one where the partition profile does not vanish. -/
def outer : ℝ → ℝ := profile (17 / 256) (9 / 128)

/-- A profile that vanishes where the partition profile is not one. -/
def hole : ℝ → ℝ := profile (1 / 128) (1 / 64)

variable {C : Finset ℝ}

/-- The square root of the weight. -/
def unscale (C : Finset ℝ) (x : ℝ × ℝ) : ℝ :=
  √(puncturedDensity C x)

/-- The scale of the derivatives. -/
def scale (C : Finset ℝ) (x : ℝ × ℝ) : ℝ :=
  (unscale C x)⁻¹

/-- The scale is positive and at most one, and inverse to the square root of the weight. -/
theorem scale_spec (C : Finset ℝ) (x : ℝ × ℝ) :
    0 < scale C x ∧ scale C x ≤ 1 ∧ scale C x * unscale C x = 1 := by
  have h1 : 1 ≤ unscale C x := Real.one_le_sqrt.2 (one_le_puncturedDensity C x)
  exact ⟨inv_pos.2 (zero_lt_one.trans_le h1), inv_le_one_of_one_le₀ h1,
    inv_mul_cancel₀ (zero_lt_one.trans_le h1).ne'⟩

/-- The scale and its inverse are measurable. -/
theorem measurable_scale (C : Finset ℝ) : Measurable (scale C) ∧ Measurable (unscale C) :=
  have h : Measurable (unscale C) := Real.continuous_sqrt.measurable.comp
    (measurable_puncturedDensity C)
  ⟨h.inv, h⟩

/-- The cutoff away from the punctures vanishes near each of them. -/
theorem mainCut_eventually_eq_zero (hC : IsSpaced C) {a b : ℝ} (hab : a < b) (hb : b ≤ 1 / 12)
    {c : ℝ} (hc : c ∈ C) {x : ℝ × ℝ}
    (h : cornerSize c (Complex.equivRealProdCLM.symm x) < a) :
    mainCut (profile a b) C =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(isOpen_lt (contDiff_cornerSize c).continuous
    (continuous_const (y := a))).mem_nhds h] with y hy
  rw [mainCut, hC.sum_punctureCut hb (fun t ht => profile_of_ge hab ht) hc
    (hy.trans (hab.trans_le hb)), punctureCut, profile_of_le hab hy.le, sub_self]

/-- The cutoff at a puncture vanishes where the modulus exceeds the profile. -/
theorem punctureCut_eventually_eq_zero {a b : ℝ} (hab : a < b) {c : ℝ} {x : ℝ × ℝ}
    (h : b < cornerSize c (Complex.equivRealProdCLM.symm x)) :
    punctureCut (profile a b) c =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(isOpen_lt (continuous_const (y := b))
    (contDiff_cornerSize c).continuous).mem_nhds h] with y hy
  exact profile_of_ge hab hy.le

/-- The cutoff in the coordinate at a puncture vanishes above the profile. -/
theorem endCut_eventually_eq_zero {a b : ℝ} (hab : a < b) {y : ℝ × ℝ}
    (h : b < Real.exp (2 * π * y.2)) : endCut (profile a b) =ᶠ[𝓝 y] fun _ => 0 := by
  filter_upwards [(isOpen_lt (continuous_const (y := b))
    (show Continuous fun y : ℝ × ℝ => Real.exp (2 * π * y.2) by fun_prop)).mem_nhds h] with z hz
  exact profile_of_ge hab hz.le

/-- The differential of the cutoff away from the punctures is bounded on the strip. -/
theorem exists_bound_fderiv_mainCut (C : Finset ℝ) {a b : ℝ} (hab : a < b) (hb : b < 1 / 4) :
    ∃ M, ∀ x ∈ strip, ‖fderiv ℝ (mainCut (profile a b) C) x‖ ≤ M := by
  obtain ⟨R, hR⟩ := (C.finite_toSet.image fun c => |c|).bddAbove
  refine exists_bound_of_eq_zero_off_band (a := -(R + 1)) (b := R + 1)
    ((contDiff_mainCut (contDiff_profile a b) C).continuous_fderiv (by simp)) fun x _ hx => ?_
  have h0 : mainCut (profile a b) C =ᶠ[𝓝 x] fun _ => 1 := by
    have hall : ∀ c ∈ C, punctureCut (profile a b) c =ᶠ[𝓝 x] fun _ => 0 := fun c hc => by
      refine punctureCut_eventually_eq_zero hab (hb.trans_le (not_lt.1 fun hlt => hx ?_))
      have h1 := abs_lt.1 (abs_sub_lt_of_cornerSize_lt hlt)
      have h2 := abs_le.1 (hR ⟨c, hc, rfl⟩)
      simp only [Complex.equivRealProdCLM_symm_apply] at h1
      simp at h1
      exact ⟨by linarith, by linarith⟩
    filter_upwards [C.eventually_all.2 fun c hc => hall c hc] with y hy
    rw [mainCut, Finset.sum_eq_zero hy, sub_zero]
  rw [h0.fderiv_eq, fderiv_fun_const]
  rfl

/-- The differential of the cutoff in the coordinate at a puncture is bounded on the strip. -/
theorem exists_bound_fderiv_endCut {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ M, ∀ y ∈ strip, ‖fderiv ℝ (endCut (profile a b)) y‖ ≤ M := by
  refine exists_bound_of_eq_zero_off_band (a := Real.log a / (2 * π))
    (b := Real.log b / (2 * π))
    ((contDiff_endCut (contDiff_profile a b)).continuous_fderiv (by simp)) fun y _ hy => ?_
  simp only [mem_Icc, not_and_or, not_le] at hy
  rcases hy with h | h
  · rw [lt_div_iff₀ (by positivity), mul_comm, Real.lt_log_iff_exp_lt ha] at h
    have : endCut (profile a b) =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [(isOpen_lt (show Continuous fun y : ℝ × ℝ => Real.exp (2 * π * y.2) by
        fun_prop) (continuous_const (y := a))).mem_nhds h] with z hz
      exact profile_of_le hab hz.le
    rw [this.fderiv_eq, fderiv_fun_const]
    rfl
  · rw [div_lt_iff₀ (by positivity), mul_comm y.2, Real.log_lt_iff_lt_exp (ha.trans hab)] at h
    rw [(endCut_eventually_eq_zero hab h).fderiv_eq, fderiv_fun_const]
    rfl

/-- The differential of the cutoff at a puncture is bounded on the strip. -/
theorem exists_bound_fderiv_punctureCut (c : ℝ) {a b : ℝ} (hab : a < b) (hb : b < 1 / 4) :
    ∃ M, ∀ x ∈ strip, ‖fderiv ℝ (punctureCut (profile a b) c) x‖ ≤ M := by
  refine exists_bound_of_eq_zero_off_band (a := c - 1) (b := c + 1)
    ((contDiff_punctureCut (contDiff_profile a b) c).continuous_fderiv (by simp)) fun x _ hx => ?_
  rw [(punctureCut_eventually_eq_zero hab (hb.trans_le (not_lt.1 fun hlt => hx ?_))).fderiv_eq,
    fderiv_fun_const]
  · rfl
  have h1 := abs_lt.1 (abs_sub_lt_of_cornerSize_lt hlt)
  simp only [Complex.equivRealProdCLM_symm_apply] at h1
  simp at h1
  exact ⟨by linarith, by linarith⟩

/-- Restriction to the strip on jets. -/
def mainRestrictField (C : Finset ℝ) (x : ℝ × ℝ) : (V × V × V) →L[ℝ] V × V × V :=
  jetPull (mainCut inner C x) (fderiv ℝ (mainCut inner C) x) ((1 : ℂ) * unscale C x)

/-- Extension from the strip on jets. -/
def mainExtendField (C : Finset ℝ) (x : ℝ × ℝ) : (V × V × V) →L[ℝ] V × V × V :=
  jetPull (mainCut hole C x) (scale C x • fderiv ℝ (mainCut hole C) x) (scale C x * (1 : ℂ))

/-- Restriction to the coordinate at a puncture on jets. -/
def cornerRestrictField (C : Finset ℝ) (c : ℝ) (y : ℝ × ℝ) : (V × V × V) →L[ℝ] V × V × V :=
  jetPull (endCut inner y) (fderiv ℝ (endCut inner) y)
    (deriv (cornerInv c) (Complex.equivRealProdCLM.symm y) *
      unscale C (holoMap (cornerInv c) y))

/-- Extension from the coordinate at a puncture on jets. -/
def cornerExtendField (C : Finset ℝ) (c : ℝ) (x : ℝ × ℝ) : (V × V × V) →L[ℝ] V × V × V :=
  jetPull (punctureCut outer c x) (scale C x • fderiv ℝ (punctureCut outer c) x)
    (scale C x * cornerDeriv c (Complex.equivRealProdCLM.symm x))

/-- The vanishing data act by zero. -/
theorem jetPull_zero (c : ℂ) : jetPull (V := V) 0 0 c = 0 := by
  ext j <;> simp

/-- Extension from the strip is zero close to the punctures. -/
theorem mainExtendField_eq_zero (hC : IsSpaced C) {c : ℝ} (hc : c ∈ C) {x : ℝ × ℝ}
    (h : cornerSize c (Complex.equivRealProdCLM.symm x) < 1 / 256) :
    mainExtendField (V := V) C x = 0 := by
  have h0 := mainCut_eventually_eq_zero hC (a := 1 / 128) (b := 1 / 64) (by norm_num)
    (by norm_num) hc (h.trans (by norm_num))
  rw [mainExtendField, show hole = profile (1 / 128) (1 / 64) from rfl, h0.eq_of_nhds,
    h0.fderiv_eq, fderiv_fun_const, Pi.zero_apply, smul_zero, jetPull_zero]

/-- Extension from a puncture is zero away from it. -/
theorem cornerExtendField_eq_zero {c : ℝ} {x : ℝ × ℝ}
    (h : ¬cornerSize c (Complex.equivRealProdCLM.symm x) < 1 / 12) :
    cornerExtendField (V := V) C c x = 0 := by
  have h0 := punctureCut_eventually_eq_zero (a := 17 / 256) (b := 9 / 128) (by norm_num)
    (lt_of_lt_of_le (by norm_num) (not_lt.1 h))
  rw [cornerExtendField, show outer = profile (17 / 256) (9 / 128) from rfl, h0.eq_of_nhds,
    h0.fderiv_eq, fderiv_fun_const, Pi.zero_apply, smul_zero, jetPull_zero]

/-- Restriction to a puncture is zero high in its coordinate. -/
theorem cornerRestrictField_eq_zero {c : ℝ} {y : ℝ × ℝ} (h : ¬Real.exp (2 * π * y.2) < 1 / 12) :
    cornerRestrictField (V := V) C c y = 0 := by
  have h0 := endCut_eventually_eq_zero (a := 1 / 32) (b := 1 / 16) (by norm_num)
    (lt_of_lt_of_le (by norm_num) (not_lt.1 h))
  rw [cornerRestrictField, show inner = profile (1 / 32) (1 / 16) from rfl, h0.eq_of_nhds,
    h0.fderiv_eq, fderiv_fun_const, Pi.zero_apply, jetPull_zero]

/-- The points of the strip at a distance from the punctures. -/
def mainRegion (C : Finset ℝ) : Set (ℝ × ℝ) :=
  strip ∩ {x | ∀ c ∈ C, 1 / 256 ≤ cornerSize c (Complex.equivRealProdCLM.symm x)}

/-- That region is measurable. -/
theorem measurableSet_mainRegion (C : Finset ℝ) : MeasurableSet (mainRegion C) := by
  refine (measurableSet_Icc.prod MeasurableSet.univ).inter ?_
  have : {x : ℝ × ℝ | ∀ c ∈ C, 1 / 256 ≤ cornerSize c (Complex.equivRealProdCLM.symm x)} =
      ⋂ c ∈ C, {x | 1 / 256 ≤ cornerSize c (Complex.equivRealProdCLM.symm x)} := by
    ext x; simp
  rw [this]
  exact Finset.measurableSet_biInter C fun c _ =>
    measurableSet_le measurable_const (contDiff_cornerSize c).continuous.measurable

variable (V)

/-- Restriction to the strip is a substitution. -/
theorem exists_isSubstitution_mainRestrict (hC : IsSpaced C) :
    ∃ B : ℝ≥0, IsSubstitution (volume.restrict strip) (puncturedMeasure C) strip id
      (mainRestrictField (V := V) C) 1 B := by
  obtain ⟨W, hW0, hW⟩ := exists_density_le C (δ := 1 / 8) (by norm_num)
  obtain ⟨M, hM⟩ := exists_bound_fderiv_mainCut C (a := 1 / 32) (b := 1 / 16) (by norm_num)
    (by norm_num)
  set H : ℝ := C.card + 1
  have hH : ∀ x, |mainCut inner C x| ≤ H := fun x => by
    have h0 : ∀ c ∈ C, punctureCut inner c x ∈ Icc (0 : ℝ) 1 := fun c _ => profile_mem_Icc _ _ _
    have h1 : ∑ c ∈ C, punctureCut inner c x ≤ C.card := by
      simpa using Finset.sum_le_card_nsmul C _ 1 fun c hc => (h0 c hc).2
    have h2 := Finset.sum_nonneg fun c hc => (h0 c hc).1
    rw [mainCut, abs_le]
    constructor <;> linarith
  refine ⟨(H + 2 * (H * √W) + M).toNNReal, ⟨measurableSet_Icc.prod .univ, aemeasurable_id,
    map_id_main_le C, (stronglyMeasurable_jetPull
      (contDiff_mainCut (contDiff_profile _ _) C).continuous.measurable
      (fun v => (((contDiff_mainCut (contDiff_profile _ _) C).continuous_fderiv
        (by simp)).clm_apply continuous_const).measurable)
      (measurable_const.mul (Complex.measurable_ofReal.comp
        (measurable_scale C).2))).aestronglyMeasurable, ?_⟩⟩
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with x hx
  rw [← norm_toNNReal]
  refine Real.toNNReal_le_toNNReal ((norm_jetPull_le _ _ _).trans ?_)
  refine add_le_add (add_le_add (hH x) (mul_le_mul_of_nonneg_left ?_ zero_le_two)) (hM x hx)
  rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ unscale C x from
    Real.sqrt_nonneg _)]
  by_cases h0 : mainCut inner C x = 0
  · rw [h0, abs_zero, zero_mul]
    positivity
  · refine mul_le_mul (hH x) (Real.sqrt_le_sqrt (hW x fun c hc => not_lt.1 fun hlt => h0 ?_))
      (Real.sqrt_nonneg _) (by positivity)
    exact (mainCut_eventually_eq_zero hC (a := 1 / 32) (b := 1 / 16) (by norm_num) (by norm_num)
      hc (hlt.trans_le (by norm_num))).eq_of_nhds

/-- Extension from the strip is a substitution. -/
theorem exists_isSubstitution_mainExtend (C : Finset ℝ) :
    ∃ c B : ℝ≥0, IsSubstitution (puncturedMeasure C) (volume.restrict strip) (mainRegion C) id
      (mainExtendField (V := V) C) c B := by
  obtain ⟨W, hW0, hW⟩ := exists_density_le C (δ := 1 / 16) (by norm_num)
  obtain ⟨M, hM⟩ := exists_bound_fderiv_mainCut C (a := 1 / 128) (b := 1 / 64) (by norm_num)
    (by norm_num)
  set H : ℝ := C.card + 1
  refine ⟨W.toNNReal, (H + 2 * H + M).toNNReal, ⟨measurableSet_mainRegion C, aemeasurable_id,
    map_id_punctured_le (measurableSet_mainRegion C) fun x hx => ?_,
    (stronglyMeasurable_jetPull (contDiff_mainCut (contDiff_profile _ _) C).continuous.measurable
      (fun v => (measurable_scale C).1.mul (((contDiff_mainCut (contDiff_profile _ _)
        C).continuous_fderiv (by simp)).clm_apply continuous_const).measurable)
      ((Complex.measurable_ofReal.comp (measurable_scale C).1).mul
        measurable_const)).aestronglyMeasurable, ?_⟩⟩
  · rw [Real.coe_toNNReal _ hW0.le]
    exact hW x fun c hc => by norm_num; exact hx.2 c hc
  filter_upwards [ae_restrict_mem (measurableSet_mainRegion C)] with x hx
  rw [← norm_toNNReal]
  refine Real.toNNReal_le_toNNReal ((norm_jetPull_le _ _ _).trans ?_)
  have hH : |mainCut hole C x| ≤ H := by
    have h0 : ∀ c ∈ C, punctureCut hole c x ∈ Icc (0 : ℝ) 1 := fun c _ => profile_mem_Icc _ _ _
    have h1 : ∑ c ∈ C, punctureCut hole c x ≤ C.card := by
      simpa using Finset.sum_le_card_nsmul C _ 1 fun c hc => (h0 c hc).2
    have h2 := Finset.sum_nonneg fun c hc => (h0 c hc).1
    rw [mainCut, abs_le]
    constructor <;> linarith
  obtain ⟨hs, hs1, -⟩ := scale_spec C x
  refine add_le_add (add_le_add hH (mul_le_mul_of_nonneg_left ?_ zero_le_two)) ?_
  · rw [mul_one, Complex.norm_real, Real.norm_of_nonneg hs.le]
    exact (mul_le_of_le_one_right (abs_nonneg _) hs1).trans hH
  · rw [norm_smul, Real.norm_of_nonneg hs.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans (hM x hx.1)

/-- Restriction to the coordinate at a puncture is a substitution. -/
theorem exists_isSubstitution_cornerRestrict (hC : IsSpaced C) (c : C) :
    ∃ B : ℝ≥0, IsSubstitution (volume.restrict strip) (puncturedMeasure C) endRegion
      (holoMap (cornerInv c)) (cornerRestrictField (V := V) C c) 1 B := by
  obtain ⟨W, hW⟩ := exists_density_le_mul_corner hC
  obtain ⟨M, hM⟩ := exists_bound_fderiv_endCut (a := 1 / 32) (b := 1 / 16) (by norm_num)
    (by norm_num)
  have hinvm : Measurable (cornerInv (c : ℝ)) := measurable_const.add ((Complex.measurable_log.comp
    (measurable_const.sub (show Continuous fun w : ℂ => Complex.exp (-(π * Complex.I * w)) by
      fun_prop).measurable)).div_const _)
  have hmap : Measurable (holoMap (cornerInv (c : ℝ))) :=
    Complex.equivRealProdCLM.continuous.measurable.comp
      (hinvm.comp Complex.equivRealProdCLM.symm.continuous.measurable)
  refine ⟨(1 + 2 * √W + M).toNNReal, ⟨(measurableSet_regions c).1, hmap.aemeasurable,
    map_cornerInv_le c.2, (stronglyMeasurable_jetPull
      (contDiff_endCut (contDiff_profile _ _)).continuous.measurable
      (fun v => (((contDiff_endCut (contDiff_profile _ _)).continuous_fderiv
        (by simp)).clm_apply continuous_const).measurable)
      (((measurable_deriv _).comp Complex.equivRealProdCLM.symm.continuous.measurable).mul
        (Complex.measurable_ofReal.comp
          ((measurable_scale C).2.comp hmap)))).aestronglyMeasurable, ?_⟩⟩
  filter_upwards [ae_restrict_mem (measurableSet_regions (c : ℝ)).1] with y hy
  rw [← norm_toNNReal]
  refine Real.toNNReal_le_toNNReal ((norm_jetPull_le _ _ _).trans ?_)
  have hp : |endCut inner y| ≤ 1 := by
    have h := profile_mem_Icc (1 / 32) (1 / 16) (Real.exp (2 * π * y.2))
    exact abs_le.2 ⟨le_trans (by norm_num) h.1, h.2⟩
  refine add_le_add (add_le_add hp (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (norm_nonneg _) hp).trans ?_) zero_le_two))
    (hM y (interior_subset hy.1))
  have hy' := mem_interior_strip_iff.1 hy.1
  have hx := (mapsTo_regions (c : ℝ)).2 hy
  have hd := (hasDerivAt_cornerInv (c := c) hy').deriv
  have hinv := deriv_cornerInv_mul (c := (c : ℝ)) hy'
  rw [← hd] at hinv
  have hx0 : cornerSize c (Complex.equivRealProdCLM.symm (holoMap (cornerInv c) y)) ≠ 0 := by
    rw [holoMap, ContinuousLinearEquiv.symm_apply_apply, cornerSize_cornerInv hy']
    exact (Real.exp_pos _).ne'
  have hb := Real.sqrt_le_sqrt (hW c c.2 _ hx.2 hx0)
  rw [Real.sqrt_mul W.coe_nonneg, Real.sqrt_sq (norm_nonneg _), holoMap,
    ContinuousLinearEquiv.symm_apply_apply] at hb
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ unscale C _ from
    Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq ?_
  rw [mul_left_comm, ← norm_mul, hinv, norm_one, mul_one]

/-- Extension from the coordinate at a puncture is a substitution. -/
theorem exists_isSubstitution_cornerExtend (hC : IsSpaced C) (c : C) :
    ∃ k B : ℝ≥0, IsSubstitution (puncturedMeasure C) (volume.restrict strip) (punctureRegion c)
      (holoMap (cornerMap c)) (cornerExtendField (V := V) C c) k B := by
  obtain ⟨W, hW⟩ := exists_density_le_mul_corner hC
  obtain ⟨M, hM⟩ := exists_bound_fderiv_punctureCut (c : ℝ) (a := 17 / 256) (b := 9 / 128)
    (by norm_num) (by norm_num)
  have he : Measurable fun z : ℂ => cornerExp (c : ℝ) z :=
    (show Continuous fun z : ℂ => cornerExp (c : ℝ) z by simp only [cornerExp]; fun_prop).measurable
  have hκ : Measurable (cornerMap (c : ℝ)) :=
    measurable_const.add (measurable_const.mul
      (Complex.measurable_log.comp (he.sub measurable_const)))
  have hκ' : Measurable (cornerDeriv (c : ℝ)) := he.div (measurable_const.sub he)
  refine ⟨W, (1 + 2 * 1 + M).toNNReal, ⟨(measurableSet_regions c).2,
    (Complex.equivRealProdCLM.continuous.measurable.comp
      (hκ.comp Complex.equivRealProdCLM.symm.continuous.measurable)).aemeasurable,
    map_cornerMap_le fun x hx => hW c c.2 x hx.2 fun h0 => ?_,
    (stronglyMeasurable_jetPull
      (contDiff_punctureCut (contDiff_profile _ _) _).continuous.measurable
      (fun v => (measurable_scale C).1.mul (((contDiff_punctureCut (contDiff_profile _ _)
        _).continuous_fderiv (by simp)).clm_apply continuous_const).measurable)
      ((Complex.measurable_ofReal.comp (measurable_scale C).1).mul
        (hκ'.comp Complex.equivRealProdCLM.symm.continuous.measurable))).aestronglyMeasurable,
    ?_⟩⟩
  · have := exp_im_cornerMap (c := (c : ℝ)) (mem_interior_strip_iff.1 hx.1)
    exact (Real.exp_pos _).ne' (this.trans h0)
  filter_upwards [ae_restrict_mem (measurableSet_regions (c : ℝ)).2] with x hx
  rw [← norm_toNNReal]
  refine Real.toNNReal_le_toNNReal ((norm_jetPull_le _ _ _).trans ?_)
  have hp : |punctureCut outer c x| ≤ 1 := by
    have h := profile_mem_Icc (17 / 256) (9 / 128)
      (cornerSize c (Complex.equivRealProdCLM.symm x))
    exact abs_le.2 ⟨le_trans (by norm_num) h.1, h.2⟩
  obtain ⟨hs, hs1, hs2⟩ := scale_spec C x
  refine add_le_add (add_le_add hp (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (norm_nonneg _) hp).trans ?_) zero_le_two)) ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, scale,
      inv_mul_le_one₀ (show 0 < unscale C x from
        zero_lt_one.trans_le (Real.one_le_sqrt.2 (one_le_puncturedDensity C x))),
      unscale]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_of_le zero_le_one
      (Finset.single_le_sum (f := fun d =>
        ‖cornerDeriv d (Complex.equivRealProdCLM.symm x)‖ ^ 2) (fun d _ => sq_nonneg _) c.2))
  · rw [norm_smul, Real.norm_of_nonneg hs.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans (hM x (interior_subset hx.1))

variable {V} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Restriction to the strip. -/
def mainRestrict (hC : IsSpaced C) :
    Lp (V × V × V) p (puncturedMeasure C) →L[ℝ] Lp (V × V × V) p (volume.restrict strip) :=
  substitution (exists_isSubstitution_mainRestrict V hC).choose_spec

/-- Extension from the strip. -/
def mainExtend (C : Finset ℝ) :
    Lp (V × V × V) p (volume.restrict strip) →L[ℝ] Lp (V × V × V) p (puncturedMeasure C) :=
  substitution (exists_isSubstitution_mainExtend V C).choose_spec.choose_spec

/-- Restriction to the coordinate at a puncture. -/
def cornerRestrict (hC : IsSpaced C) (c : C) :
    Lp (V × V × V) p (puncturedMeasure C) →L[ℝ] Lp (V × V × V) p (volume.restrict strip) :=
  substitution (exists_isSubstitution_cornerRestrict V hC c).choose_spec

/-- Extension from the coordinate at a puncture. -/
def cornerExtend (hC : IsSpaced C) (c : C) :
    Lp (V × V × V) p (volume.restrict strip) →L[ℝ] Lp (V × V × V) p (puncturedMeasure C) :=
  substitution (exists_isSubstitution_cornerExtend V hC c).choose_spec.choose_spec

/-- Almost every point for the punctured measure lies inside the strip. -/
theorem ae_mem_interior (C : Finset ℝ) : ∀ᵐ x ∂puncturedMeasure C, x ∈ interior strip :=
  (withDensity_absolutelyContinuous _ _).ae_le ae_restrict_mem_interior

/-- The values of the restriction to the strip. -/
theorem coeFn_mainRestrict (hC : IsSpaced C) (ξ : Lp (V × V × V) p (puncturedMeasure C)) :
    mainRestrict hC ξ =ᵐ[volume.restrict strip] fun x => mainRestrictField C x (ξ x) := by
  filter_upwards [coeFn_substitution (exists_isSubstitution_mainRestrict V hC).choose_spec ξ,
    ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with x hx hs
  exact hx.trans (indicator_of_mem hs _)

/-- The values of the extension from the strip. -/
theorem coeFn_mainExtend (hC : IsSpaced C) (η : Lp (V × V × V) p (volume.restrict strip)) :
    mainExtend C η =ᵐ[puncturedMeasure C] fun x => mainExtendField C x (η x) := by
  filter_upwards [coeFn_substitution
    (exists_isSubstitution_mainExtend V C).choose_spec.choose_spec η, ae_mem_interior C]
    with x hx hs
  refine hx.trans ?_
  by_cases hA : x ∈ mainRegion C
  · exact indicator_of_mem hA _
  · rw [substitutionFun, indicator_of_notMem hA]
    simp only [mainRegion, mem_inter_iff, interior_subset hs, mem_ofPred_eq, true_and,
      not_forall, not_le] at hA
    obtain ⟨c, hc, hlt⟩ := hA
    rw [mainExtendField_eq_zero hC hc hlt, zero_apply]

/-- The values of the restriction to the coordinate at a puncture. -/
theorem coeFn_cornerRestrict (hC : IsSpaced C) (c : C)
    (ξ : Lp (V × V × V) p (puncturedMeasure C)) :
    cornerRestrict hC c ξ =ᵐ[volume.restrict strip]
      fun y => cornerRestrictField C c y (ξ (holoMap (cornerInv c) y)) := by
  filter_upwards [coeFn_substitution (exists_isSubstitution_cornerRestrict V hC c).choose_spec ξ,
    ae_restrict_mem_interior] with y hy hs
  refine hy.trans ?_
  by_cases hA : y ∈ endRegion
  · exact indicator_of_mem hA _
  · rw [substitutionFun, indicator_of_notMem hA,
      cornerRestrictField_eq_zero fun h => hA ⟨hs, h⟩, zero_apply]

/-- The values of the extension from the coordinate at a puncture. -/
theorem coeFn_cornerExtend (hC : IsSpaced C) (c : C)
    (η : Lp (V × V × V) p (volume.restrict strip)) :
    cornerExtend hC c η =ᵐ[puncturedMeasure C]
      fun x => cornerExtendField C c x (η (holoMap (cornerMap c) x)) := by
  filter_upwards [coeFn_substitution
    (exists_isSubstitution_cornerExtend V hC c).choose_spec.choose_spec η, ae_mem_interior C]
    with x hx hs
  refine hx.trans ?_
  by_cases hA : x ∈ punctureRegion c
  · exact indicator_of_mem hA _
  · rw [substitutionFun, indicator_of_notMem hA,
      cornerExtendField_eq_zero fun h => hA ⟨hs, h⟩, zero_apply]

end Punctured

end FloerAnalysis
