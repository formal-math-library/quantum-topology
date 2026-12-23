/-
Translations with cutoffs between punctured strips.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedSpace
import Canon.Lemmas.FloerAnalysis.GLUA.JetSpace

/-!
# Translations between punctured strips

For finite sets of punctures `C`, `C'`, a height `τ` and a cutoff `χ` of the height, a section on
the first punctured strip is moved up by `τ` and multiplied by `χ`.  This makes sense when, where
`χ` does not vanish, the punctures of `C'` are those of `C` moved by `τ`, and `χ` is constant near
each of them.  The operators that glue polygons along a long neck and cut them apart are of this
form; their bounds depend on the number of punctures and the slope of the cutoff alone.

## Main results

* `FloerAnalysis.Punctured.IsShiftCut`: the condition.
* `FloerAnalysis.Punctured.shiftJets`, `FloerAnalysis.Punctured.shiftValue`: the operators on
  sections and on targets, with `coeFn_shiftJets`, `norm_shiftJets_le` and its companions.
* `FloerAnalysis.Punctured.shiftJets_mem`: the space of sections is preserved.
* `FloerAnalysis.Punctured.shiftJets_shiftJets`, `FloerAnalysis.Punctured.shiftJets_add`,
  `FloerAnalysis.Punctured.shiftJets_one`, with the same for values: composition, sums of
  cutoffs, the identity.
-/

open MeasureTheory Set Filter Topology HeegaardFloer
open scoped Real ContDiff ENNReal NNReal

noncomputable section

namespace FloerAnalysis.Punctured

/-- Translation of the strip by `-τ` in the height. -/
def moveTime (τ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1, x.2 - τ)

/-- The point of `ℂ` of a translated point. -/
theorem symm_moveTime (τ : ℝ) (x : ℝ × ℝ) :
    Complex.equivRealProdCLM.symm (moveTime τ x) =
      Complex.equivRealProdCLM.symm x - τ * Complex.I := by
  apply Complex.ext <;> simp [moveTime, Complex.equivRealProdCLM_symm_apply]

/-- Translation as a change of variable. -/
theorem holoMap_sub_eq (τ : ℝ) : holoMap (fun z => z - τ * Complex.I) = moveTime τ :=
  funext fun x => by rw [holoMap, ← symm_moveTime, ContinuousLinearEquiv.apply_symm_apply]

/-- Translation keeps the measure of the strip. -/
theorem measurePreserving_moveTime (τ : ℝ) :
    MeasurePreserving (moveTime τ) (volume.restrict strip) (volume.restrict strip) := by
  have h : MeasurePreserving (moveTime τ) (volume : Measure (ℝ × ℝ)) volume := by
    have := (MeasurePreserving.id (volume : Measure ℝ)).prod
      (measurePreserving_add_right (volume : Measure ℝ) (-τ))
    rw [← Measure.volume_eq_prod] at this
    simpa [moveTime, Prod.map, sub_eq_add_neg] using! this
  convert h.restrict_preimage (s := strip) (measurableSet_Icc.prod MeasurableSet.univ) using 2
  ext x
  simp [strip, moveTime]

/-- The derivative of the coordinate of a translated puncture. -/
theorem cornerDeriv_moveTime (c τ : ℝ) (x : ℝ × ℝ) :
    cornerDeriv (c - τ) (Complex.equivRealProdCLM.symm (moveTime τ x)) =
      cornerDeriv c (Complex.equivRealProdCLM.symm x) := by
  rw [symm_moveTime, cornerDeriv, cornerDeriv, cornerExp, cornerExp, Complex.ofReal_sub]
  ring_nf

/-- The modulus at a translated puncture. -/
theorem cornerSize_moveTime (c τ : ℝ) (x : ℝ × ℝ) :
    cornerSize (c - τ) (Complex.equivRealProdCLM.symm (moveTime τ x)) =
      cornerSize c (Complex.equivRealProdCLM.symm x) := by
  rw [symm_moveTime, cornerSize, cornerSize, cornerExp, cornerExp, Complex.ofReal_sub]
  ring_nf

/-- The inverse coordinate of a translated puncture. -/
theorem cornerInv_sub (c τ : ℝ) (w : ℂ) :
    cornerInv (c - τ) w = cornerInv c w - τ * Complex.I := by
  rw [cornerInv, cornerInv, Complex.ofReal_sub]
  ring

/-- A cutoff of the height with which a section on the strip without the punctures `C` may be
moved up by `τ` to the strip without the punctures `C'`: where it does not vanish the punctures
correspond, and it is constant near each of them. -/
structure IsShiftCut (C C' : Finset ℝ) (χ : ℝ → ℝ) (τ : ℝ) : Prop where
  isCutoff : GLUA.IsCutoff χ
  eq_near : ∀ c, (c ∈ C' ∨ c - τ ∈ C) → ∀ t, |t - c| < 1 → χ t = χ c
  mem_iff : ∀ c, χ c ≠ 0 → (c ∈ C' ↔ c - τ ∈ C)

variable {C C' C'' : Finset ℝ} {χ χ' χ'' : ℝ → ℝ} {τ τ' : ℝ}

/-- The reverse of a shift. -/
theorem IsShiftCut.symm (h : IsShiftCut C C' χ τ) :
    IsShiftCut C' C (fun t => χ (t + τ)) (-τ) := by
  refine ⟨⟨h.isCutoff.contDiff.comp (contDiff_id.add contDiff_const),
    fun t => h.isCutoff.abs_le_one _, h.isCutoff.exists_slope.imp fun K hK t => ?_⟩,
    fun c hc t ht => ?_, fun c hc => ?_⟩
  · rw [deriv_comp_add_const]
    exact hK _
  · refine h.eq_near (c + τ) ?_ (t + τ) (by simpa using ht)
    rcases hc with hc | hc
    · exact Or.inr (by simpa using hc)
    · exact Or.inl (by simpa using hc)
  · simpa using (h.mem_iff (c + τ) hc).symm

/-- Sums over corresponding punctures agree. -/
theorem IsShiftCut.sum_eq (h : IsShiftCut C C' χ τ) {g : ℝ → ℝ}
    (hg : ∀ c, (c ∈ C' ∨ c - τ ∈ C) → χ c = 0 → g c = 0) :
    ∑ c ∈ C', g c = ∑ d ∈ C, g (d + τ) := by
  classical
  rw [← Finset.sum_image (g := fun d => d + τ) (fun a _ b _ hab => add_right_cancel hab)]
  trans ∑ c ∈ C' ∪ C.image (· + τ), g c
  · refine Finset.sum_subset Finset.subset_union_left fun c hc hn => hg c ?_ ?_
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 ((Finset.mem_union.1 hc).resolve_left hn)
      exact Or.inr (by simpa using hd)
    · by_contra hne
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 ((Finset.mem_union.1 hc).resolve_left hn)
      exact hn ((h.mem_iff _ hne).2 (by simpa using hd))
  · refine (Finset.sum_subset Finset.subset_union_right fun c hc hn => hg c ?_ ?_).symm
    · exact Or.inl ((Finset.mem_union.1 hc).resolve_right hn)
    · by_contra hne
      exact hn (Finset.mem_image.2 ⟨c - τ, (h.mem_iff _ hne).1
        ((Finset.mem_union.1 hc).resolve_right hn), sub_add_cancel _ _⟩)

/-- Near a puncture where the cutoff vanishes it vanishes on a neighbourhood. -/
theorem IsShiftCut.eventually_eq_zero (h : IsShiftCut C C' χ τ) {c : ℝ}
    (hc : c ∈ C' ∨ c - τ ∈ C) (h0 : χ c = 0) {x : ℝ × ℝ}
    (hx : cornerSize c (Complex.equivRealProdCLM.symm x) < 1 / 4) : ∀ᶠ t in 𝓝 x.2, χ t = 0 := by
  have hlt := abs_sub_lt_of_cornerSize_lt hx
  simp only [Complex.equivRealProdCLM_symm_apply] at hlt
  filter_upwards [(isOpen_lt (show Continuous fun t : ℝ => |t - c| by fun_prop)
    continuous_const).mem_nhds (show |x.2 - c| < 1 by
      have : |x.2 - c| < 1 / 4 := by simpa using hlt
      linarith)] with t ht
  rw [h.eq_near c hc t ht, h0]

/-- Where the cutoff does not vanish nearby, an unmatched puncture is far. -/
theorem IsShiftCut.one_fourth_le_cornerSize (h : IsShiftCut C C' χ τ) {x : ℝ × ℝ}
    (hx : x.2 ∈ tsupport χ) {c : ℝ} (hc : c ∈ C') (hd : c - τ ∉ C) :
    1 / 4 ≤ cornerSize c (Complex.equivRealProdCLM.symm x) := by
  by_contra hlt
  have h0 : χ c = 0 := by_contra fun hne => hd ((h.mem_iff c hne).1 hc)
  exact notMem_tsupport_iff_eventuallyEq.2
    (h.eventually_eq_zero (Or.inl hc) h0 (not_le.1 hlt)) hx

/-- Where the cutoff does not vanish nearby, the weight grows by a bounded factor at most. -/
theorem IsShiftCut.density_le (h : IsShiftCut C C' χ τ) {x : ℝ × ℝ} (hx : x.2 ∈ tsupport χ) :
    puncturedDensity C' x ≤ (1 + 9 * C'.card) * puncturedDensity C (moveTime τ x) := by
  classical
  set f : ℝ → ℝ := fun c => ‖cornerDeriv c (Complex.equivRealProdCLM.symm x)‖ ^ 2 with hf
  set g : ℝ → ℝ := fun d =>
    ‖cornerDeriv d (Complex.equivRealProdCLM.symm (moveTime τ x))‖ ^ 2 with hg
  have hfg : ∀ c, f c = g (c - τ) := fun c => by
    simp only [hf, hg, cornerDeriv_moveTime]
  have h1 : ∑ c ∈ C'.filter (fun c => c - τ ∈ C), f c ≤ ∑ d ∈ C, g d := by
    rw [Finset.sum_congr rfl fun c _ => hfg c,
      ← Finset.sum_image (g := fun c => c - τ) (fun a _ b _ hab => sub_left_inj.1 hab)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun _ _ _ => sq_nonneg _
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hd
    exact (Finset.mem_filter.1 hc).2
  have h2 : ∑ c ∈ C'.filter (fun c => ¬c - τ ∈ C), f c ≤ 9 * C'.card := by
    calc _ ≤ ∑ _c ∈ C'.filter (fun c => ¬c - τ ∈ C), (9 : ℝ) := by
            refine Finset.sum_le_sum fun c hc => ?_
            obtain ⟨hc, hd⟩ := Finset.mem_filter.1 hc
            have h0 := norm_cornerDeriv_le (c := c) (δ := 1 / 2) (by norm_num)
              (z := Complex.equivRealProdCLM.symm x)
              ((by norm_num : ((1 : ℝ) / 2) ^ 2 = 1 / 4).trans_le
                (h.one_fourth_le_cornerSize hx hc hd))
            have h3 : (1 : ℝ) + 1 / (1 / 2) = 3 := by norm_num
            rw [h3] at h0
            calc f c ≤ 3 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h0 2
              _ = 9 := by norm_num
      _ ≤ _ := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.card_filter_le _ _))
              (by norm_num)
  have hsum := Finset.sum_filter_add_sum_filter_not C' (fun c => c - τ ∈ C) f
  have hg0 : 0 ≤ ∑ d ∈ C, g d := Finset.sum_nonneg fun _ _ => sq_nonneg _
  show 1 + ∑ c ∈ C', f c ≤ (1 + 9 * (C'.card : ℝ)) * (1 + ∑ d ∈ C, g d)
  nlinarith [Nat.cast_nonneg (α := ℝ) C'.card]

/-- Where the cutoff does not vanish nearby, the two scales are comparable. -/
theorem IsShiftCut.scale_mul_unscale_le (h : IsShiftCut C C' χ τ) {x : ℝ × ℝ}
    (hx : x.2 ∈ tsupport χ) :
    scale C' x * unscale C (moveTime τ x) ≤ √(1 + 9 * C.card) := by
  have hx' : (moveTime τ x).2 ∈ tsupport fun t => χ (t + τ) := by
    rw [show (fun t => χ (t + τ)) = χ ∘ Homeomorph.addRight τ from rfl,
      tsupport_comp_eq_preimage]
    simpa [moveTime] using hx
  have h2 := h.symm.density_le hx'
  rw [show moveTime (-τ) (moveTime τ x) = x by simp [moveTime]] at h2
  have h1 : 0 < puncturedDensity C' x := zero_lt_one.trans_le (one_le_puncturedDensity C' x)
  rw [scale, unscale, unscale, ← div_eq_inv_mul, div_le_iff₀ (Real.sqrt_pos.2 h1),
    ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt h2

/-- The null sets of all these measures are those of the strip. -/
theorem ae_puncturedMeasure (C : Finset ℝ) :
    ae (puncturedMeasure C) = ae ((volume : Measure (ℝ × ℝ)).restrict strip) :=
  le_antisymm (withDensity_absolutelyContinuous _ _).ae_le
    (withDensity_absolutelyContinuous' (measurable_puncturedDensity C).ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun x => (ENNReal.ofReal_pos.2
        (zero_lt_one.trans_le (one_le_puncturedDensity C x))).ne')).ae_le

/-- Two classes agree at almost all translated points. -/
theorem ae_comp_moveTime {β : Type*} {f g : ℝ × ℝ → β} (h : f =ᵐ[puncturedMeasure C] g)
    (C' : Finset ℝ) (τ : ℝ) :
    ∀ᵐ x ∂puncturedMeasure C', f (moveTime τ x) = g (moveTime τ x) := by
  rw [ae_puncturedMeasure]
  rw [EventuallyEq, ae_puncturedMeasure] at h
  exact (measurePreserving_moveTime τ).quasiMeasurePreserving.ae h

/-- The strip where the cutoff does not vanish nearby. -/
def shiftRegion (χ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  strip ∩ Prod.snd ⁻¹' tsupport χ

/-- That set is measurable. -/
theorem measurableSet_shiftRegion (χ : ℝ → ℝ) : MeasurableSet (shiftRegion χ) :=
  (measurableSet_Icc.prod MeasurableSet.univ).inter
    (measurable_snd (isClosed_tsupport _).measurableSet)

/-- Translation carries the measure there to a bounded multiple. -/
theorem IsShiftCut.map_moveTime_le (h : IsShiftCut C C' χ τ) :
    Measure.map (moveTime τ) ((puncturedMeasure C').restrict (shiftRegion χ)) ≤
      (((1 + 9 * C'.card : ℕ) : ℝ≥0) : ℝ≥0∞) • puncturedMeasure C := by
  have hm := measurePreserving_moveTime τ
  refine Measure.le_iff.2 fun s hs => ?_
  rw [Measure.map_apply hm.measurable hs, Measure.restrict_apply (hm.measurable hs),
    Measure.smul_apply, smul_eq_mul, puncturedMeasure, puncturedMeasure,
    withDensity_apply _ ((hm.measurable hs).inter (measurableSet_shiftRegion χ)),
    withDensity_apply _ hs,
    ← lintegral_const_mul _ (measurable_puncturedDensity C).ennreal_ofReal,
    ← hm.setLIntegral_comp_preimage hs
      ((measurable_puncturedDensity C).ennreal_ofReal.const_mul _)]
  refine (setLIntegral_mono' ((hm.measurable hs).inter (measurableSet_shiftRegion χ))
    fun x hx => ?_).trans (lintegral_mono_set inter_subset_left)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((h.density_le hx.2.2).trans_eq ?_)
  push_cast
  rfl

section Operators

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The shift on scaled jets. -/
def shiftField (C C' : Finset ℝ) (χ : ℝ → ℝ) (τ : ℝ) (x : ℝ × ℝ) :
    (V × V × V) →L[ℝ] V × V × V :=
  jetPull (χ x.2) (scale C' x • deriv χ x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (scale C' x * (unscale C (moveTime τ x) : ℂ))

/-- The shift on values of the equation. -/
def shiftValueField (C C' : Finset ℝ) (χ : ℝ → ℝ) (τ : ℝ) (x : ℝ × ℝ) : V →L[ℝ] V :=
  (χ x.2 * (scale C' x * unscale C (moveTime τ x))) • ContinuousLinearMap.id ℝ V

/-- The differential of a function of the height. -/
theorem hasFDerivAt_comp_snd (h : Differentiable ℝ χ) (x : ℝ × ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ => χ z.2) (deriv χ x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  refine ((h x.2).hasDerivAt.comp_hasFDerivAt x hasFDerivAt_snd).congr_fderiv ?_
  ext <;> simp

/-- The cutoff and its derivative vanish off the region. -/
theorem eq_zero_of_notMem {t : ℝ} (ht : t ∉ tsupport χ) :
    χ t = 0 ∧ deriv χ t = 0 := by
  have hz := notMem_tsupport_iff_eventuallyEq.1 ht
  exact ⟨hz.eq_of_nhds, by rw [hz.deriv_eq]; exact deriv_const _ _⟩

/-- The shift vanishes off the region. -/
theorem shiftField_eq_zero {x : ℝ × ℝ}
    (hx : x.2 ∉ tsupport χ) :
    shiftField (V := V) C C' χ τ x = 0 ∧ shiftValueField (V := V) C C' χ τ x = 0 := by
  obtain ⟨h0, h1⟩ := eq_zero_of_notMem hx
  refine ⟨?_, ?_⟩
  · rw [shiftField, h0, h1, zero_smul, smul_zero, jetPull_zero]
  · rw [shiftValueField, h0, zero_mul, zero_smul]

variable (V) in
/-- The shift of sections is a substitution with bound given by the slope. -/
theorem IsShiftCut.isSubstitution (h : IsShiftCut C C' χ τ) {K : ℝ}
    (hK : ∀ t, |deriv χ t| ≤ K) :
    IsSubstitution (puncturedMeasure C') (puncturedMeasure C) (shiftRegion χ) (moveTime τ)
      (shiftField (V := V) C C' χ τ) ((1 + 9 * C'.card : ℕ) : ℝ≥0)
      (1 + 2 * √(1 + 9 * C.card) + K).toNNReal := by
  have hm := (measurePreserving_moveTime τ).measurable
  refine ⟨measurableSet_shiftRegion χ, hm.aemeasurable, h.map_moveTime_le,
    (stronglyMeasurable_jetPull (h.isCutoff.contDiff.continuous.measurable.comp measurable_snd)
      (fun v => (measurable_scale C').1.mul
        (((measurable_deriv χ).comp measurable_snd).mul measurable_const))
      ((Complex.measurable_ofReal.comp (measurable_scale C').1).mul
        (Complex.measurable_ofReal.comp ((measurable_scale C).2.comp hm)))).aestronglyMeasurable,
    ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_shiftRegion χ)] with x hx
  rw [← norm_toNNReal]
  refine Real.toNNReal_le_toNNReal ((norm_jetPull_le _ _ _).trans ?_)
  obtain ⟨hs, hs1, -⟩ := scale_spec C' x
  have hu : 0 ≤ unscale C (moveTime τ x) := Real.sqrt_nonneg _
  refine add_le_add (add_le_add (h.isCutoff.abs_le_one _)
    (mul_le_mul_of_nonneg_left ?_ zero_le_two)) ?_
  · rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs.le,
      Real.norm_of_nonneg hu]
    exact (mul_le_of_le_one_left (mul_nonneg hs.le hu) (h.isCutoff.abs_le_one _)).trans
      (h.scale_mul_unscale_le hx.2)
  · rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.le, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (by positivity) hs1).trans ?_
    exact (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)).trans
      (hK _)

variable (V) in
/-- The shift of values is a substitution. -/
theorem IsShiftCut.isSubstitution_value (h : IsShiftCut C C' χ τ) :
    IsSubstitution (puncturedMeasure C') (puncturedMeasure C) (shiftRegion χ) (moveTime τ)
      (shiftValueField (V := V) C C' χ τ) ((1 + 9 * C'.card : ℕ) : ℝ≥0)
      (√(1 + 9 * C.card)).toNNReal := by
  have hm := (measurePreserving_moveTime τ).measurable
  refine ⟨measurableSet_shiftRegion χ, hm.aemeasurable, h.map_moveTime_le,
    (((h.isCutoff.contDiff.continuous.measurable.comp measurable_snd).mul
      ((measurable_scale C').1.mul ((measurable_scale C).2.comp hm))).stronglyMeasurable.smul_const
        _).aestronglyMeasurable, ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_shiftRegion χ)] with x hx
  rw [← norm_toNNReal]
  refine Real.toNNReal_le_toNNReal ?_
  rw [shiftValueField, norm_smul, Real.norm_eq_abs, abs_mul]
  have hu : 0 ≤ scale C' x * unscale C (moveTime τ x) :=
    mul_nonneg (scale_spec C' x).1.le (Real.sqrt_nonneg _)
  rw [abs_of_nonneg hu]
  exact (mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le).trans
    ((mul_le_of_le_one_left hu (h.isCutoff.abs_le_one _)).trans (h.scale_mul_unscale_le hx.2))

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A section moved up by `τ` and cut off. -/
def shiftJets (h : IsShiftCut C C' χ τ) :
    Lp (V × V × V) p (puncturedMeasure C) →L[ℝ] Lp (V × V × V) p (puncturedMeasure C') :=
  substitution (h.isSubstitution V h.isCutoff.exists_slope.choose_spec)

/-- A value of the equation moved up by `τ`, rescaled and cut off. -/
def shiftValue (h : IsShiftCut C C' χ τ) :
    Lp V p (puncturedMeasure C) →L[ℝ] Lp V p (puncturedMeasure C') :=
  substitution (h.isSubstitution_value V)

/-- The values of a moved section. -/
theorem coeFn_shiftJets (h : IsShiftCut C C' χ τ)
    (ξ : Lp (V × V × V) p (puncturedMeasure C)) :
    shiftJets h ξ =ᵐ[puncturedMeasure C']
      fun x => shiftField C C' χ τ x (ξ (moveTime τ x)) := by
  filter_upwards [coeFn_substitution (h.isSubstitution V h.isCutoff.exists_slope.choose_spec) ξ,
    ae_mem_interior C'] with x hx hs
  refine hx.trans ?_
  by_cases hA : x ∈ shiftRegion χ
  · exact indicator_of_mem hA _
  · rw [substitutionFun, indicator_of_notMem hA,
      (shiftField_eq_zero fun ht => hA ⟨interior_subset hs, ht⟩).1, zero_apply]

/-- The values of a moved value of the equation. -/
theorem coeFn_shiftValue (h : IsShiftCut C C' χ τ) (f : Lp V p (puncturedMeasure C)) :
    shiftValue h f =ᵐ[puncturedMeasure C']
      fun x => shiftValueField C C' χ τ x (f (moveTime τ x)) := by
  filter_upwards [coeFn_substitution (h.isSubstitution_value V) f, ae_mem_interior C']
    with x hx hs
  refine hx.trans ?_
  by_cases hA : x ∈ shiftRegion χ
  · exact indicator_of_mem hA _
  · rw [substitutionFun, indicator_of_notMem hA,
      (shiftField_eq_zero fun ht => hA ⟨interior_subset hs, ht⟩).2, zero_apply]

/-- A power with exponent in `[0, 1]` of a number at least one is at most that number. -/
theorem natCast_rpow_le (n : ℕ) :
    (((1 + n : ℕ) : ℝ≥0) : ℝ) ^ (1 / p).toReal ≤ 1 + n := by
  push_cast
  refine Real.rpow_le_self_of_one_le (le_add_of_nonneg_right n.cast_nonneg) ?_
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using Fact.out (p := 1 ≤ p))

/-- **The bound of a moved section depends on the slope alone.** -/
theorem norm_shiftJets_le (h : IsShiftCut C C' χ τ) {K : ℝ} (hK : ∀ t, |deriv χ t| ≤ K) :
    ‖shiftJets (V := V) (p := p) h‖ ≤
      (1 + 2 * √(1 + 9 * C.card) + K) * (1 + 9 * C'.card) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ?_
  have he : shiftJets h ξ = substitution (h.isSubstitution V hK) ξ := by
    refine Lp.ext ?_
    filter_upwards [coeFn_substitution (h.isSubstitution V hK) ξ,
      coeFn_substitution (h.isSubstitution V h.isCutoff.exists_slope.choose_spec) ξ] with x h1 h2
    exact h2.trans h1.symm
  rw [he]
  refine (ContinuousLinearMap.le_of_opNorm_le _ (LinearMap.mkContinuous_norm_le _
    (by positivity) _) _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [Real.coe_toNNReal _ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by simpa using natCast_rpow_le (p := p) (9 * C'.card))
    (by positivity)

/-- The bound of a moved value of the equation. -/
theorem norm_shiftValue_le (h : IsShiftCut C C' χ τ) :
    ‖shiftValue (V := V) (p := p) h‖ ≤ √(1 + 9 * C.card) * (1 + 9 * C'.card) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  show ‖substitution (h.isSubstitution_value V) f‖ ≤ _
  refine (ContinuousLinearMap.le_of_opNorm_le _ (LinearMap.mkContinuous_norm_le _
    (by positivity) _) _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [Real.coe_toNNReal _ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by simpa using natCast_rpow_le (p := p) (9 * C'.card))
    (by positivity)

/-- Multiples of a change of variable. -/
theorem smul_jetPull (a h : ℝ) (L : ℝ × ℝ →L[ℝ] ℝ) (c : ℂ) :
    a • jetPull (V := V) h L c = jetPull (a * h) (a • L) c := by
  refine ContinuousLinearMap.ext fun j => ?_
  simp only [smul_apply, jetPull_apply, Prod.smul_mk, smul_add, smul_smul, smul_eq_mul]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> module

/-- The cutoff away from the punctures is carried along. -/
theorem IsShiftCut.mainCut_mul (h : IsShiftCut C C' χ τ) {a b : ℝ} (hab : a < b)
    (hb : b ≤ 1 / 4) (x : ℝ × ℝ) :
    mainCut (profile a b) C' x * χ x.2 = χ x.2 * mainCut (profile a b) C (moveTime τ x) := by
  have hs := h.sum_eq (g := fun c => punctureCut (profile a b) c x * χ x.2) fun c hc h0 => by
    by_cases hlt : cornerSize c (Complex.equivRealProdCLM.symm x) < 1 / 4
    · simp [(h.eventually_eq_zero hc h0 hlt).self_of_nhds]
    · simp [punctureCut, profile_of_ge hab (hb.trans (not_lt.1 hlt))]
  have he : ∀ d, punctureCut (profile a b) (d + τ) x =
      punctureCut (profile a b) d (moveTime τ x) := fun d => by
    rw [punctureCut, punctureCut, ← cornerSize_moveTime (d + τ) τ, add_sub_cancel_right]
  simp only [he] at hs
  rw [mainCut, mainCut, sub_mul, one_mul, Finset.sum_mul, hs, ← Finset.sum_mul]
  ring

variable [CompleteSpace V] {R : Submodule ℝ V}

/-- **The space of sections is preserved.** -/
theorem shiftJets_mem (h : IsShiftCut C C' χ τ) (hC : IsSpaced C) (hC' : IsSpaced C')
    {ξ : Lp (V × V × V) p (puncturedMeasure C)} (hξ : ξ ∈ puncturedSpace R hC p) :
    shiftJets h ξ ∈ puncturedSpace R hC' p := by
  obtain ⟨hmain, hcorner⟩ := mem_puncturedSpace.1 hξ
  have hχd : Differentiable ℝ χ := h.isCutoff.contDiff.differentiable (by simp)
  have hae := coeFn_shiftJets h ξ
  rw [EventuallyEq, ae_puncturedMeasure] at hae
  refine mem_puncturedSpace.2 ⟨?_, fun c => ?_⟩
  · refine mem_stripBoundarySpace_transfer hmain (T := fun z => z - τ * Complex.I)
      (S := fun z => z + τ * Complex.I) (differentiableOn_id.sub_const _)
      (differentiableOn_id.add_const _) (fun z hz => by simpa [complexStrip] using hz)
      (fun z hz => by simpa [complexStrip] using hz) (fun z _ => sub_add_cancel _ _)
      (fun z _ => add_sub_cancel_right _ _) (O := univ) isOpen_univ ?_ ?_ ?_
      (H := fun x => χ x.2) (h.isCutoff.contDiff.comp contDiff_snd) (subset_univ _) ?_
    · rw [holoMap_sub_eq]
      exact (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
    · rw [holoMap_sub_eq]
      exact fun x hx => ⟨hx.2.1, trivial⟩
    · rw [holoMap_sub_eq]
      exact fun x _ hx => hx
    filter_upwards [coeFn_mainRestrict hC' (shiftJets h ξ), hae,
      (measurePreserving_moveTime τ).quasiMeasurePreserving.ae (coeFn_mainRestrict hC ξ)]
      with x hx hx' hy
    rw [hx, hx', holoMap_sub_eq, hy, mainRestrictField, mainRestrictField, shiftField,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      jetPull_comp_unscale (scale_spec C' x).2.2, jetPull_comp,
      (hasFDerivAt_comp_snd hχd x).fderiv, ((hasDerivAt_id _).sub_const _).deriv]
    have hm := contDiff_mainCut (P := inner) (contDiff_profile _ _)
    have hev := fun z => h.mainCut_mul (a := 1 / 32) (b := 1 / 16) (by norm_num) (by norm_num) z
    have h1 := (((hm C').differentiable (by simp)) x).hasFDerivAt.fun_mul
      (hasFDerivAt_comp_snd hχd x)
    have hmove : HasFDerivAt (moveTime τ) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) x := by
      rw [show moveTime τ = fun z => z - (0, τ) from
        funext fun z => Prod.ext (sub_zero z.1).symm rfl]
      exact (hasFDerivAt_id x).sub_const _
    have hm2 : HasFDerivAt (fun z => mainCut inner C (moveTime τ z))
        (fderiv ℝ (mainCut inner C) (moveTime τ x)) x := by
      simpa [Function.comp_def] using
        (((hm C).differentiable (by simp)) (moveTime τ x)).hasFDerivAt.comp x hmove
    have h2 := (hasFDerivAt_comp_snd hχd x).fun_mul hm2
    have hd := h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun z => hev z))
    simp only [one_mul]
    have hpm : planeMul 1 = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
      ContinuousLinearMap.ext fun v => by simp
    simp only [hpm, ContinuousLinearMap.comp_id]
    rw [show mainCut inner C' x * χ x.2 = _ from hev x, show inner = profile (1 / 32) (1 / 16)
      from rfl] at *
    rw [hd]
  · by_cases h0 : χ c = 0
    · have hz : cornerRestrict hC' c (shiftJets h ξ) = 0 := by
        refine Lp.ext ?_
        filter_upwards [coeFn_cornerRestrict hC' c (shiftJets h ξ), ae_restrict_mem_interior,
          ae_comp_holoMap (T := cornerInv (c : ℝ)) (S := cornerMap (c : ℝ))
            (fun z hz => (hasDerivAt_cornerMap hz).differentiableAt.differentiableWithinAt)
            mapsTo_cornerInv cornerMap_cornerInv hae,
          Lp.coeFn_zero (V × V × V) p (volume.restrict strip)] with y hy hs hy' hz
        rw [hy, hz, Pi.zero_apply]
        by_cases hA : Real.exp (2 * π * y.2) < 1 / 12
        · rw [hy', (shiftField_eq_zero (notMem_tsupport_iff_eventuallyEq.2
            (h.eventually_eq_zero (Or.inl c.2) h0 ?_))).1, zero_apply, map_zero]
          rw [cornerSize_holoMap_cornerInv hs]
          linarith
        · rw [cornerRestrictField_eq_zero hA, zero_apply]
      rw [hz]
      exact zero_mem _
    · have hd : (c : ℝ) - τ ∈ C := (h.mem_iff c h0).1 c.2
      have he : cornerRestrict hC' c (shiftJets h ξ) =
          χ c • cornerRestrict hC ⟨_, hd⟩ ξ := by
        refine Lp.ext ?_
        filter_upwards [coeFn_cornerRestrict hC' c (shiftJets h ξ), ae_restrict_mem_interior,
          ae_comp_holoMap (T := cornerInv (c : ℝ)) (S := cornerMap (c : ℝ))
            (fun z hz => (hasDerivAt_cornerMap hz).differentiableAt.differentiableWithinAt)
            mapsTo_cornerInv cornerMap_cornerInv hae,
          coeFn_cornerRestrict hC ⟨_, hd⟩ ξ, Lp.coeFn_smul (χ c) (cornerRestrict hC ⟨_, hd⟩ ξ)]
          with y hy hs hy' hy'' hsm
        rw [hy, hsm, Pi.smul_apply, hy'']
        by_cases hA : Real.exp (2 * π * y.2) < 1 / 12
        · set x := holoMap (cornerInv (c : ℝ)) y with hx
          have hnear : |x.2 - c| < 1 := by
            have := abs_sub_lt_of_cornerSize_lt (c := (c : ℝ))
              (z := Complex.equivRealProdCLM.symm x)
               (by rw [hx, cornerSize_holoMap_cornerInv hs]; linarith)
            simp only [Complex.equivRealProdCLM_symm_apply] at this
            have h4 : |x.2 - c| < 1 / 4 := by simpa using this
            linarith
          have hev : χ =ᶠ[𝓝 x.2] fun _ => χ c := by
            filter_upwards [(isOpen_lt (show Continuous fun t : ℝ => |t - c| by fun_prop)
              continuous_const).mem_nhds hnear] with t ht
            exact h.eq_near c (Or.inl c.2) t ht
          have hmv : holoMap (cornerInv ((c : ℝ) - τ)) y = moveTime τ x := by
            rw [hx, ← holoMap_sub_eq, holoMap, holoMap, holoMap,
              ContinuousLinearEquiv.symm_apply_apply, cornerInv_sub]
          have hder : deriv (cornerInv ((c : ℝ) - τ)) (Complex.equivRealProdCLM.symm y) =
              deriv (cornerInv (c : ℝ)) (Complex.equivRealProdCLM.symm y) := by
            rw [show cornerInv ((c : ℝ) - τ) = fun w => cornerInv (c : ℝ) w - τ * Complex.I from
              funext fun w => cornerInv_sub _ _ w, deriv_sub_const]
          rw [hy', cornerRestrictField, cornerRestrictField, shiftField, hev.deriv_eq,
            hev.eq_of_nhds, deriv_const, zero_smul, smul_zero, ← hx, hmv, hder,
            ← ContinuousLinearMap.comp_apply, ← smul_apply, smul_jetPull,
            show (0 : ℝ × ℝ →L[ℝ] ℝ) = scale C' x • (0 : ℝ × ℝ →L[ℝ] ℝ) from
              (smul_zero _).symm, jetPull_comp_unscale (scale_spec C' x).2.2]
          simp [mul_comm]
        · rw [cornerRestrictField_eq_zero hA, cornerRestrictField_eq_zero hA, zero_apply,
            zero_apply, smul_zero]
      rw [he]
      exact Submodule.smul_mem _ _ (hcorner _)

omit [CompleteSpace V] in
/-- **Composition of two shifts.** -/
theorem shiftJets_shiftJets (h : IsShiftCut C C' χ τ) (h' : IsShiftCut C' C'' χ' τ')
    (h'' : IsShiftCut C C'' (fun t => χ' t * χ (t - τ')) (τ + τ'))
    (ξ : Lp (V × V × V) p (puncturedMeasure C)) :
    shiftJets h' (shiftJets h ξ) = shiftJets h'' ξ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_shiftJets h' (shiftJets h ξ),
    ae_comp_moveTime (coeFn_shiftJets h ξ) C'' τ', coeFn_shiftJets h'' ξ] with x hx hy hz
  rw [hx, hy, hz, ← ContinuousLinearMap.comp_apply, shiftField, shiftField, shiftField]
  have hm : moveTime τ (moveTime τ' x) = moveTime (τ + τ') x := by
    simp [moveTime, sub_sub, add_comm τ]
  have hd : deriv (fun t => χ' t * χ (t - τ')) x.2 =
      deriv χ' x.2 * χ (x.2 - τ') + χ' x.2 * deriv χ (x.2 - τ') := by
    have h1 := ((h'.isCutoff.contDiff.differentiable (by simp)) x.2).hasDerivAt
    have h2 := (((h.isCutoff.contDiff.differentiable (by simp)) (x.2 - τ')).hasDerivAt).comp x.2
      ((hasDerivAt_id x.2).sub_const τ')
    simpa [Function.comp_def, Pi.mul_def] using (h1.mul h2).deriv
  rw [jetPull_comp, hm, hd]
  congr 1
  obtain ⟨-, -, hσ⟩ := scale_spec C' (moveTime τ' x)
  congr 1
  · refine ContinuousLinearMap.ext fun v => ?_
    have hv : (planeMul ((scale C'' x : ℂ) * (unscale C' (moveTime τ' x) : ℂ)) v).2 =
        scale C'' x * unscale C' (moveTime τ' x) * v.2 := by
      simp [mul_comm]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      smul_eq_mul, hv]
    rw [show (moveTime τ' x).2 = x.2 - τ' from rfl]
    linear_combination (χ' x.2 * deriv χ (x.2 - τ') * scale C'' x * v.2) * hσ
  · have hσ' : (scale C' (moveTime τ' x) : ℂ) * unscale C' (moveTime τ' x) = 1 := by
      exact_mod_cast hσ
    linear_combination ((scale C'' x : ℂ) * unscale C (moveTime (τ + τ') x)) * hσ'

omit [CompleteSpace V] in
/-- Shifts by the same height add up with their cutoffs. -/
theorem shiftJets_add (h : IsShiftCut C C' χ τ) (h' : IsShiftCut C C' χ' τ)
    (h'' : IsShiftCut C C' (fun t => χ t + χ' t) τ)
    (ξ : Lp (V × V × V) p (puncturedMeasure C)) :
    shiftJets h ξ + shiftJets h' ξ = shiftJets h'' ξ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_shiftJets h ξ, coeFn_shiftJets h' ξ, coeFn_shiftJets h'' ξ,
    Lp.coeFn_add (shiftJets h ξ) (shiftJets h' ξ)] with x h1 h2 h3 h4
  rw [h4, Pi.add_apply, h1, h2, h3, ← add_apply]
  congr 1
  rw [shiftField, shiftField, shiftField,
    deriv_fun_add ((h.isCutoff.contDiff.differentiable (by simp)) _)
      ((h'.isCutoff.contDiff.differentiable (by simp)) _)]
  refine ContinuousLinearMap.ext fun j => ?_
  simp only [add_apply, jetPull_apply, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul,
    Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> module

omit [CompleteSpace V] in
/-- The shift by zero with the constant cutoff one is the identity. -/
theorem shiftJets_one (h : IsShiftCut C C (fun _ => 1) 0)
    (ξ : Lp (V × V × V) p (puncturedMeasure C)) : shiftJets h ξ = ξ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_shiftJets h ξ] with x hx
  have h1 : (scale C x : ℂ) * unscale C x = 1 := by exact_mod_cast (scale_spec C x).2.2
  simp [hx, shiftField, moveTime, h1, jetPull_one]

omit [CompleteSpace V] in
/-- Composition of two shifts of values of the equation. -/
theorem shiftValue_shiftValue (h : IsShiftCut C C' χ τ) (h' : IsShiftCut C' C'' χ' τ')
    (h'' : IsShiftCut C C'' (fun t => χ' t * χ (t - τ')) (τ + τ'))
    (f : Lp V p (puncturedMeasure C)) :
    shiftValue h' (shiftValue h f) = shiftValue h'' f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_shiftValue h' (shiftValue h f),
    ae_comp_moveTime (coeFn_shiftValue h f) C'' τ', coeFn_shiftValue h'' f] with x hx hy hz
  have hm : moveTime τ (moveTime τ' x) = moveTime (τ + τ') x := by
    simp [moveTime, sub_sub, add_comm τ]
  rw [hx, hy, hz, hm]
  simp only [shiftValueField, smul_apply, ContinuousLinearMap.id_apply, smul_smul, hm]
  congr 1
  rw [show (moveTime τ' x).2 = x.2 - τ' from rfl]
  linear_combination (χ' x.2 * χ (x.2 - τ') * scale C'' x * unscale C (moveTime (τ + τ') x)) *
    (scale_spec C' (moveTime τ' x)).2.2

omit [CompleteSpace V] in
/-- Shifts of values by the same height add up with their cutoffs. -/
theorem shiftValue_add (h : IsShiftCut C C' χ τ) (h' : IsShiftCut C C' χ' τ)
    (h'' : IsShiftCut C C' (fun t => χ t + χ' t) τ) (f : Lp V p (puncturedMeasure C)) :
    shiftValue h f + shiftValue h' f = shiftValue h'' f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_shiftValue h f, coeFn_shiftValue h' f, coeFn_shiftValue h'' f,
    Lp.coeFn_add (shiftValue h f) (shiftValue h' f)] with x h1 h2 h3 h4
  rw [h4, Pi.add_apply, h1, h2, h3]
  simp [shiftValueField, add_mul, add_smul]

omit [CompleteSpace V] in
/-- The shift of values by zero with the constant cutoff one is the identity. -/
theorem shiftValue_one (h : IsShiftCut C C (fun _ => 1) 0) (f : Lp V p (puncturedMeasure C)) :
    shiftValue h f = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_shiftValue h f] with x hx
  simp [hx, shiftValueField, moveTime, (scale_spec C x).2.2]

end Operators

end FloerAnalysis.Punctured
