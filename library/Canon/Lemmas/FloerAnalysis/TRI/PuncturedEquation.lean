/-
The equation on the punctured strip is smooth in the parameters and the section.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.PointwiseOperator
import Canon.Lemmas.FloerAnalysis.TR.StripMapSmooth
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedPieces

/-!
# Smoothness of the equation on the punctured strip

For coefficients with uniform fibre bounds the map
`(c, ξ) ↦ σ (∂ξ/∂s + a (·, c, ξ) ∂ξ/∂t + b (·, c, ξ))` on the parameters and the sections with
values in the ball is smooth into `L^p` of the punctured measure, `2 < p < ∞`, and its derivative
is the pointwise one on stored jets.  The superposition theorems are applied over the strip
without the punctures as a space of its own, where the leading coefficient and the pieces of the
term of order zero are families with bounded derivatives.

## Main definitions

* `FloerAnalysis.Punctured.combine`: from the values of the pieces back to one value.

## Main results

* `FloerAnalysis.Punctured.isOpen_puncturedDomain`.
* `FloerAnalysis.Punctured.contDiffOn_puncturedMap`, `FloerAnalysis.Punctured.puncturedMap_ae`,
  `FloerAnalysis.Punctured.fderiv_puncturedMap_ae`: smoothness, value and derivative.
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open scoped Real ENNReal NNReal ContDiff Topology BoundedContinuousFunction

noncomputable section

namespace FloerAnalysis.Punctured

variable {C : Finset ℝ}

/-! ### The strip without the punctures as a measure space -/

/-- The punctured measure on the strip without the punctures. -/
abbrev domainMeasure (C : Finset ℝ) : Measure (puncturedStrip C) :=
  (puncturedMeasure C).comap Subtype.val

/-- The inclusion preserves the measure. -/
theorem measurePreserving_coe (C : Finset ℝ) :
    MeasurePreserving (Subtype.val : puncturedStrip C → ℝ × ℝ) (domainMeasure C)
      (puncturedMeasure C) := by
  refine ⟨measurable_subtype_coe, ?_⟩
  rw [domainMeasure, map_comap_subtype_coe (measurableSet_puncturedStrip C),
    Measure.restrict_eq_self_of_ae_mem (ae_mem_puncturedStrip C)]

open Classical in
/-- A retraction of the plane to the strip without the punctures. -/
def retract (C : Finset ℝ) (x : ℝ × ℝ) : puncturedStrip C :=
  if h : x ∈ puncturedStrip C then ⟨x, h⟩
  else ⟨(1 / 2, 0), interior_strip_subset (mem_interior_strip_iff.2
    (by norm_num [complexStrip, Complex.equivRealProdCLM_symm_apply]))⟩

/-- The retraction fixes the strip without the punctures. -/
theorem retract_coe (x : puncturedStrip C) : retract C x = x := by
  rw [retract, dif_pos x.2]

/-- The retraction preserves the measure. -/
theorem measurePreserving_retract (C : Finset ℝ) :
    MeasurePreserving (retract C) (puncturedMeasure C) (domainMeasure C) := by
  classical
  have hm : Measurable (retract C) :=
    Measurable.dite measurable_id measurable_const (measurableSet_puncturedStrip C)
  refine ⟨hm, ?_⟩
  conv_lhs => rw [← (measurePreserving_coe C).map_eq]
  rw [Measure.map_map hm measurable_subtype_coe,
    show retract C ∘ Subtype.val = id from funext retract_coe, Measure.map_id]

/-- A property of almost every point of the strip holds at almost every point of the space. -/
theorem ae_domain {Q : ℝ × ℝ → Prop} (h : ∀ᵐ x ∂puncturedMeasure C, Q x) :
    ∀ᵐ x : puncturedStrip C ∂domainMeasure C, Q x :=
  (measurePreserving_coe C).quasiMeasurePreserving.tendsto_ae.eventually h

/-- A property of almost every point of the space holds at almost every point of the strip. -/
theorem ae_of_domain {Q : puncturedStrip C → Prop} (h : ∀ᵐ x ∂domainMeasure C, Q x) :
    ∀ᵐ x ∂puncturedMeasure C, ∀ hx : x ∈ puncturedStrip C, Q ⟨x, hx⟩ := by
  filter_upwards [(measurePreserving_retract C).quasiMeasurePreserving.tendsto_ae.eventually h]
    with x hx hxS
  rwa [show retract C x = ⟨x, hxS⟩ from retract_coe ⟨x, hxS⟩] at hx

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Maps of the strip as maps of the space. -/
def pullLp : Lp F p (puncturedMeasure C) →L[ℝ] Lp F p (domainMeasure C) :=
  (Lp.compMeasurePreservingₗᵢ ℝ Subtype.val (measurePreserving_coe C)).toContinuousLinearMap

/-- The values of a pulled back map. -/
theorem coeFn_pullLp (f : Lp F p (puncturedMeasure C)) :
    pullLp f =ᵐ[domainMeasure C] fun x => f x :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_coe C)

/-- Maps of the space as maps of the strip. -/
def pushLp : Lp F p (domainMeasure C) →L[ℝ] Lp F p (puncturedMeasure C) :=
  (Lp.compMeasurePreservingₗᵢ ℝ (retract C) (measurePreserving_retract C)).toContinuousLinearMap

/-- The values of a map pushed to the strip. -/
theorem coeFn_pushLp (f : Lp F p (domainMeasure C)) :
    ∀ᵐ x ∂puncturedMeasure C, ∀ hx : x ∈ puncturedStrip C, pushLp f x = f ⟨x, hx⟩ := by
  filter_upwards [Lp.coeFn_compMeasurePreserving f (measurePreserving_retract C)] with x hx hxS
  rw [← show retract C x = ⟨x, hxS⟩ from retract_coe ⟨x, hxS⟩]
  exact hx

/-! ### Sections as continuous maps of the space -/

variable {d : ℕ} {hC : IsSpaced C} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The sections as bounded continuous maps of the strip without the punctures. -/
def sectionEval (hp : 2 < p) (hp' : p ≠ ⊤) :
    PuncturedSections d hC p →L[ℝ] puncturedStrip C →ᵇ (Fin d → ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun ξ => BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x : puncturedStrip C => rep ξ x)
        (continuousOn_iff_continuous_domRestrict.1 (continuousOn_rep ξ))
        ((exists_norm_rep_le hp hp').choose * ‖ξ‖)
        fun x => (exists_norm_rep_le hp hp').choose_spec.2 ξ x
      map_add' := fun ξ η =>
        BoundedContinuousFunction.ext fun x => congrFun (map_add rep ξ η) (x : ℝ × ℝ)
      map_smul' := fun r ξ =>
        BoundedContinuousFunction.ext fun x => congrFun (map_smul rep r ξ) (x : ℝ × ℝ) }
    (exists_norm_rep_le (d := d) (hC := hC) hp hp').choose fun ξ =>
      (BoundedContinuousFunction.norm_le (mul_nonneg (exists_norm_rep_le hp hp').choose_spec.1
        (norm_nonneg ξ))).2 fun x => (exists_norm_rep_le hp hp').choose_spec.2 ξ x

/-- The values of a section as a continuous map. -/
theorem sectionEval_apply (hp : 2 < p) (hp' : p ≠ ⊤) (ξ : PuncturedSections d hC p)
    (x : puncturedStrip C) : sectionEval hp hp' ξ x = rep ξ x :=
  rfl

/-- The bound of a section as a continuous map bounds the representative. -/
theorem norm_rep_le_sectionEval (hp : 2 < p) (hp' : p ≠ ⊤) (ξ : PuncturedSections d hC p)
    (x : ℝ × ℝ) : ‖rep ξ x‖ ≤ ‖sectionEval hp hp' ξ‖ := by
  by_cases hx : x ∈ puncturedStrip C
  · exact (sectionEval hp hp' ξ).norm_coe_le_norm ⟨x, hx⟩
  · rw [rep_of_notMem ξ hx, norm_zero]
    exact norm_nonneg _

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The domain of the equation in terms of the supremum of the section. -/
theorem mem_puncturedDomain_iff (hp : 2 < p) (hp' : p ≠ ⊤) {U : Set P} {ρ : ℝ}
    {z : P × PuncturedSections d hC p} :
    z ∈ puncturedDomain U ρ ↔ z.1 ∈ U ∧ ‖sectionEval hp hp' z.2‖ < ρ := by
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨_, h, norm_rep_le_sectionEval hp hp' z.2⟩⟩
  rintro ⟨r, hr, hle⟩
  exact lt_of_le_of_lt ((BoundedContinuousFunction.norm_le
    ((norm_nonneg _).trans (hle (0, 0)))).2 fun x => hle _) hr

omit [NormedSpace ℝ P] in
/-- The domain of the equation is open. -/
theorem isOpen_puncturedDomain (hp : 2 < p) (hp' : p ≠ ⊤) {U : Set P} (hU : IsOpen U) (ρ : ℝ) :
    IsOpen (puncturedDomain (d := d) (hC := hC) (p := p) U ρ) := by
  have h : puncturedDomain (d := d) (hC := hC) (p := p) U ρ =
      Prod.fst ⁻¹' U ∩ {z | ‖sectionEval hp hp' z.2‖ < ρ} :=
    Set.ext fun z => mem_puncturedDomain_iff hp hp'
  rw [h]
  exact (hU.preimage continuous_fst).inter
    (isOpen_lt ((sectionEval hp hp').continuous.comp continuous_snd).norm continuous_const)

/-- The parameter together with the section, as bounded continuous maps. -/
def paramEval (hp : 2 < p) (hp' : p ≠ ⊤) :
    P × PuncturedSections d hC p →L[ℝ] puncturedStrip C →ᵇ P × (Fin d → ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun z => BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x => (z.1, sectionEval hp hp' z.2 x))
        (continuous_const.prodMk (sectionEval hp hp' z.2).continuous)
        (max ‖z.1‖ ‖sectionEval hp hp' z.2‖)
        fun x => max_le_max le_rfl ((sectionEval hp hp' z.2).norm_coe_le_norm x)
      map_add' := fun z w => by ext x <;> simp
      map_smul' := fun c z => by ext x <;> simp }
    (max 1 ‖(sectionEval hp hp' :
      PuncturedSections d hC p →L[ℝ] puncturedStrip C →ᵇ (Fin d → ℂ))‖) fun z => by
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
      refine max_le ?_ ?_
      · exact (norm_fst_le z).trans (le_mul_of_one_le_left (norm_nonneg z) (le_max_left _ _))
      · refine ((sectionEval hp hp' z.2).norm_coe_le_norm x).trans ?_
        exact ((sectionEval hp hp').le_opNorm z.2).trans
          (mul_le_mul (le_max_right _ _) (norm_snd_le z) (norm_nonneg _) (by positivity))

/-- The value of the parameter together with the section. -/
theorem paramEval_apply (hp : 2 < p) (hp' : p ≠ ⊤) (z : P × PuncturedSections d hC p)
    (x : puncturedStrip C) : paramEval hp hp' z x = (z.1, rep z.2 x) :=
  rfl

/-- A component of the stored jets, as a map on the space. -/
def component {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : TR.Jet d →L[ℝ] G) :
    P × PuncturedSections d hC p →L[ℝ] Lp G p (domainMeasure C) :=
  pullLp.comp ((L.compLpL p (puncturedMeasure C)).comp
    ((Submodule.subtypeL (puncturedSpace (CR.realSubspace d) hC p)).comp
      (ContinuousLinearMap.snd ℝ P (PuncturedSections d hC p))))

/-- The components are pointwise. -/
theorem component_ae {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : TR.Jet d →L[ℝ] G) (z : P × PuncturedSections d hC p) :
    component L z =ᵐ[domainMeasure C]
      fun x => L ((z.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x) :=
  (coeFn_pullLp _).trans
    (ae_domain (L.coeFn_compLpL (z.2 : Lp (TR.Jet d) p (puncturedMeasure C))))

/-- The value slot of the stored jets is the representative on the space. -/
theorem rep_ae_eq_domain (ξ : PuncturedSections d hC p) :
    ∀ᵐ x : puncturedStrip C ∂domainMeasure C,
      ((ξ : Lp (TR.Jet d) p (puncturedMeasure C)) x).1 = rep ξ x :=
  ae_domain (rep_ae_eq ξ)

/-! ### The families and the map -/

/-- A value and the values of the pieces, combined. -/
def combine (C : Finset ℝ) (x : ℝ × ℝ) :
    (Fin d → ℂ) × PieceValue d C →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.fst ℝ _ _ + (assemble C x).comp (ContinuousLinearMap.snd ℝ _ _)

/-- The value of the combination. -/
theorem combine_apply (x : ℝ × ℝ) (y : (Fin d → ℂ) × PieceValue d C) :
    combine C x y = y.1 + assemble C x y.2 :=
  rfl

/-- The combination acts on `L^p`. -/
theorem exists_combineLp :
    ∃ Φ : Lp ((Fin d → ℂ) × PieceValue d C) p (domainMeasure C) →L[ℝ]
        Lp (Fin d → ℂ) p (puncturedMeasure C),
      ∀ f, ∀ᵐ x ∂puncturedMeasure C, ∀ hx : x ∈ puncturedStrip C,
        Φ f x = combine C x (f ⟨x, hx⟩) := by
  have hσ := (measurable_scale C).1
  have hκ : ∀ c : ℝ, Measurable fun x : ℝ × ℝ =>
      cornerDeriv c (Complex.equivRealProdCLM.symm x) := fun c => by
    have h : Continuous fun x : ℝ × ℝ => cornerExp c (Complex.equivRealProdCLM.symm x) := by
      simp only [cornerExp]; fun_prop
    exact h.measurable.div (measurable_const.sub h.measurable)
  have hA : StronglyMeasurable
      fun x => (assemble C x : PieceValue d C →L[ℝ] (Fin d → ℂ)) := by
    refine (hσ.stronglyMeasurable.smul_const _).add
      (Finset.stronglyMeasurable_fun_sum _ fun c _ => ?_)
    exact (continuous_id.clm_comp continuous_const).comp_stronglyMeasurable
      (((hσ.mul (Complex.measurable_re.comp (hκ c))).stronglyMeasurable.smul_const _).sub
        ((hσ.mul (Complex.measurable_im.comp (hκ c))).stronglyMeasurable.smul_const _))
  have hm : StronglyMeasurable
      fun x => (combine C x : (Fin d → ℂ) × PieceValue d C →L[ℝ] (Fin d → ℂ)) :=
    stronglyMeasurable_const.add
      ((continuous_id.clm_comp continuous_const).comp_stronglyMeasurable hA)
  obtain ⟨B, hB, hBa⟩ := exists_norm_assemble_le (d := d) C
  obtain ⟨T, -, hT⟩ := GLUB.exists_pointwise_operator (p := p) (μ := puncturedMeasure C)
    hm.aestronglyMeasurable (C := 1 + B) (by positivity) (Eventually.of_forall fun x =>
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => by
        rw [combine_apply, add_mul, one_mul]
        exact (norm_add_le _ _).trans (add_le_add (norm_fst_le y)
          ((ContinuousLinearMap.le_of_opNorm_le _ (hBa x) _).trans
            (mul_le_mul_of_nonneg_left (norm_snd_le y) hB))))
  refine ⟨T.comp pushLp, fun f => ?_⟩
  filter_upwards [hT (pushLp f), coeFn_pushLp f] with x h₁ h₂ hx
  rw [ContinuousLinearMap.comp_apply, h₁, h₂ hx]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The core has finite measure in the space. -/
theorem measure_preimage_core_lt_top (C : Finset ℝ) (R : ℝ) :
    domainMeasure C (Subtype.val ⁻¹' core C R) < ⊤ := by
  rw [(measurePreserving_coe C).measure_preimage
    (isCompact_core C R).measurableSet.nullMeasurableSet]
  exact measure_core_lt_top C R

variable [FiniteDimensional ℝ P] {U : Set P} {ρ R : ℝ} {a : TR.LeadCoeff d P}
  {b : TR.ZeroCoeff d P}

set_option maxSynthPendingDepth 3 in
/-- A parameter cut off to the core, together with a section, as elements of `L^p`. -/
theorem exists_paramLift (R : ℝ) :
    ∃ ℓ : P × PuncturedSections d hC p →L[ℝ] Lp (P × (Fin d → ℂ)) p (domainMeasure C),
      ∀ z, ℓ z =ᵐ[domainMeasure C]
        fun x => ((Subtype.val ⁻¹' core C R).indicator (fun _ => z.1) x, rep z.2 x) := by
  set K : Set (puncturedStrip C) := Subtype.val ⁻¹' core C R
  have hm : MeasurableSet K := measurable_subtype_coe (isCompact_core C R).measurableSet
  have hf := (measure_preimage_core_lt_top C R).ne
  let ind : P →ₗ[ℝ] Lp P p (domainMeasure C) :=
    { toFun := fun c => (memLp_indicator_const p hm c (Or.inr hf)).toLp _
      map_add' := fun c c' => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by
          by_cases hx : x ∈ K <;> simp [hx])
      map_smul' := fun r c => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by
          by_cases hx : x ∈ K <;> simp [hx]) }
  refine ⟨((ContinuousLinearMap.inl ℝ P (Fin d → ℂ)).compLpL p _).comp
      (ind.toContinuousLinearMap.comp
        (ContinuousLinearMap.fst ℝ P (PuncturedSections d hC p))) +
    ((ContinuousLinearMap.inr ℝ P (Fin d → ℂ)).compLpL p _).comp
      (component (ContinuousLinearMap.fst ℝ _ _)), fun z => ?_⟩
  have e₁ : ind z.1 =ᵐ[domainMeasure C] K.indicator fun _ => z.1 :=
    MemLp.coeFn_toLp (memLp_indicator_const p hm z.1 (Or.inr hf))
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.coe_fst']
  filter_upwards [Lp.coeFn_add
      ((ContinuousLinearMap.inl ℝ P (Fin d → ℂ)).compLpL p (domainMeasure C) (ind z.1))
      ((ContinuousLinearMap.inr ℝ P (Fin d → ℂ)).compLpL p (domainMeasure C)
        (component (ContinuousLinearMap.fst ℝ _ _) z)),
    (ContinuousLinearMap.inl ℝ P (Fin d → ℂ)).coeFn_compLpL (ind z.1),
    (ContinuousLinearMap.inr ℝ P (Fin d → ℂ)).coeFn_compLpL
      (component (ContinuousLinearMap.fst ℝ _ _) z),
    e₁, component_ae (ContinuousLinearMap.fst ℝ _ _) z, rep_ae_eq_domain z.2]
    with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, Pi.add_apply, h₂, h₃, h₄, h₅]
  simpa using h₆

/-- In the parameter shifted and scaled, the coefficients split into two families: one for the
pair `(σ ∂ξ/∂t, ξ)`, and one that vanishes off the core. -/
theorem exists_split_families (hab : IsPuncturedCoeff C U ρ R a b) {c₀ : P} {k : ℝ}
    (hin : ∀ w ∈ ball (0 : P × (Fin d → ℂ)) ρ,
      (c₀ + k • w.1, w.2) ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ) :
    ∃ (a₁ : puncturedStrip C → P × (Fin d → ℂ) →
          (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) × PieceValue d C)
      (b₁ : puncturedStrip C → P × (Fin d → ℂ) → (Fin d → ℂ) × PieceValue d C),
      IsSmoothFibreFamily a₁ ρ ∧ IsSmoothFibreFamily b₁ ρ ∧
      (∀ x : puncturedStrip C, (x : ℝ × ℝ) ∉ core C R →
        ∀ w ∈ ball (0 : P × (Fin d → ℂ)) ρ, b₁ x w = 0) ∧
      ∀ (x : puncturedStrip C) (w : P) (ju : TR.Jet d),
        (w, ju.1) ∈ ball (0 : P × (Fin d → ℂ)) ρ →
          TR.jetExpr a (scaledZero C b) x (c₀ + k • w, ju) = combine C x ((ju.2.1, 0) +
            a₁ x (w, ju.1) (TR.leadSlot ju) + b₁ x (w, ju.1)) := by
  set σ : P × (Fin d → ℂ) → P × (Fin d → ℂ) := fun w => (c₀ + k • w.1, w.2) with hσ
  have hσd : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => (q.1, σ q.2) := by
    simp only [hσ]; fun_prop
  have hσm : MapsTo (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => (q.1, σ q.2))
      (puncturedStrip C ×ˢ ball 0 ρ) (puncturedStrip C ×ˢ U ×ˢ ball 0 ρ) :=
    fun q hq => ⟨hq.1, hin _ hq.2⟩
  have hA : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => a q.1 (σ q.2))
      (puncturedStrip C ×ˢ ball 0 ρ) := hab.contDiffOn_lead.comp hσd.contDiffOn hσm
  have hg : ContDiffOn ℝ ∞
      (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => zeroPieces C a b q.1 (σ q.2))
      (puncturedStrip C ×ˢ ball 0 ρ) := (contDiffOn_zeroPieces hab).comp hσd.contDiffOn hσm
  obtain ⟨B, hB, hBsplit, hBbd⟩ := exists_fibre_split (E := Fin d → ℂ) (Q := P)
    (f := fun x w => zeroPieces C a b x (σ w)) hg
  set fA : ℝ × ℝ → P × (Fin d → ℂ) →
      (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) × PieceValue d C := fun x w =>
    (ContinuousLinearMap.inl ℝ _ _).comp ((a x (σ w)).comp (ContinuousLinearMap.fst ℝ _ _)) +
      (ContinuousLinearMap.inr ℝ _ _).comp ((B x w).comp (ContinuousLinearMap.snd ℝ _ _))
  set fB : ℝ × ℝ → P × (Fin d → ℂ) → (Fin d → ℂ) × PieceValue d C := fun x w =>
    (0, zeroPieces C a b x (σ (w.1, 0)))
  have hproj : ∀ q ∈ puncturedStrip C ×ˢ ball (0 : P × (Fin d → ℂ)) ρ,
      ((q : (ℝ × ℝ) × P × (Fin d → ℂ)).1, (q.2.1, (0 : Fin d → ℂ))) ∈
        puncturedStrip C ×ˢ ball (0 : P × (Fin d → ℂ)) ρ := fun q hq =>
    ⟨hq.1, by
      have h := mem_ball_zero_iff.1 hq.2
      rw [Prod.norm_def, max_lt_iff] at h
      exact mem_ball_zero_iff.2 (by simpa [Prod.norm_def, hab.radius_pos] using h.1)⟩
  have hfA : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => fA q.1 q.2)
      (puncturedStrip C ×ˢ ball 0 ρ) :=
    (contDiffOn_const.clm_comp (hA.clm_comp contDiffOn_const)).add
      (contDiffOn_const.clm_comp (hB.clm_comp contDiffOn_const))
  have hfB : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => fB q.1 q.2)
      (puncturedStrip C ×ˢ ball 0 ρ) :=
    contDiffOn_const.prodMk (hg.comp
      (contDiff_fst.prodMk (contDiff_snd.fst.prodMk contDiff_const)).contDiffOn hproj)
  have : ProperSpace P := FiniteDimensional.proper ℝ P
  have hin' : ∀ r' < ρ, ∃ O K : Set P, IsOpen O ∧ IsCompact K ∧ O ⊆ K ∧ K ⊆ U ∧
      MapsTo σ (ball (0 : P × (Fin d → ℂ)) r') (O ×ˢ ball (0 : Fin d → ℂ) r') := fun r' hr' => by
    set K₀ := (fun q : P => c₀ + k • q) '' closedBall 0 (max r' 0)
    have hK₀ : IsCompact K₀ := (isCompact_closedBall _ _).image (by fun_prop)
    have hK₀U : K₀ ⊆ U := by
      rintro _ ⟨q, hq, rfl⟩
      refine (hin (q, 0) ?_).1
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      exact ⟨(mem_closedBall_zero_iff.1 hq).trans_lt (max_lt hr' hab.radius_pos),
        by simpa using hab.radius_pos⟩
    obtain ⟨δ, hδ, hδU⟩ := hK₀.exists_cthickening_subset_open hab.isOpen hK₀U
    refine ⟨thickening δ K₀, cthickening δ K₀, isOpen_thickening, hK₀.cthickening,
      thickening_subset_cthickening δ K₀, hδU, fun w hw => ?_⟩
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hw
    exact ⟨self_subset_thickening hδ _
      ⟨w.1, mem_closedBall_zero_iff.2 (hw.1.le.trans (le_max_left _ _)), rfl⟩,
      mem_ball_zero_iff.2 hw.2⟩
  have hσ' : ContDiff ℝ ∞ σ := by simp only [hσ]; fun_prop
  have hbd : ∀ r' < ρ, ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {g : puncturedStrip C → P × (Fin d → ℂ) → G} {O : Set P}, IsOpen O →
      MapsTo σ (ball (0 : P × (Fin d → ℂ)) r') (O ×ˢ ball (0 : Fin d → ℂ) r') →
      HasUniformDerivBounds ⊤ g (O ×ˢ ball (0 : Fin d → ℂ) r') →
      HasUniformDerivBounds ⊤ (fun x w => g x (σ w)) (ball (0 : P × (Fin d → ℂ)) r') :=
    fun r' _ {G} _ _ {g} {O} hO hmaps hg => hg.comp
      (HasUniformDerivBounds.of_contDiffOn_isCompact hσ'.contDiffOn uniqueDiffOn_univ
        (isCompact_closedBall 0 r') (subset_univ _) ball_subset_closedBall
        isOpen_ball.uniqueDiffOn)
      (hO.prod isOpen_ball).uniqueDiffOn isOpen_ball.uniqueDiffOn fun _ => hmaps
  have hu : ∀ r', UniqueDiffOn ℝ (ball (0 : P × (Fin d → ℂ)) r') :=
    fun r' => isOpen_ball.uniqueDiffOn
  refine ⟨fun x => (ball (0 : P × (Fin d → ℂ)) ρ).indicator (fA x),
    fun x => (ball (0 : P × (Fin d → ℂ)) ρ).indicator (fB x),
    isSmoothFibreFamily_of_bounds hfA fun r' hr' => ?_,
    isSmoothFibreFamily_of_bounds hfB fun r' hr' => ?_,
    fun x hxK w hw => ?_, fun x w ju hw => ?_⟩
  · obtain ⟨O, K, hO, hK, hOK, hKU, hmaps⟩ := hin' r' hr'
    have h1 : HasUniformDerivBounds ⊤ (fun (x : puncturedStrip C) w => a x (σ w))
        (ball (0 : P × (Fin d → ℂ)) r') := hbd r' hr' hO hmaps (hab.bounded_lead.uniform
      (fun x hx => hab.contDiffOn_lead.comp (f := fun z : P × (Fin d → ℂ) => (x, z))
        (contDiff_prodMk_right x).contDiffOn fun z hz => ⟨hx, hz⟩) hO hOK hKU hK hr')
    have h2 := hBbd r' hr' (hbd r' hr' hO hmaps (uniform_zeroPieces hab hO hOK hKU hK hr'))
    refine ((h1.clm_comp
      ((ContinuousLinearMap.compL ℝ ((Fin d → ℂ) × (Fin d → ℂ)) (Fin d → ℂ)
          ((Fin d → ℂ) × PieceValue d C) (ContinuousLinearMap.inl ℝ _ _)).comp
        ((ContinuousLinearMap.compL ℝ ((Fin d → ℂ) × (Fin d → ℂ)) (Fin d → ℂ) (Fin d → ℂ)).flip
          (ContinuousLinearMap.fst ℝ _ _))) (hu r')).add
      (h2.clm_comp
      ((ContinuousLinearMap.compL ℝ ((Fin d → ℂ) × (Fin d → ℂ)) (PieceValue d C)
          ((Fin d → ℂ) × PieceValue d C) (ContinuousLinearMap.inr ℝ _ _)).comp
        ((ContinuousLinearMap.compL ℝ ((Fin d → ℂ) × (Fin d → ℂ)) (Fin d → ℂ)
          (PieceValue d C)).flip (ContinuousLinearMap.snd ℝ _ _))) (hu r')) (hu r')).congr ?_
    intro x w _
    simp [fA]
  · obtain ⟨O, K, hO, hK, hOK, hKU, hmaps⟩ := hin' r' hr'
    have h1 := hbd r' hr' hO hmaps (uniform_zeroPieces hab hO hOK hKU hK hr')
    have h2 := (h1.comp (HasUniformDerivBounds.of_clm (ι := puncturedStrip C)
      ((ContinuousLinearMap.inl ℝ P (Fin d → ℂ)).comp (ContinuousLinearMap.fst ℝ P (Fin d → ℂ)))
      isBounded_ball (hu r')) (hu r') (hu r') fun x w hw => ?_).clm_comp
        (ContinuousLinearMap.inr ℝ (Fin d → ℂ) (PieceValue d C)) (hu r')
    · exact h2.congr fun x w _ => by simp [fB]
    · rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hw ⊢
      exact ⟨by simpa using hw.1, by simpa using (norm_nonneg _).trans_lt hw.1⟩
  · simp only [indicator_of_mem hw]
    exact Prod.ext rfl (zeroPieces_eq_zero hab x.2 hxK (hin _ (hproj (↑x, w) ⟨x.2, hw⟩).2).1)
  · simp only [indicator_of_mem hw, combine_apply, TR.jetExpr, fA, fB, TR.leadSlot,
      ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, Prod.fst_add, Prod.snd_add, add_zero, zero_add]
    have e := hBsplit x x.2 _ hw
    simp only [hσ] at e ⊢
    rw [← assemble_zeroPieces hab x.2 (hin _ hw), e, add_comm (zeroPieces C a b _ _)]

omit [FiniteDimensional ℝ P] in
/-- A family that vanishes off the core sees only the cut off parameter. -/
theorem fderiv_paramEval_eq (hp : 2 < p) (hp' : p ≠ ⊤) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {b₁ : puncturedStrip C → P × (Fin d → ℂ) → G}
    (hfar : ∀ x : puncturedStrip C, (x : ℝ × ℝ) ∉ core C R →
      ∀ w ∈ ball (0 : P × (Fin d → ℂ)) ρ, b₁ x w = 0)
    {ℓ : P × PuncturedSections d hC p →L[ℝ] Lp (P × (Fin d → ℂ)) p (domainMeasure C)}
    (hℓv : ∀ z, ℓ z =ᵐ[domainMeasure C]
      fun x => ((Subtype.val ⁻¹' core C R).indicator (fun _ => z.1) x, rep z.2 x))
    (h : P × PuncturedSections d hC p) :
    ∀ᵐ x ∂domainMeasure C, ∀ w ∈ ball (0 : P × (Fin d → ℂ)) ρ,
      fderiv ℝ (b₁ x) w (paramEval hp hp' h x) = fderiv ℝ (b₁ x) w (ℓ h x) := by
  filter_upwards [hℓv h] with x hxl w hw
  by_cases hxb : (x : ℝ × ℝ) ∈ core C R
  · rw [hxl, paramEval_apply, indicator_of_mem (show x ∈ Subtype.val ⁻¹' core C R from hxb)]
  · have h0 : b₁ x =ᶠ[𝓝 w] fun _ => 0 :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hw) (hfar x hxb)
    simp [h0.fderiv_eq]

omit [FiniteDimensional ℝ P] [Fact (1 ≤ p)] in
/-- A family that vanishes off the core has its values at zero in `L^p`. -/
theorem memLp_zero_value (hρ : 0 < ρ) {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {b₁ : puncturedStrip C → P × (Fin d → ℂ) → G} (hb : IsSmoothFibreFamily b₁ ρ)
    (hfar : ∀ x : puncturedStrip C, (x : ℝ × ℝ) ∉ core C R →
      ∀ w ∈ ball (0 : P × (Fin d → ℂ)) ρ, b₁ x w = 0) :
    MemLp (fun x => b₁ x 0) p (domainMeasure C) := by
  set K : Set (puncturedStrip C) := Subtype.val ⁻¹' core C R
  have hm : MeasurableSet K := measurable_subtype_coe (isCompact_core C R).measurableSet
  have hcont : Continuous fun x => b₁ x 0 :=
    hb.continuousOn_apply.comp_continuous (continuous_id.prodMk continuous_const)
      fun x => ⟨mem_univ _, mem_ball_self hρ⟩
  obtain ⟨B, -, hB⟩ := hb.exists_bound hρ
  have : IsFiniteMeasure ((domainMeasure C).restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_preimage_core_lt_top C R⟩
  have hon : MemLp (fun x => b₁ x 0) p ((domainMeasure C).restrict K) :=
    MemLp.of_bound hcont.aestronglyMeasurable B
      (Eventually.of_forall fun x => hB x 0 (mem_closedBall_self le_rfl))
  refine ((memLp_indicator_iff_restrict (f := fun x => b₁ x 0) hm).2 hon).ae_eq
    (Eventually.of_forall fun x => ?_)
  by_cases hxb : x ∈ K
  · exact indicator_of_mem hxb _
  · simp only [indicator_of_notMem hxb, hfar x hxb 0 (mem_ball_self hρ)]

/-- The slots `(u, σ uₛ)` of a jet, with no pieces. -/
def dsSlot (C : Finset ℝ) : TR.Jet d →L[ℝ] (Fin d → ℂ) × PieceValue d C :=
  (ContinuousLinearMap.inl ℝ (Fin d → ℂ) (PieceValue d C)).comp
    ((ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))))

omit [FiniteDimensional ℝ P] [Fact (1 ≤ p)] in
/-- The derivative of a map followed by a continuous linear one. -/
theorem fderiv_postcomp_apply {W E G : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : E →L[ℝ] G) {f : W → E} {z : W} (hf : DifferentiableAt ℝ f z) (h : W) :
    fderiv ℝ (fun w => L (f w)) z h = L (fderiv ℝ f z h) :=
  congrArg (fun T : W →L[ℝ] G => T h) (L.hasFDerivAt.comp z hf.hasFDerivAt).fderiv

omit [FiniteDimensional ℝ P] [Fact (1 ≤ p)] in
set_option maxSynthPendingDepth 3 in
/-- The derivative at a jet of the expression, through its split form. -/
theorem fderiv_jetExpr_combine {k : ℝ} (hk : k ≠ 0) {c₀ : P} {x : ℝ × ℝ}
    {a₁ : P × (Fin d → ℂ) → (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) × PieceValue d C}
    {b₁ : P × (Fin d → ℂ) → (Fin d → ℂ) × PieceValue d C}
    (hpt : ∀ (w : P) (ju : TR.Jet d), (w, ju.1) ∈ ball (0 : P × (Fin d → ℂ)) ρ →
      TR.jetExpr a (scaledZero C b) x (c₀ + k • w, ju) =
        combine C x ((ju.2.1, 0) + a₁ (w, ju.1) (TR.leadSlot ju) + b₁ (w, ju.1)))
    {q : P} {u : TR.Jet d} (hw : (q, u.1) ∈ ball (0 : P × (Fin d → ℂ)) ρ)
    (ha : DifferentiableAt ℝ a₁ (q, u.1)) (hb : DifferentiableAt ℝ b₁ (q, u.1))
    (e : P) (v : TR.Jet d) :
    fderiv ℝ (TR.jetExpr a (scaledZero C b) x) (c₀ + k • q, u) (k • e, v) =
      combine C x (dsSlot C v + a₁ (q, u.1) (TR.leadSlot v) +
        fderiv ℝ a₁ (q, u.1) (e, v.1) (TR.leadSlot u) + fderiv ℝ b₁ (q, u.1) (e, v.1)) := by
  set L : (Fin d → ℂ) × PieceValue d C →L[ℝ] (Fin d → ℂ) := combine C x with hL
  have hpt₂ : ∀ (w : P) (ju : TR.Jet d), (w, ju.1) ∈ ball (0 : P × (Fin d → ℂ)) ρ →
      TR.jetExpr a (scaledZero C b) x (c₀ + k • w, ju) =
        ju.2.1 + L.comp (a₁ (w, ju.1)) (TR.leadSlot ju) + L (b₁ (w, ju.1)) := fun w ju hju => by
    rw [hpt w ju hju, map_add, map_add]
    simp [hL, combine_apply]
  have hda : HasFDerivAt (fun w => L.comp (a₁ w)) ((ContinuousLinearMap.compL ℝ
      ((Fin d → ℂ) × (Fin d → ℂ)) ((Fin d → ℂ) × PieceValue d C) (Fin d → ℂ) L).comp
        (fderiv ℝ a₁ (q, u.1))) (q, u.1) :=
    (ContinuousLinearMap.compL ℝ ((Fin d → ℂ) × (Fin d → ℂ)) ((Fin d → ℂ) × PieceValue d C)
      (Fin d → ℂ) L).hasFDerivAt.comp (q, u.1) ha.hasFDerivAt
  have hdb : HasFDerivAt (fun w => L (b₁ w)) (L.comp (fderiv ℝ b₁ (q, u.1))) (q, u.1) :=
    L.hasFDerivAt.comp (q, u.1) hb.hasFDerivAt
  have e1 : k⁻¹ • (c₀ + k • q - c₀) = q := by rw [add_sub_cancel_left, inv_smul_smul₀ hk]
  have h := TR.fderiv_jetExpr_split hk hpt₂ (c := c₀ + k • q) (u := u) (by rw [e1]; exact hw)
    (by rw [e1]; exact hda.differentiableAt) (by rw [e1]; exact hdb.differentiableAt) (k • e) v
  rw [e1, inv_smul_smul₀ hk, hda.fderiv, hdb.fderiv] at h
  rw [h, map_add, map_add, map_add]
  simp [hL, dsSlot, combine_apply]

omit [FiniteDimensional ℝ P] [Fact (1 ≤ p)] in
set_option maxSynthPendingDepth 3 in
/-- The derivative of the split form at given values of the slots. -/
theorem combine_eq_fderiv_jetExpr {k : ℝ} (hk : k ≠ 0) {c₀ : P} {x : ℝ × ℝ}
    {a₁ : P × (Fin d → ℂ) → (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) × PieceValue d C}
    {b₁ : P × (Fin d → ℂ) → (Fin d → ℂ) × PieceValue d C}
    (hpt : ∀ (w : P) (ju : TR.Jet d), (w, ju.1) ∈ ball (0 : P × (Fin d → ℂ)) ρ →
      TR.jetExpr a (scaledZero C b) x (c₀ + k • w, ju) =
        combine C x ((ju.2.1, 0) + a₁ (w, ju.1) (TR.leadSlot ju) + b₁ (w, ju.1)))
    {w₀ w' l : P × (Fin d → ℂ)} (hw₀ : w₀ ∈ ball (0 : P × (Fin d → ℂ)) ρ)
    (ha : DifferentiableAt ℝ a₁ w₀) (hb : DifferentiableAt ℝ b₁ w₀) {q e : P} {u v : TR.Jet d}
    {X : (Fin d → ℂ) × PieceValue d C} {Y Z : (Fin d → ℂ) × (Fin d → ℂ)}
    (hX : X = dsSlot C v) (hY : Y = TR.leadSlot v) (hZ : Z = TR.leadSlot u)
    (hz : w₀ = (q, u.1)) (hh : w' = (e, v.1))
    (hl : ∀ w ∈ ball (0 : P × (Fin d → ℂ)) ρ, fderiv ℝ b₁ w w' = fderiv ℝ b₁ w l) :
    combine C x (X + a₁ w₀ Y + fderiv ℝ a₁ w₀ w' Z + fderiv ℝ b₁ w₀ l) =
      fderiv ℝ (TR.jetExpr a (scaledZero C b) x) (c₀ + k • q, u) (k • e, v) := by
  rw [← hl w₀ hw₀]
  subst hX hY hZ hz hh
  exact (fderiv_jetExpr_combine hk hpt hw₀ ha hb e v).symm

/-- A family that vanishes off the core has its values at the zero section in `L^p`. -/
theorem memLp_paramEval_zero (hp : 2 < p) (hp' : p ≠ ⊤) (hρ : 0 < ρ) {G : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {b₁ : puncturedStrip C → P × (Fin d → ℂ) → G}
    (hb : IsSmoothFibreFamily b₁ ρ)
    (hfar : ∀ x : puncturedStrip C, (x : ℝ × ℝ) ∉ core C R →
      ∀ w ∈ ball (0 : P × (Fin d → ℂ)) ρ, b₁ x w = 0) :
    ‖paramEval (P := P) (d := d) (hC := hC) hp hp' 0‖ < ρ ∧
      MemLp (fun x => b₁ x (paramEval (P := P) (d := d) (hC := hC) hp hp' 0 x)) p
        (domainMeasure C) := by
  have h : paramEval (P := P) (d := d) (hC := hC) hp hp' 0 = 0 := map_zero _
  rw [h]
  exact ⟨by rwa [norm_zero], memLp_zero_value hρ hb hfar⟩

variable {k : ℝ} {c₀ : P}
  {a₁ : puncturedStrip C → P × (Fin d → ℂ) →
    (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) × PieceValue d C}
  {b₁ : puncturedStrip C → P × (Fin d → ℂ) → (Fin d → ℂ) × PieceValue d C}
  {Φ : Lp ((Fin d → ℂ) × PieceValue d C) p (domainMeasure C) →L[ℝ]
    Lp (Fin d → ℂ) p (puncturedMeasure C)}
  {ℓ : P × PuncturedSections d hC p →L[ℝ] Lp (P × (Fin d → ℂ)) p (domainMeasure C)}

/-- The split equation before the combination. -/
def splitMap (hp : 2 < p) (hp' : p ≠ ⊤)
    (a₁ : puncturedStrip C → P × (Fin d → ℂ) →
      (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) × PieceValue d C)
    (b₁ : puncturedStrip C → P × (Fin d → ℂ) → (Fin d → ℂ) × PieceValue d C) :
    P × PuncturedSections d hC p → Lp ((Fin d → ℂ) × PieceValue d C) p (domainMeasure C) :=
  quasilinear (domainMeasure C) p a₁ b₁ (paramEval hp hp') (component (dsSlot C))
    (component TR.leadSlot)

set_option maxSynthPendingDepth 3 in
/-- The combination of the split equation is the expression. -/
theorem combine_splitMap_ae (hp : 2 < p) (hp' : p ≠ ⊤) (ha : IsSmoothFibreFamily a₁ ρ)
    (hb : IsSmoothFibreFamily b₁ ρ)
    (hfar : ∀ x : puncturedStrip C, (x : ℝ × ℝ) ∉ core C R →
      ∀ w ∈ ball (0 : P × (Fin d → ℂ)) ρ, b₁ x w = 0)
    (hpt : ∀ (x : puncturedStrip C) (w : P) (ju : TR.Jet d),
      (w, ju.1) ∈ ball (0 : P × (Fin d → ℂ)) ρ →
        TR.jetExpr a (scaledZero C b) x (c₀ + k • w, ju) = combine C x ((ju.2.1, 0) +
          a₁ x (w, ju.1) (TR.leadSlot ju) + b₁ x (w, ju.1)))
    (hρ : 0 < ρ)
    (hΦ : ∀ f, ∀ᵐ x ∂puncturedMeasure C, ∀ hx : x ∈ puncturedStrip C,
      Φ f x = combine C x (f ⟨x, hx⟩))
    (hℓv : ∀ z, ℓ z =ᵐ[domainMeasure C]
      fun x => ((Subtype.val ⁻¹' core C R).indicator (fun _ => z.1) x, rep z.2 x))
    {z : P × PuncturedSections d hC p} (hz : ‖paramEval hp hp' z‖ < ρ) :
    Φ (splitMap hp hp' a₁ b₁ z) =ᵐ[puncturedMeasure C] fun x =>
      TR.jetExpr a (scaledZero C b) x
        (c₀ + k • z.1, (z.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x) := by
  obtain ⟨hzero, h₀⟩ := memLp_paramEval_zero (hC := hC) hp hp' hρ hb hfar
  have hball : ∀ x, paramEval hp hp' z x ∈ ball (0 : P × (Fin d → ℂ)) ρ := fun x =>
    mem_ball_zero_iff.2 (((paramEval hp hp' z).norm_coe_le_norm x).trans_lt hz)
  filter_upwards [hΦ (splitMap hp hp' a₁ b₁ z), ae_mem_puncturedStrip C, rep_ae_eq z.2,
    ae_of_domain (coeFn_quasilinear (ds := component (dsSlot C)) (dt := component TR.leadSlot)
      ha hb (fderiv_paramEval_eq hp hp' hfar hℓv) hzero h₀ hz),
    ae_of_domain (component_ae (dsSlot C) z), ae_of_domain (component_ae TR.leadSlot z)]
    with x h₁ hS hr h₂ h₃ h₄
  have hv : paramEval hp hp' z ⟨x, hS⟩ =
      (z.1, ((z.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x).1) := by
    rw [paramEval_apply, hr]
  rw [h₁ hS, splitMap, h₂ hS, h₃ hS, h₄ hS, hv, hpt ⟨x, hS⟩ _ _ (hv ▸ hball ⟨x, hS⟩)]
  rfl

set_option maxSynthPendingDepth 3 in
/-- The derivative of the combination is the derivative of the expression. -/
theorem fderiv_combine_splitMap_ae (hp : 2 < p) (hp' : p ≠ ⊤) (ha : IsSmoothFibreFamily a₁ ρ)
    (hb : IsSmoothFibreFamily b₁ ρ)
    (hfar : ∀ x : puncturedStrip C, (x : ℝ × ℝ) ∉ core C R →
      ∀ w ∈ ball (0 : P × (Fin d → ℂ)) ρ, b₁ x w = 0)
    (hpt : ∀ (x : puncturedStrip C) (w : P) (ju : TR.Jet d),
      (w, ju.1) ∈ ball (0 : P × (Fin d → ℂ)) ρ →
        TR.jetExpr a (scaledZero C b) x (c₀ + k • w, ju) = combine C x ((ju.2.1, 0) +
          a₁ x (w, ju.1) (TR.leadSlot ju) + b₁ x (w, ju.1)))
    (hρ : 0 < ρ) (hk : k ≠ 0)
    (hΦ : ∀ f, ∀ᵐ x ∂puncturedMeasure C, ∀ hx : x ∈ puncturedStrip C,
      Φ f x = combine C x (f ⟨x, hx⟩))
    (hℓv : ∀ z, ℓ z =ᵐ[domainMeasure C]
      fun x => ((Subtype.val ⁻¹' core C R).indicator (fun _ => z.1) x, rep z.2 x))
    {z : P × PuncturedSections d hC p} (hz : ‖paramEval hp hp' z‖ < ρ)
    (h : P × PuncturedSections d hC p) :
    Φ (fderiv ℝ (splitMap hp hp' a₁ b₁) z h) =ᵐ[puncturedMeasure C] fun x =>
      fderiv ℝ (TR.jetExpr a (scaledZero C b) x)
        (c₀ + k • z.1, (z.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x)
        (k • h.1, (h.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x) := by
  obtain ⟨hzero, h₀⟩ := memLp_paramEval_zero (hC := hC) hp hp' hρ hb hfar
  have hcompat := fderiv_paramEval_eq hp hp' hfar hℓv
  have hball : ∀ x, paramEval hp hp' z x ∈ ball (0 : P × (Fin d → ℂ)) ρ := fun x =>
    mem_ball_zero_iff.2 (((paramEval hp hp' z).norm_coe_le_norm x).trans_lt hz)
  filter_upwards [hΦ (fderiv ℝ (splitMap hp hp' a₁ b₁) z h), ae_mem_puncturedStrip C,
    rep_ae_eq z.2, rep_ae_eq h.2,
    ae_of_domain (coeFn_fderiv_quasilinear (ds := component (dsSlot C))
      (dt := component TR.leadSlot) ha hb hcompat hzero h₀ hz h),
    ae_of_domain (component_ae (dsSlot C) h), ae_of_domain (component_ae TR.leadSlot h),
    ae_of_domain (component_ae TR.leadSlot z), ae_of_domain (hcompat h)]
    with x h₁ hS hr hr' h₂ h₃ h₄ h₅ hc
  have hzv : paramEval hp hp' z ⟨x, hS⟩ =
      (z.1, ((z.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x).1) := by rw [paramEval_apply, hr]
  have hhv : paramEval hp hp' h ⟨x, hS⟩ =
      (h.1, ((h.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x).1) := by rw [paramEval_apply, hr']
  rw [h₁ hS]
  refine Eq.trans (congrArg (combine C x) (h₂ hS)) ?_
  exact combine_eq_fderiv_jetExpr hk (hpt ⟨x, hS⟩) (hball ⟨x, hS⟩)
    (ha.hasFDerivAt _ (hball _)).differentiableAt (hb.hasFDerivAt _ (hball _)).differentiableAt
    (h₃ hS) (h₄ hS) (h₅ hS) hzv hhv (hc hS)

set_option maxSynthPendingDepth 3 in
/-- The equation in the split form is a smooth map. -/
theorem puncturedMap_quasilinear_facts (hp : 2 < p) (hp' : p ≠ ⊤) (hk : k ≠ 0) (hρ : 0 < ρ)
    (ha : IsSmoothFibreFamily a₁ ρ) (hb : IsSmoothFibreFamily b₁ ρ)
    (hfar : ∀ x : puncturedStrip C, (x : ℝ × ℝ) ∉ core C R →
      ∀ w ∈ ball (0 : P × (Fin d → ℂ)) ρ, b₁ x w = 0)
    (hpt : ∀ (x : puncturedStrip C) (w : P) (ju : TR.Jet d),
      (w, ju.1) ∈ ball (0 : P × (Fin d → ℂ)) ρ →
        TR.jetExpr a (scaledZero C b) x (c₀ + k • w, ju) = combine C x ((ju.2.1, 0) +
          a₁ x (w, ju.1) (TR.leadSlot ju) + b₁ x (w, ju.1))) :
    ∃ N : P × PuncturedSections d hC p → Lp (Fin d → ℂ) p (puncturedMeasure C),
      ContDiffOn ℝ ∞ N (paramEval hp hp' ⁻¹' ball 0 ρ) ∧
      (∀ z, ‖paramEval hp hp' z‖ < ρ → N z =ᵐ[puncturedMeasure C] fun x =>
        TR.jetExpr a (scaledZero C b) x
          (c₀ + k • z.1, (z.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x)) ∧
      ∀ z h, ‖paramEval hp hp' z‖ < ρ → fderiv ℝ N z h =ᵐ[puncturedMeasure C] fun x =>
        fderiv ℝ (TR.jetExpr a (scaledZero C b) x)
          (c₀ + k • z.1, (z.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x)
          (k • h.1, (h.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x) := by
  obtain ⟨Φ, hΦ⟩ := exists_combineLp (d := d) (p := p) (C := C)
  obtain ⟨ℓ, hℓv⟩ := exists_paramLift (P := P) (d := d) (hC := hC) (p := p) R
  obtain ⟨hzero, h₀⟩ := memLp_paramEval_zero (hC := hC) hp hp' hρ hb hfar
  have hQ : ContDiffOn ℝ ∞ (splitMap (hC := hC) hp hp' a₁ b₁)
      (paramEval hp hp' ⁻¹' ball 0 ρ) :=
    contDiffOn_quasilinear ha hb (fderiv_paramEval_eq hp hp' hfar hℓv) hzero h₀
  refine ⟨fun z => Φ (splitMap hp hp' a₁ b₁ z), Φ.contDiff.comp_contDiffOn hQ,
    fun z hz => combine_splitMap_ae hp hp' ha hb hfar hpt hρ hΦ hℓv hz, fun z h hz => ?_⟩
  rw [fderiv_postcomp_apply Φ ((hQ.contDiffAt ((isOpen_ball.preimage
    (paramEval hp hp').continuous).mem_nhds (mem_ball_zero_iff.2 hz))).differentiableAt (by simp))]
  exact fderiv_combine_splitMap_ae hp hp' ha hb hfar hpt hρ hk hΦ hℓv hz h

/-- The parameter shifted and scaled, with the section. -/
def rescale (c₀ : P) (k : ℝ) (z : P × PuncturedSections d hC p) :
    P × PuncturedSections d hC p :=
  (k⁻¹ • (z.1 - c₀), z.2)

omit [FiniteDimensional ℝ P] in
/-- The shift and scaling is affine. -/
theorem hasFDerivAt_rescale (c₀ : P) (k : ℝ) (z : P × PuncturedSections d hC p) :
    HasFDerivAt (rescale c₀ k)
      ((k⁻¹ • ContinuousLinearMap.fst ℝ P (PuncturedSections d hC p)).prod
        (ContinuousLinearMap.snd ℝ P (PuncturedSections d hC p))) z :=
  (((hasFDerivAt_fst).sub_const c₀).const_smul k⁻¹).prodMk hasFDerivAt_snd

/-- Near every point of the domain the equation is smooth with the pointwise value and
derivative. -/
theorem exists_nhds_puncturedMap (hp : 2 < p) (hp' : p ≠ ⊤) (hab : IsPuncturedCoeff C U ρ R a b)
    {z₀ : P × PuncturedSections d hC p} (hz₀ : z₀ ∈ puncturedDomain U ρ) :
    ∃ O : Set (P × PuncturedSections d hC p), IsOpen O ∧ z₀ ∈ O ∧
      ContDiffOn ℝ ∞ (puncturedMap a b) O ∧
      (∀ z ∈ O, puncturedMap a b z =ᵐ[puncturedMeasure C] fun x =>
        TR.jetExpr a (scaledZero C b) x
          (z.1, (z.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x)) ∧
      ∀ z ∈ O, ∀ h : P × PuncturedSections d hC p,
        fderiv ℝ (puncturedMap a b) z h =ᵐ[puncturedMeasure C] fun x =>
          fderiv ℝ (TR.jetExpr a (scaledZero C b) x)
            (z.1, (z.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x)
            (h.1, (h.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x) := by
  obtain ⟨hc₀, hξ₀⟩ := (mem_puncturedDomain_iff hp hp').1 hz₀
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hab.isOpen z₀.1 hc₀
  have hρ := hab.radius_pos
  obtain ⟨k, hk0, hkρ⟩ : ∃ k, 0 < k ∧ k * ρ = δ :=
    ⟨δ / ρ, div_pos hδ hρ, div_mul_cancel₀ δ hρ.ne'⟩
  have hin : ∀ w ∈ ball (0 : P × (Fin d → ℂ)) ρ,
      (z₀.1 + k • w.1, w.2) ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ := by
    intro w hw
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hw
    refine ⟨hδU ?_, mem_ball_zero_iff.2 hw.2⟩
    rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos hk0, ← hkρ]
    exact mul_lt_mul_of_pos_left hw.1 hk0
  obtain ⟨a₁, b₁, ha, hb, hfar, hpt⟩ := exists_split_families hab hin
  obtain ⟨N, hN, hNv, hNd⟩ :=
    puncturedMap_quasilinear_facts (hC := hC) hp hp' hk0.ne' hρ ha hb hfar hpt
  let Λ := rescale (d := d) (hC := hC) (p := p) z₀.1 k
  let O : Set (P × PuncturedSections d hC p) := Λ ⁻¹' (paramEval hp hp' ⁻¹' ball 0 ρ)
  have hback : ∀ z, z₀.1 + k • (Λ z).1 = z.1 := fun z => by
    show z₀.1 + k • (k⁻¹ • (z.1 - z₀.1)) = z.1
    rw [smul_inv_smul₀ hk0.ne', add_sub_cancel]
  have hΛd : ContDiff ℝ ∞ Λ :=
    ((contDiff_fst.sub contDiff_const).const_smul k⁻¹).prodMk contDiff_snd
  have hOo : IsOpen O :=
    (isOpen_ball.preimage (paramEval hp hp').continuous).preimage hΛd.continuous
  have hz₀O : z₀ ∈ O := by
    refine mem_ball_zero_iff.2 (lt_of_le_of_lt ?_ hξ₀)
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x => ?_
    rw [paramEval_apply]
    refine max_le ?_ (norm_rep_le_sectionEval hp hp' _ _)
    simp [Λ, rescale]
  have hval : ∀ z ∈ O, (N (Λ z) : ℝ × ℝ → Fin d → ℂ) =ᵐ[puncturedMeasure C] fun x =>
      TR.jetExpr a (scaledZero C b) x
        (z.1, (z.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x) := fun z hz => by
    have h := hNv (Λ z) (mem_ball_zero_iff.1 hz)
    rw [hback] at h
    exact h
  have heq : ∀ z ∈ O, puncturedMap a b z = N (Λ z) := fun z hz => by
    have hm := (Lp.memLp (N (Λ z))).ae_eq (hval z hz)
    rw [puncturedMap, dif_pos hm]
    exact Lp.ext ((MemLp.coeFn_toLp hm).trans (hval z hz).symm)
  have hsmooth : ContDiffOn ℝ ∞ (N ∘ Λ) O := hN.comp hΛd.contDiffOn fun z hz => hz
  refine ⟨O, hOo, hz₀O, hsmooth.congr heq, fun z hz => ?_, fun z hz h => ?_⟩
  · rw [heq z hz]
    exact hval z hz
  have hN' : DifferentiableAt ℝ N (Λ z) :=
    (hN.contDiffAt ((isOpen_ball.preimage (paramEval hp hp').continuous).mem_nhds hz))
      |>.differentiableAt (by simp)
  have hd := (hN'.hasFDerivAt.comp z (hasFDerivAt_rescale z₀.1 k z)).congr_of_eventuallyEq
    (Filter.mem_of_superset (hOo.mem_nhds hz) heq : puncturedMap a b =ᶠ[𝓝 z] N ∘ Λ)
  rw [hd.fderiv, ContinuousLinearMap.comp_apply]
  have h' := hNd (Λ z) (k⁻¹ • h.1, h.2) (mem_ball_zero_iff.1 hz)
  rw [hback, smul_inv_smul₀ hk0.ne' h.1] at h'
  exact h'

/-- **The equation on the punctured strip is smooth on its domain.** -/
theorem contDiffOn_puncturedMap (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : IsPuncturedCoeff C U ρ R a b) :
    ContDiffOn ℝ ∞ (puncturedMap a b)
      (puncturedDomain (d := d) (hC := hC) (p := p) U ρ) := fun z hz => by
  obtain ⟨O, hO, hzO, hd, -⟩ := exists_nhds_puncturedMap hp hp' hab hz
  exact ((hd z hzO).contDiffAt (hO.mem_nhds hzO)).contDiffWithinAt

/-- The value of the equation is the pointwise one. -/
theorem puncturedMap_ae (hp : 2 < p) (hp' : p ≠ ⊤) (hab : IsPuncturedCoeff C U ρ R a b)
    {z : P × PuncturedSections d hC p} (hz : z ∈ puncturedDomain U ρ) :
    puncturedMap a b z =ᵐ[puncturedMeasure C] fun x => TR.jetExpr a (scaledZero C b) x
      (z.1, (z.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x) := by
  obtain ⟨O, -, hzO, -, hv, -⟩ := exists_nhds_puncturedMap hp hp' hab hz
  exact hv z hzO

/-- The derivative of the equation is the pointwise one. -/
theorem fderiv_puncturedMap_ae (hp : 2 < p) (hp' : p ≠ ⊤) (hab : IsPuncturedCoeff C U ρ R a b)
    {z : P × PuncturedSections d hC p} (hz : z ∈ puncturedDomain U ρ)
    (h : P × PuncturedSections d hC p) :
    fderiv ℝ (puncturedMap a b) z h =ᵐ[puncturedMeasure C] fun x =>
      fderiv ℝ (TR.jetExpr a (scaledZero C b) x)
        (z.1, (z.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x)
        (h.1, (h.2 : Lp (TR.Jet d) p (puncturedMeasure C)) x) := by
  obtain ⟨O, -, hzO, -, -, hd⟩ := exists_nhds_puncturedMap hp hp' hab hz
  exact hd z hzO h

end FloerAnalysis.Punctured
