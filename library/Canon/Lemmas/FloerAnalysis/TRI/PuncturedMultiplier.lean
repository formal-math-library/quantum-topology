/-
Multiplication of sections of the punctured strip by a field of linear maps.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.RegularTransport.Multiplier
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedClassical

/-!
# Multipliers on the punctured strip

A field `G` of linear maps on the punctured strip that is smooth inside, continuous up to the
edges and real there sends a section `δ` to `G δ`, with stored jet `(G v, G a + σ G_s v, G b +
σ G_t v)`.  This is again a section as soon as the new jet is in `L^p` of the cylindrical measure:
the rule commutes with the changes to the charts, and in a chart the product vanishes near the
points at which `G` is not defined.

## Main results

* `FloerAnalysis.Punctured.fieldJet`: the product rule on jets.
* `FloerAnalysis.Punctured.exists_multiplier`: the product is a section.
* `FloerAnalysis.Punctured.exists_multiplierMap`: multiplication as a linear map of sections.
-/

open MeasureTheory Set Filter Topology HeegaardFloer
open scoped Real ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Punctured

variable {d : ℕ}

/-- The product rule: the jet of `T v` from that of `v`, where `D` is the derivative of `T`. -/
def fieldJet (T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (D : ℝ × ℝ →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (j : TR.Jet d) : TR.Jet d :=
  (T j.1, T j.2.1 + D (1, 0) j.1, T j.2.2 + D (0, 1) j.1)

/-- The product rule is additive in the jet. -/
theorem fieldJet_add (T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (D : ℝ × ℝ →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (j j' : TR.Jet d) :
    fieldJet T D (j + j') = fieldJet T D j + fieldJet T D j' := by
  simp only [fieldJet, Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk]
  exact Prod.ext rfl (Prod.ext (by abel_nf) (by abel_nf))

/-- The product rule is homogeneous in the jet. -/
theorem fieldJet_smul (T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (D : ℝ × ℝ →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (r : ℝ) (j : TR.Jet d) :
    fieldJet T D (r • j) = r • fieldJet T D j := by
  simp [fieldJet, smul_add]

/-- The product rule commutes with a change of variable. -/
theorem jetPull_fieldJet {r σ : ℝ} (hσ : σ * r = 1) (h : ℝ) (L : ℝ × ℝ →L[ℝ] ℝ) (k : ℂ)
    (T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (D : ℝ × ℝ →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (j : TR.Jet d) :
    jetPull h L (k * r) (fieldJet T (σ • D) j) =
      fieldJet T (D.comp (planeMul k)) (jetPull h L (k * r) j) := by
  have e₁ : planeMul k (1, 0) = k.re • ((1 : ℝ), (0 : ℝ)) + k.im • ((0 : ℝ), (1 : ℝ)) := by simp
  have e₂ : planeMul k (0, 1) = (-k.im) • ((1 : ℝ), (0 : ℝ)) + k.re • ((0 : ℝ), (1 : ℝ)) := by
    simp
  simp only [jetPull_apply, fieldJet, ContinuousLinearMap.comp_apply, e₁, e₂, map_add, map_smul,
    add_apply, smul_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, zero_add]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · match_scalars <;> first | linear_combination (h * k.re) * hσ |
      linear_combination (h * k.im) * hσ | ring
  · match_scalars <;> first | linear_combination (h * k.re) * hσ |
      linear_combination (-(h * k.im)) * hσ | ring

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- In a chart the product is a section of the strip: it suffices that the field is smooth inside,
and continuous and real on the edges away from where the section vanishes. -/
theorem mem_chartSpace_fieldJet {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG : ContDiffOn ℝ ∞ G (interior strip)) {η : chartSpace (CR.realSubspace d) p}
    {ζ : Lp (TR.Jet d) p (volume.restrict strip)}
    (hζ : ⇑ζ =ᵐ[volume.restrict strip] fun y =>
      fieldJet (G y) (fderiv ℝ G y) ((η : Lp (TR.Jet d) p (volume.restrict strip)) y))
    {M N : Set (ℝ × ℝ)} (hM : IsOpen M) (hN : IsOpen N) (hMN : strip ⊆ M ∪ N)
    (hGc : ContinuousOn G (strip ∩ M))
    (hreal : ∀ y ∈ strip ∩ M, y.1 = 0 ∨ y.1 = 1 → ∀ w ∈ realVectors d, G y w ∈ realVectors d)
    (h0 : ∀ y ∈ strip ∩ N, CR.rep η y = 0) :
    ζ ∈ chartSpace (CR.realSubspace d) p := by
  have hf : MemLp (fun y => ((η : Lp (TR.Jet d) p (volume.restrict strip)) y).1) p
      (volume.restrict strip) :=
    (ContinuousLinearMap.fst ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ))).comp_memLp' (Lp.memLp _)
  have hedge : ∀ y ∈ strip, y.1 = 0 ∨ y.1 = 1 → G y (CR.rep η y) ∈ CR.realSubspace d := by
    rintro ⟨s, t⟩ hy he
    by_cases hyN : (s, t) ∈ N
    · rw [h0 _ ⟨hy, hyN⟩, map_zero]
      exact zero_mem _
    refine hreal _ ⟨hy, (hMN hy).resolve_right hyN⟩ he _ ?_
    rcases he with hs | hs <;> obtain rfl : s = _ := hs
    exacts [CR.rep_mem_left η t, CR.rep_mem_right η t]
  have hcont : ContinuousOn (fun y => G y (CR.rep η y)) strip := fun y hy => by
    by_cases hyN : y ∈ N
    · refine ContinuousWithinAt.congr_of_eventuallyEq
        (continuousWithinAt_const (b := (0 : Fin d → ℂ))) ?_ ?_
      · filter_upwards [inter_mem_nhdsWithin strip (hN.mem_nhds hyN)] with z hz
        rw [h0 z hz, map_zero]
      · rw [h0 y ⟨hy, hyN⟩, map_zero]
    · have hyM := (hMN hy).resolve_right hyN
      exact ((hGc y ⟨hy, hyM⟩).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin strip (hM.mem_nhds hyM))).clm_apply (CR.continuousOn_rep η y hy)
  refine ⟨⟨(GLUA.hasWeakPartial_apply_of_contDiffOn Fact.out hG hf η.2.1.1).congr ?_ ?_,
    (GLUA.hasWeakPartial_apply_of_contDiffOn Fact.out hG hf η.2.1.2).congr ?_ ?_⟩,
    fun y => G y (CR.rep η y), hcont, ?_, fun t => ⟨?_, ?_⟩⟩
  · exact hζ.mono fun y hy => (congrArg Prod.fst hy).symm
  · exact hζ.mono fun y hy => (congrArg (fun z : TR.Jet d => z.2.1) hy).symm
  · exact hζ.mono fun y hy => (congrArg Prod.fst hy).symm
  · exact hζ.mono fun y hy => (congrArg (fun z : TR.Jet d => z.2.2) hy).symm
  · filter_upwards [hζ, CR.rep_ae_eq η] with y hy hy'
    exact (congrArg Prod.fst hy).trans (congrArg (G y) hy')
  · exact hedge (0, t) ⟨⟨le_rfl, zero_le_one⟩, trivial⟩ (Or.inl rfl)
  · exact hedge (1, t) ⟨⟨zero_le_one, le_rfl⟩, trivial⟩ (Or.inr rfl)

variable {C : Finset ℝ} {hC : IsSpaced C}

/-- A section of the strip vanishing almost everywhere on an open set vanishes there up to the
edges. -/
theorem rep_eq_zero_of_ae {η : chartSpace (CR.realSubspace d) p} {N : Set (ℝ × ℝ)}
    (hN : IsOpen N)
    (h : ∀ᵐ y ∂volume.restrict strip, y ∈ N →
      ((η : Lp (TR.Jet d) p (volume.restrict strip)) y).1 = 0) :
    ∀ y ∈ strip ∩ N, CR.rep η y = 0 := by
  have hsub : interior strip ∩ N ⊆ strip := fun y hy => interior_subset hy.1
  have hint : EqOn (CR.rep η) (fun _ => 0) (interior strip ∩ N) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (isOpen_interior.inter hN)
      ((CR.continuousOn_rep η).mono hsub) continuousOn_const
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (CR.rep_ae_eq η),
      ae_restrict_of_ae_restrict_of_subset hsub h,
      ae_restrict_mem (isOpen_interior.inter hN).measurableSet] with y h₁ h₂ hy
    exact h₁.symm.trans (h₂ hy.2)
  intro y hy
  refine hint.of_subset_closure ((CR.continuousOn_rep η).mono inter_subset_left)
    continuousOn_const (fun z hz => ⟨interior_subset hz.1, hz.2⟩) ?_ hy
  show strip ∩ N ⊆ closure (interior strip ∩ N)
  rw [inter_comm strip, inter_comm (interior strip)]
  exact (inter_subset_inter_right _ CR.closure_interior_strip.ge).trans hN.inter_closure

/-- Low in the coordinate at a puncture its inverse gives points of the punctured strip. -/
theorem holoMap_cornerInv_mem (hC : IsSpaced C) {c : ℝ} (hc : c ∈ C) {y : ℝ × ℝ} (hy : y ∈ strip)
    (ht : Real.exp (2 * π * y.2) < 1 / 12) :
    Complex.exp (-(π * Complex.I * Complex.equivRealProdCLM.symm y)) ≠ 1 ∧
      holoMap (cornerInv c) y ∈ puncturedStrip C := by
  have hre : (Complex.equivRealProdCLM.symm y).re ∈ Icc (0 : ℝ) 1 := by
    simpa [Complex.equivRealProdCLM_symm_apply, strip] using hy.1
  have hne : Complex.exp (-(π * Complex.I * Complex.equivRealProdCLM.symm y)) ≠ 1 := fun h => by
    have h1 := congrArg (fun q : ℂ => ‖q‖ ^ 2) h
    simp only [Complex.norm_exp, norm_one, one_pow, ← Real.exp_nat_mul] at h1
    have h2 : Real.exp (2 * π * y.2) = 1 := by
      rw [← h1]
      simp [Complex.equivRealProdCLM_symm_apply]
      ring_nf
    linarith
  have hw : cornerSize c (Complex.equivRealProdCLM.symm (holoMap (cornerInv c) y)) =
      Real.exp (2 * π * y.2) := by
    rw [holoMap, ContinuousLinearEquiv.symm_apply_apply, cornerSize, cornerExp_cornerInv hne,
      sub_sub_cancel_left, Complex.normSq_neg, Complex.normSq_eq_norm_sq, Complex.norm_exp,
      ← Real.exp_nat_mul]
    simp [Complex.equivRealProdCLM_symm_apply]
    ring
  refine ⟨hne, ⟨?_, trivial⟩, fun b hb h => ?_⟩
  · simpa [holoMap, Complex.equivRealProdCLM_apply] using (re_cornerInv (c := c) hre).1
  · by_cases hbc : b = c
    · rw [hbc, hw] at h
      exact (Real.exp_pos _).ne' h
    · have := hC.le_cornerSize hc hb (Ne.symm hbc) (hw ▸ ht)
      linarith

/-- **The product is a section** when the new jet is in `L^p`. -/
theorem exists_multiplier {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG : ContDiffOn ℝ ∞ G (interior strip)) (hGc : ContinuousOn G (puncturedStrip C))
    (hreal : ∀ x ∈ puncturedStrip C, x.1 = 0 ∨ x.1 = 1 → ∀ w ∈ realVectors d,
      G x w ∈ realVectors d) (δ : PuncturedSections d hC p)
    (hmem : MemLp (fun x => fieldJet (G x) (scale C x • fderiv ℝ G x)
      ((δ : Lp (TR.Jet d) p (puncturedMeasure C)) x)) p (puncturedMeasure C)) :
    ∃ η : PuncturedSections d hC p, ∀ᵐ x ∂puncturedMeasure C,
      (η : Lp (TR.Jet d) p (puncturedMeasure C)) x = fieldJet (G x) (scale C x • fderiv ℝ G x)
        ((δ : Lp (TR.Jet d) p (puncturedMeasure C)) x) := by
  set z := (δ : Lp (TR.Jet d) p (puncturedMeasure C))
  set ζ := hmem.toLp _
  refine ⟨⟨ζ, mem_puncturedSpace.2 ⟨?_, fun c => ?_⟩⟩, hmem.coeFn_toLp⟩
  · -- on the strip
    have hNo : IsOpen {x : ℝ × ℝ | ∃ c ∈ C,
        cornerSize c (Complex.equivRealProdCLM.symm x) < 1 / 32} := by
      have hset : {x : ℝ × ℝ | ∃ c ∈ C, cornerSize c (Complex.equivRealProdCLM.symm x) < 1 / 32} =
          ⋃ c ∈ C, {x | cornerSize c (Complex.equivRealProdCLM.symm x) < 1 / 32} := by
        ext x
        simp
      rw [hset]
      exact isOpen_biUnion fun c _ => isOpen_lt (contDiff_cornerSize c).continuous continuous_const
    refine mem_chartSpace_fieldJet hG (η := mainPart δ) ?_
      (M := {x | ∀ c ∈ C, cornerSize c (Complex.equivRealProdCLM.symm x) ≠ 0})
      (N := {x | ∃ c ∈ C, cornerSize c (Complex.equivRealProdCLM.symm x) < 1 / 32})
      ?_ hNo ?_ hGc hreal ?_
    · filter_upwards [coeFn_mainRestrict hC ζ, coeFn_mainRestrict hC z, ae_restrict_mem_interior,
        (exists_isSubstitution_mainRestrict (Fin d → ℂ) hC).choose_spec.congr_ae
          hmem.coeFn_toLp] with x hx hx' hs hc
      simp only [substitutionFun, id, indicator_of_mem (interior_subset hs)] at hc
      rw [hx, hc]
      change mainRestrictField C x _ = fieldJet _ _ (mainRestrict hC z x)
      rw [hx', mainRestrictField, jetPull_fieldJet (scale_spec C x).2.2]
      congr 1
      refine ContinuousLinearMap.ext fun v => ?_
      simp
    · have hset : {x : ℝ × ℝ | ∀ c ∈ C, cornerSize c (Complex.equivRealProdCLM.symm x) ≠ 0} =
          ⋂ c ∈ C, {x | cornerSize c (Complex.equivRealProdCLM.symm x) ≠ 0} := by
        ext x
        simp
      rw [hset]
      exact isOpen_biInter_finset fun c _ =>
        isOpen_ne_fun (contDiff_cornerSize c).continuous continuous_const
    · intro x _
      by_cases h : ∀ c ∈ C, cornerSize c (Complex.equivRealProdCLM.symm x) ≠ 0
      · exact Or.inl h
      · push Not at h
        obtain ⟨c, hc, hx⟩ := h
        exact Or.inr ⟨c, hc, by rw [hx]; norm_num⟩
    · refine rep_eq_zero_of_ae hNo ?_
      filter_upwards [coeFn_mainRestrict hC z] with x hx hN
      obtain ⟨c, hc, hlt⟩ := hN
      have h0 := mainCut_eventually_eq_zero hC (a := 1 / 32) (b := 1 / 16) (by norm_num)
        (by norm_num) hc hlt
      show (mainRestrict hC z x).1 = 0
      rw [hx, mainRestrictField, jetPull_apply,
        show inner = profile (1 / 32) (1 / 16) from rfl, h0.eq_of_nhds]
      exact zero_smul ℝ _
  · -- in the coordinate at a puncture
    set τ := holoMap (cornerInv (c : ℝ)) with hτ
    have hhalf : IsOpen {y : ℝ × ℝ | Real.exp (2 * π * y.2) < 1 / 12} :=
      isOpen_lt (by fun_prop) continuous_const
    have hT : ∀ y ∈ interior strip, HasDerivAt (cornerInv (c : ℝ))
        (deriv (cornerInv (c : ℝ)) (Complex.equivRealProdCLM.symm y))
        (Complex.equivRealProdCLM.symm y) := fun y hy =>
      (hasDerivAt_cornerInv (mem_interior_strip_iff.1 hy)).differentiableAt.hasDerivAt
    have hτint : MapsTo τ (interior strip) (interior strip) := fun y hy => by
      rw [mem_interior_strip_iff, hτ, holoMap, ContinuousLinearEquiv.symm_apply_apply]
      exact mapsTo_cornerInv (mem_interior_strip_iff.1 hy)
    have hτs : ContDiffOn ℝ ∞ τ (interior strip) :=
      Complex.equivRealProdCLM.contDiff.comp_contDiffOn
        ((((DifferentiableOn.analyticOnNhd (fun w hw => (hasDerivAt_cornerInv (c := (c : ℝ))
          hw).differentiableAt.differentiableWithinAt) isOpen_complexStrip).restrictScalars
          (𝕜 := ℝ)).contDiffOn (n := ∞) isOpen_complexStrip.uniqueDiffOn).comp
          Complex.equivRealProdCLM.symm.contDiff.contDiffOn fun y hy =>
            mem_interior_strip_iff.1 hy)
    refine mem_chartSpace_fieldJet (G := fun y => G (τ y)) (hG.comp hτs hτint)
      (η := cornerPart c δ) ?_ (M := {y | Real.exp (2 * π * y.2) < 1 / 12})
      (N := {y | 1 / 16 < Real.exp (2 * π * y.2)}) hhalf
      (isOpen_lt continuous_const (by fun_prop)) ?_ ?_ ?_ ?_
    · filter_upwards [coeFn_cornerRestrict hC c ζ, coeFn_cornerRestrict hC c z,
        ae_restrict_mem_interior,
        (exists_isSubstitution_cornerRestrict (Fin d → ℂ) hC c).choose_spec.congr_ae
          hmem.coeFn_toLp] with y hy hy' hs hc'
      change _ = fieldJet _ _ (cornerRestrict hC c z y)
      rw [hy, hy']
      by_cases hA : y ∈ endRegion
      · simp only [substitutionFun, indicator_of_mem hA] at hc'
        rw [hc', cornerRestrictField, jetPull_fieldJet (scale_spec C _).2.2]
        congr 1
        exact (((hG.contDiffAt (isOpen_interior.mem_nhds (hτint hs))).differentiableAt
          (by simp)).hasFDerivAt.comp y (hasFDerivAt_holoMap (hT y hs))).fderiv.symm
      · rw [cornerRestrictField_eq_zero fun h => hA ⟨hs, h⟩]
        simp [fieldJet]
        rfl
    · exact fun y _ => (lt_or_ge (Real.exp (2 * π * y.2)) (1 / 12)).imp id fun h =>
        show (1 : ℝ) / 16 < _ by linarith
    · refine hGc.comp (Complex.equivRealProdCLM.continuous.comp_continuousOn
        (continuousOn_cornerInv.comp Complex.equivRealProdCLM.symm.continuous.continuousOn
          fun y hy => ⟨?_, (holoMap_cornerInv_mem hC c.2 hy.1 hy.2).1⟩))
        fun y hy => (holoMap_cornerInv_mem hC c.2 hy.1 hy.2).2
      simpa [Complex.equivRealProdCLM_symm_apply, strip] using hy.1.1
    · intro y hy he w hw
      have hre : (Complex.equivRealProdCLM.symm y).re ∈ Icc (0 : ℝ) 1 := by
        simpa [Complex.equivRealProdCLM_symm_apply, strip] using hy.1.1
      refine hreal _ (holoMap_cornerInv_mem hC c.2 hy.1 hy.2).2 ?_ w hw
      simpa [hτ, holoMap, Complex.equivRealProdCLM_apply] using
        (re_cornerInv (c := (c : ℝ)) hre).2
          (by simpa [Complex.equivRealProdCLM_symm_apply] using he)
    · refine rep_eq_zero_of_ae (isOpen_lt continuous_const (by fun_prop)) ?_
      filter_upwards [coeFn_cornerRestrict hC c z] with y hy hN
      show (cornerRestrict hC c z y).1 = 0
      have h0 := endCut_eventually_eq_zero (a := 1 / 32) (b := 1 / 16) (by norm_num) hN
      rw [hy, cornerRestrictField, jetPull_apply,
        show inner = profile (1 / 32) (1 / 16) from rfl, h0.eq_of_nhds]
      exact zero_smul ℝ _

/-- Multiplication by a field as a linear map of sections; it is injective when the field is. -/
theorem exists_multiplierMap {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG : ContDiffOn ℝ ∞ G (interior strip)) (hGc : ContinuousOn G (puncturedStrip C))
    (hreal : ∀ x ∈ puncturedStrip C, x.1 = 0 ∨ x.1 = 1 → ∀ w ∈ realVectors d,
      G x w ∈ realVectors d)
    (hmem : ∀ δ : PuncturedSections d hC p, MemLp (fun x => fieldJet (G x)
      (scale C x • fderiv ℝ G x) ((δ : Lp (TR.Jet d) p (puncturedMeasure C)) x)) p
      (puncturedMeasure C))
    (hinj : ∀ᵐ x ∂puncturedMeasure C, Function.Injective (G x)) :
    ∃ M : PuncturedSections d hC p →ₗ[ℝ] PuncturedSections d hC p, Function.Injective M ∧
      ∀ δ, ∀ᵐ x ∂puncturedMeasure C,
        (M δ : Lp (TR.Jet d) p (puncturedMeasure C)) x = fieldJet (G x)
          (scale C x • fderiv ℝ G x) ((δ : Lp (TR.Jet d) p (puncturedMeasure C)) x) := by
  choose m hm using fun δ => exists_multiplier hG hGc hreal δ (hmem δ)
  refine ⟨{ toFun := m, map_add' := fun δ δ' => ?_, map_smul' := fun r δ => ?_ }, ?_, hm⟩
  · refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hm (δ + δ'), hm δ, hm δ', Lp.coeFn_add (δ : Lp (TR.Jet d) p _) δ',
      Lp.coeFn_add (m δ : Lp (TR.Jet d) p _) (m δ')] with x h₁ h₂ h₃ h₄ h₅
    simp only [Submodule.coe_add] at h₁ ⊢
    rw [h₁, h₄, h₅, Pi.add_apply, Pi.add_apply, fieldJet_add, h₂, h₃]
  · refine Subtype.ext (Lp.ext ?_)
    filter_upwards [hm (r • δ), hm δ, Lp.coeFn_smul r (δ : Lp (TR.Jet d) p _),
      Lp.coeFn_smul r (m δ : Lp (TR.Jet d) p _)] with x h₁ h₂ h₄ h₅
    simp only [SetLike.val_smul, RingHom.id_apply] at h₁ ⊢
    rw [h₁, h₄, h₅, Pi.smul_apply, Pi.smul_apply, fieldJet_smul, h₂]
  · refine fun δ δ' he => Subtype.ext (Lp.ext ?_)
    filter_upwards [hm δ, hm δ', hinj] with x h₁ h₂ hx
    have h := h₁.symm.trans ((congrArg (fun η : PuncturedSections d hC p =>
      (η : Lp (TR.Jet d) p (puncturedMeasure C)) x) (show m δ = m δ' from he)).trans h₂)
    simp only [fieldJet, Prod.mk.injEq] at h
    have e₀ := hx h.1
    rw [e₀, add_left_inj, add_left_inj] at h
    exact Prod.ext e₀ (Prod.ext (hx h.2.1) (hx h.2.2))

end FloerAnalysis.Punctured
