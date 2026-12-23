/-
How the index of the Cauchy-Riemann operators of the punctured strip changes with the term of
order zero.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedFredholm

/-!
# Excision on the punctured strip

Away from the heights of the punctures the chart of the strip is the whole punctured strip, and
close to a puncture so is its coordinate.  So two operators whose terms agree at the far ends of
the coordinates at the punctures differ, on the complement of the retract, by a compact map, and
the difference of their indices is the sum of those of their charts.

## Main results

* `FloerAnalysis.Punctured.isFredholm_index_puncturedOperator_sub`: the change of the index.
-/

open MeasureTheory Set Filter Topology HeegaardFloer
open scoped ENNReal NNReal Real ContDiff
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis.Punctured

open CR

variable {d : ℕ} {C : Finset ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The value of a jet after a change of variable. -/
theorem jetPull_fst {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (h : ℝ)
    (L : ℝ × ℝ →L[ℝ] ℝ) (c : ℂ) (j : V × V × V) : (jetPull h L c j).1 = h • j.1 := rfl

/-- A cutoff away from the punctures is one where all moduli are large. -/
theorem mainCut_eq_one {a b : ℝ} (hab : a < b) (hb : b ≤ 1 / 4) {x : ℝ × ℝ}
    (h : ∀ c ∈ C, 1 / 4 ≤ cornerSize c (Complex.equivRealProdCLM.symm x)) :
    mainCut (profile a b) C x = 1 := by
  rw [mainCut, Finset.sum_eq_zero fun c hc => show punctureCut (profile a b) c x = 0 from
    profile_of_ge hab (hb.trans (h c hc)), sub_zero]

/-- The glued section of sections of the charts. -/
theorem coe_chartExtend (hC : IsSpaced C)
    (η : chartSpace (realSubspace d) p × (C → chartSpace (realSubspace d) p)) :
    (chartExtend hC η : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)) =
      mainExtend C η.1 + ∑ c : C, cornerExtend hC c (η.2 c) := by
  simp [chartExtend, sum_apply]
  rfl

/-- **Away from the heights of the punctures the strip chart is the whole space.** -/
theorem ae_value_chartRestrict_fst (hC : IsSpaced C) {R : ℝ} (hR : ∀ c ∈ C, |c| + 1 / 4 ≤ R)
    (η : chartSpace (realSubspace d) p × (C → chartSpace (realSubspace d) p)) :
    ∀ᵐ x ∂volume.restrict strip, R < |x.2| →
      (((chartRestrict hC (chartExtend hC η)).1 :
        Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip)) x).1 =
      ((η.1 : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip)) x).1 := by
  set ρ := (chartExtend hC η : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C))
  have hρ : ρ = mainExtend C η.1 + ∑ c : C, cornerExtend hC c (η.2 c) :=
    coe_chartExtend hC η
  have hbig : ∀ x : ℝ × ℝ, R < |x.2| →
      ∀ c ∈ C, 1 / 4 ≤ cornerSize c (Complex.equivRealProdCLM.symm x) := fun x hx c hc =>
    not_lt.1 fun hlt => absurd (abs_le_of_cornerSize_lt (hR c hc) hlt) hx.not_ge
  have hall : ∀ᵐ x ∂puncturedMeasure C, ∀ c : C,
      cornerExtend hC c (η.2 c : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ))
          p (volume.restrict strip)) x =
        cornerExtendField C c x ((η.2 c : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ))
            p (volume.restrict strip))
          (holoMap (cornerMap c) x)) :=
    ae_all_iff.2 fun c => coeFn_cornerExtend hC c _
  have hext : ∀ᵐ x ∂puncturedMeasure C, R < |x.2| →
      (ρ x).1 = ((η.1 : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ))
          p (volume.restrict strip)) x).1 := by
    rw [hρ]
    filter_upwards [Lp.coeFn_add (mainExtend C (η.1 : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ))
        p (volume.restrict strip)))
        (∑ c : C, cornerExtend hC c (η.2 c : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ))
            p (volume.restrict strip))),
      Lp.coeFn_finsetSum Finset.univ fun c : C =>
        cornerExtend hC c (η.2 c : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ))
            p (volume.restrict strip)),
      coeFn_mainExtend hC (η.1 : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ))
          p (volume.restrict strip)), hall] with x h₁ h₂ h₃ h₄ hx
    rw [h₁, Pi.add_apply, h₂, Finset.sum_apply, Finset.sum_congr rfl fun c _ => h₄ c,
      Finset.sum_eq_zero fun c _ => by
        rw [cornerExtendField_eq_zero (not_lt.2 (le_trans (by norm_num) (hbig x hx c c.2))), zero_apply],
      add_zero, h₃, mainExtendField, jetPull_fst, show hole = profile (1 / 128) (1 / 64) from rfl,
      mainCut_eq_one (a := 1 / 128) (b := 1 / 64) (by norm_num) (by norm_num) (hbig x hx),
      one_smul]
  have hle : volume.restrict strip ≤ puncturedMeasure C := by
    simpa using map_id_main_le C (A := univ)
  filter_upwards [coeFn_mainRestrict hC ρ, ae_mono hle hext] with x h₁ h₂ hx
  rw [chartRestrict_fst]
  refine (congrArg Prod.fst h₁).trans ?_
  rw [mainRestrictField, jetPull_fst, show inner = profile (1 / 32) (1 / 16) from rfl,
    mainCut_eq_one (a := 1 / 32) (b := 1 / 16) (by norm_num) (by norm_num) (hbig x hx), one_smul,
    h₂ hx]

/-- **Close to a puncture its coordinate is the whole space.** -/
theorem ae_value_chartRestrict_snd (hC : IsSpaced C) (c : C)
    (η : chartSpace (realSubspace d) p × (C → chartSpace (realSubspace d) p)) :
    ∀ᵐ y ∂volume.restrict strip, y.2 < -1 →
      (((chartRestrict hC (chartExtend hC η)).2 c :
        Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip)) y).1 =
      ((η.2 c : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip)) y).1 := by
  set ρ := (chartExtend hC η : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C))
  have hρ : ρ = mainExtend C η.1 + ∑ e : C, cornerExtend hC e (η.2 e) :=
    coe_chartExtend hC η
  have hall : ∀ᵐ x ∂puncturedMeasure C, ∀ e : C,
      cornerExtend hC e (η.2 e : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ))
          p (volume.restrict strip)) x =
        cornerExtendField C e x ((η.2 e : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ))
            p (volume.restrict strip))
          (holoMap (cornerMap e) x)) :=
    ae_all_iff.2 fun e => coeFn_cornerExtend hC e _
  have hext : ∀ᵐ x ∂puncturedMeasure C,
      cornerSize c (Complex.equivRealProdCLM.symm x) < 1 / 256 →
        (ρ x).1 = ((η.2 c : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip))
            (holoMap (cornerMap c) x)).1 := by
    rw [hρ]
    filter_upwards [Lp.coeFn_add (mainExtend C (η.1 : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ))
        p (volume.restrict strip)))
        (∑ e : C, cornerExtend hC e (η.2 e : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ))
            p (volume.restrict strip))),
      Lp.coeFn_finsetSum Finset.univ fun e : C =>
        cornerExtend hC e (η.2 e : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ))
            p (volume.restrict strip)),
      coeFn_mainExtend hC (η.1 : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ))
          p (volume.restrict strip)), hall] with x h₁ h₂ h₃ h₄ hx
    have hone : punctureCut (profile (17 / 256) (9 / 128)) c x = 1 :=
      profile_of_le (by norm_num) (hx.le.trans (by norm_num))
    rw [h₁, Pi.add_apply, h₂, Finset.sum_apply, Finset.sum_congr rfl fun e _ => h₄ e, h₃,
      mainExtendField_eq_zero hC c.2 hx, zero_apply, zero_add,
      Finset.sum_eq_single c (fun e _ hne => by
        rw [cornerExtendField_eq_zero (not_lt.2 (hC.le_cornerSize c.2 e.2
          (fun h => hne (Subtype.ext h.symm)) (hx.trans (by norm_num)))), zero_apply])
        fun h => absurd (Finset.mem_univ c) h,
      cornerExtendField, jetPull_fst]
    rw [show outer = profile (17 / 256) (9 / 128) from rfl, hone, one_smul]
  have hτ := (exists_isSubstitution_cornerRestrict (Fin d → ℂ) hC c).choose_spec.aemeasurable
  have hyext : ∀ᵐ y ∂(volume.restrict strip).restrict endRegion,
      cornerSize c (Complex.equivRealProdCLM.symm (holoMap (cornerInv c) y)) < 1 / 256 →
        (ρ (holoMap (cornerInv c) y)).1 = ((η.2 c : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ))
            p (volume.restrict strip))
          (holoMap (cornerMap c) (holoMap (cornerInv c) y))).1 :=
    ae_of_ae_map hτ (ae_mono ((map_cornerInv_le c.2).trans (one_smul _ _).le) hext)
  rw [ae_restrict_iff' (measurableSet_regions (c : ℝ)).1] at hyext
  filter_upwards [coeFn_cornerRestrict hC c ρ, hyext, ae_restrict_mem_interior] with y h₁ h₂ hs ht
  have he := exp_lt_of_lt_neg_one ht
  rw [chartRestrict_snd]
  refine (congrArg Prod.fst h₁).trans ?_
  rw [cornerRestrictField, jetPull_fst, show endCut inner y = 1 from
      profile_of_le (by norm_num) (he.le.trans (by norm_num)), one_smul,
    h₂ ⟨hs, he.trans (by norm_num)⟩ (by rw [cornerSize_holoMap_cornerInv hs]; exact he)]
  simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply,
    cornerMap_cornerInv (c := (c : ℝ)) (mem_interior_strip_iff.1 hs),
    ContinuousLinearEquiv.apply_symm_apply]

/-- Two operators of a chart differ by a compact map on sections whose maps vanish where the
difference of their terms does not decay. -/
theorem isCompactOperator_stripOperator_sub (hp : 2 < p) (hp' : p ≠ ⊤) {X : Type*}
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (G : X →L[ℝ] chartSpace (realSubspace d) p)
    {A A' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ContinuousOn A (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (hb : ∃ B, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖A x‖ ≤ B)
    (hA' : ContinuousOn A' (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (hb' : ∃ B, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖A' x‖ ≤ B)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφ1 : ∀ t, |φ t| ≤ 1)
    (hlim : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ |x.2| →
      |φ x.2| * ‖A' x - A x‖ ≤ ε)
    (hG : ∀ ξ, ∀ᵐ x ∂volume.restrict strip, φ x.2 ≠ 1 →
      ((G ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip)) x).1 = 0) :
    IsCompactOperator ((stripOperator (p := p) A' - stripOperator (p := p) A) ∘L G) := by
  set Δ := fun x : ℝ × ℝ => φ x.2 • (A' x - A x)
  have hΔ : ContinuousOn Δ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    (hφ.comp continuous_snd).continuousOn.smul (hA'.sub hA)
  have hΔb : ∃ B, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖Δ x‖ ≤ B := by
    obtain ⟨a, ha⟩ := hb
    obtain ⟨a', ha'⟩ := hb'
    refine ⟨a' + a, fun x hx => ?_⟩
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hφ1 _)).trans
      ((norm_sub_le _ _).trans (add_le_add (ha' x hx) (ha x hx)))
  have hK := isCompactOperator_zeroOrder (F₀ := fun _ => realSubspace d)
    (F₁ := fun _ => realSubspace d) (p := p) (hasEquicontinuousReps hp hp' _ _) hΔ hΔb
    fun ε hε => by
      obtain ⟨R, hR⟩ := hlim ε hε
      exact ⟨R, fun x hx hxR => by rw [norm_smul, Real.norm_eq_abs]; exact hR x hx hxR⟩
  refine isCompactOperator_of_eq (hK.comp_clm G) ?_
  intro ξ
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (stripOperator A' (G ξ)) (stripOperator A (G ξ)),
    isCauchyRiemannOperator_crOperator hA' hb' (G ξ),
    isCauchyRiemannOperator_crOperator hA hb (G ξ), zeroOrder_ae_eq hΔ hΔb (G ξ),
    rep_ae_eq (G ξ), hG ξ] with x h₁ h₂ h₃ h₄ h₅ h₆
  refine h₁.trans ((congrArg₂ (· - ·) h₂ h₃).trans (Eq.trans ?_ h₄.symm))
  rw [← h₅, add_sub_add_left_eq_sub]
  simp only [Δ, smul_apply, sub_apply]
  by_cases hx : φ x.2 = 1
  · simp [hx]
  · have h0 : (jet (G ξ) x).1 = 0 := h₆ hx
    rw [h0]
    simp

/-- The index of a change on a retract of a product, for any operators. -/
theorem index_sub_of_chart_retraction {W L X₁ Y₁ ι : Type*} [Fintype ι]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
    {u₀ v₀ : W →L[ℝ] L} {u₁ v₁ : ι → W →L[ℝ] L} {u v : W × (ι → W) →L[ℝ] L × (ι → L)}
    {A : W × (ι → W) →L[ℝ] X₁} {B : X₁ →L[ℝ] W × (ι → W)}
    {A' : L × (ι → L) →L[ℝ] Y₁} {B' : Y₁ →L[ℝ] L × (ι → L)} {D E : X₁ →L[ℝ] Y₁}
    (hu : u = u₀.prodMap (ContinuousLinearMap.piMap u₁))
    (hv : v = v₀.prodMap (ContinuousLinearMap.piMap v₁))
    (hu₀ : IsFredholm u₀) (hu₁ : ∀ i, IsFredholm (u₁ i))
    (hv₀ : IsFredholm v₀) (hv₁ : ∀ i, IsFredholm (v₁ i))
    (h₁ : A ∘L B = 1) (h₂ : A' ∘L B' = 1)
    (h₃ : IsCompactOperator (D ∘L A - A' ∘L u)) (h₄ : IsCompactOperator (u ∘L B - B' ∘L D))
    (h₅ : IsCompactOperator (E ∘L A - A' ∘L v)) (h₆ : IsCompactOperator (v ∘L B - B' ∘L E))
    (hd₀ : IsCompactOperator
      ((v₀ - u₀) ∘L (ContinuousLinearMap.fst ℝ W (ι → W) ∘L (1 - B ∘L A))))
    (hd₁ : ∀ i, IsCompactOperator ((v₁ i - u₁ i) ∘L (ContinuousLinearMap.proj i ∘L
      ContinuousLinearMap.snd ℝ W (ι → W) ∘L (1 - B ∘L A)))) :
    E.toLinearMap.index - D.toLinearMap.index =
      (v₀.toLinearMap.index - u₀.toLinearMap.index) +
        ∑ i, ((v₁ i).toLinearMap.index - (u₁ i).toLinearMap.index) := by
  obtain ⟨hpu, hiu⟩ := isFredholm_prodMap hu₀ (isFredholm_piMap u₁ hu₁).1
  obtain ⟨hpv, hiv⟩ := isFredholm_prodMap hv₀ (isFredholm_piMap v₁ hv₁).1
  rw [← hu] at hpu hiu
  rw [← hv] at hpv hiv
  have hd : IsCompactOperator ((v - u) ∘L (1 - B ∘L A)) := by
    refine isCompactOperator_prod (isCompactOperator_of_eq hd₀ fun x => ?_)
      (isCompactOperator_pi fun i => isCompactOperator_of_eq (hd₁ i) fun x => ?_)
    · simp [hu, hv]
    · simp [hu, hv]
  rw [index_sub_of_retraction hpu hpv h₁ h₂ h₃ h₄ h₅ h₆ hd, hiu, hiv,
    (isFredholm_piMap u₁ hu₁).2, (isFredholm_piMap v₁ hv₁).2, Finset.sum_sub_distrib]
  ring

variable {S S₀ S' S₀' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {Sc Sc' : C → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **Excision.**  When the terms at the punctures agree at the far ends of their coordinates, the
change of the index is the sum of the changes in the charts. -/
theorem isFredholm_index_puncturedOperator_sub (hp : 2 < p) (hp' : p ≠ ⊤) (hC : IsSpaced C)
    (hS : IsChartCoeff C S S₀ Sc) (hS' : IsChartCoeff C S' S₀' Sc')
    (h₀ : IsFredholm (stripOperator (p := p) S₀))
    (hc : ∀ c, IsFredholm (stripOperator (p := p) (Sc c)))
    (h₀' : IsFredholm (stripOperator (p := p) S₀'))
    (hc' : ∀ c, IsFredholm (stripOperator (p := p) (Sc' c)))
    (hlim : ∀ c, ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ x.2 →
      ‖Sc' c x - Sc c x‖ ≤ ε) :
    IsFredholm (puncturedOperator (p := p) hS.term hC) ∧
      IsFredholm (puncturedOperator (p := p) hS'.term hC) ∧
      (puncturedOperator (p := p) hS'.term hC).toLinearMap.index -
          (puncturedOperator (p := p) hS.term hC).toLinearMap.index =
        ((stripOperator (p := p) S₀').toLinearMap.index -
            (stripOperator (p := p) S₀).toLinearMap.index) +
          ∑ c, ((stripOperator (p := p) (Sc' c)).toLinearMap.index -
            (stripOperator (p := p) (Sc c)).toLinearMap.index) := by
  refine ⟨isFredholm_puncturedOperator hp hp' hC hS h₀ hc,
    isFredholm_puncturedOperator hp hp' hC hS' h₀' hc', ?_⟩
  have : CompleteSpace (chartSpace (realSubspace d) p) :=
    completeSpace_stripBoundarySpace hp hp' _ _
  have : CompleteSpace (puncturedSpace (realSubspace d) hC p) :=
    (isClosed_puncturedSpace hC (isClosed_stripBoundarySpace hp hp'
      (fun _ => (realSubspace d).closed_of_finiteDimensional)
      fun _ => (realSubspace d).closed_of_finiteDimensional)).completeSpace_coe
  have h₁ := chartExtend_chartRestrict (d := d) (p := p) hC
  have h₂ := formExtend_comp_formRestrict (d := d) (p := p) hC
  have h₃ := isCompactOperator_extend_defect hp hp' hC hS
  have h₄ := isCompactOperator_restrict_defect hp hp' hC hS
  have h₅ := isCompactOperator_extend_defect hp hp' hC hS'
  have h₆ := isCompactOperator_restrict_defect hp hp' hC hS'
  obtain ⟨R, hR1, hR⟩ := exists_heightBound C
  have key := index_sub_of_chart_retraction (W := chartSpace (realSubspace d) p)
    (L := Lp (Fin d → ℂ) p (volume.restrict strip)) (ι := C)
    (X₁ := puncturedSpace (realSubspace d) hC p) (Y₁ := Lp (Fin d → ℂ) p (puncturedMeasure C))
    (u₀ := stripOperator (p := p) S₀) (v₀ := stripOperator (p := p) S₀')
    (u₁ := fun c => stripOperator (p := p) (Sc c)) (v₁ := fun c => stripOperator (p := p) (Sc' c))
    (u := chartOperator S₀ Sc) (v := chartOperator S₀' Sc') (A := chartExtend hC)
    (B := chartRestrict hC) (A' := formExtend hC) (B' := formRestrict hC)
    (D := puncturedOperator hS.term hC) (E := puncturedOperator hS'.term hC)
    rfl rfl h₀ hc h₀' hc' h₁ h₂ h₃ h₄ h₅ h₆
  refine key ?_ fun c => ?_
  · refine isCompactOperator_stripOperator_sub hp hp' _ hS.continuousOn_main hS.bounded_main
      hS'.continuousOn_main hS'.bounded_main (φ := bandCut R) (Continuous.mul
        (contDiff_profile R (R + 1)).continuous
        ((contDiff_profile R (R + 1)).continuous.comp continuous_neg)) (fun t => ?_)
      (fun ε hε => ⟨R + 1, fun x _ hx => ?_⟩) fun η => ?_
    · have h1 := profile_mem_Icc R (R + 1) t
      have h2 := profile_mem_Icc R (R + 1) (-t)
      rw [bandCut, abs_of_nonneg (mul_nonneg h1.1 h2.1)]
      exact mul_le_one₀ h1.2 h2.1 h2.2
    · have h0 : bandCut R x.2 = 0 := by
        rcases le_abs.1 hx with h | h
        · rw [bandCut, profile_of_ge (lt_add_one R) h, zero_mul]
        · rw [bandCut, profile_of_ge (lt_add_one R) h, mul_zero]
      rw [h0, abs_zero, zero_mul]
      exact hε.le
    · filter_upwards [ae_value_chartRestrict_fst hC hR η,
        Lp.coeFn_sub (η.1 : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip))
          ((chartRestrict hC (chartExtend hC η)).1 : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ))
              p (volume.restrict strip))]
        with x hx hs hne
      refine (congrArg Prod.fst hs).trans ?_
      rw [Pi.sub_apply, Prod.fst_sub,
        hx (not_le.1 fun h => hne (bandCut_of_abs_le h)), sub_self]
  · refine isCompactOperator_stripOperator_sub hp hp' _ (hS.continuousOn_corner c)
      (hS.bounded_corner c) (hS'.continuousOn_corner c) (hS'.bounded_corner c)
      (φ := fun t => 1 - profile (-2) (-1) t)
      (continuous_const.sub (contDiff_profile (-2) (-1)).continuous) (fun t => ?_)
      (fun ε hε => ?_) fun η => ?_
    · have h1 := profile_mem_Icc (-2) (-1) t
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2]
    · obtain ⟨T, hT⟩ := hlim c ε hε
      refine ⟨max T 2, fun x hx hxT => ?_⟩
      rcases le_abs.1 hxT with h | h
      · have h1 := profile_mem_Icc (-2) (-1) x.2
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
          (hT x hx ((le_max_left T 2).trans h))
        rw [abs_le]
        constructor <;> linarith [h1.1, h1.2]
      · rw [profile_of_le (by norm_num) (by linarith [le_max_right T 2]), sub_self, abs_zero,
          zero_mul]
        exact hε.le
    · filter_upwards [ae_value_chartRestrict_snd hC c η,
        Lp.coeFn_sub (η.2 c : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ))
            p (volume.restrict strip))
          ((chartRestrict hC (chartExtend hC η)).2 c : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ))
              p (volume.restrict strip))]
        with y hy hs hne
      refine (congrArg Prod.fst hs).trans ?_
      rw [Pi.sub_apply, Prod.fst_sub, hy (not_le.1 fun h => hne
        (by rw [profile_of_ge (by norm_num) h, sub_zero])), sub_self]

end FloerAnalysis.Punctured
