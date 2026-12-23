/-
The continuous representative of a section of the punctured strip.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.QuasilinearMap
import Canon.Lemmas.FloerAnalysis.TR.SectionSpace.Rep
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedSpace

/-!
# Sections of the punctured strip as continuous maps

A section of class `W^{1,p}` of the strip without the punctures is the sum of its parts in the
charts, each of which has a continuous representative.  So the section has a representative that
is continuous on the strip without the punctures, real on its edges, bounded by the norm, and
small high up, low down and close to the punctures.

## Main definitions

* `FloerAnalysis.Punctured.puncturedStrip C`: the closed strip without the punctures.
* `FloerAnalysis.Punctured.PuncturedSections d hC p`: the sections with real values on the edges.
* `FloerAnalysis.Punctured.rep`: the representative, linear in the section.

## Main results

* `FloerAnalysis.Punctured.continuousOn_rep`, `FloerAnalysis.Punctured.rep_ae_eq`.
* `FloerAnalysis.Punctured.exists_norm_rep_le`,
  `FloerAnalysis.Punctured.exists_norm_rep_le_of_end`: the bound and the behaviour at the ends.
* `FloerAnalysis.Punctured.exists_jets`: values and scaled derivatives as jets for gluing.
-/

open MeasureTheory Set Filter Topology Metric HeegaardFloer
open scoped Real ENNReal NNReal

noncomputable section

namespace FloerAnalysis.Punctured

variable {C : Finset ℝ}

/-- The closed strip without the punctures. -/
def puncturedStrip (C : Finset ℝ) : Set (ℝ × ℝ) :=
  {x | x ∈ strip ∧ ∀ c ∈ C, cornerSize c (Complex.equivRealProdCLM.symm x) ≠ 0}

/-- The strip without the punctures lies in the strip. -/
theorem puncturedStrip_subset : puncturedStrip C ⊆ strip := fun _ hx => hx.1

/-- The interior of the strip contains no puncture. -/
theorem interior_strip_subset : interior strip ⊆ puncturedStrip C := fun x hx => by
  refine ⟨interior_subset hx, fun c _ h => ?_⟩
  have h1 := mem_interior_strip_iff.1 hx
  rw [cornerSize_eq_zero_iff ⟨h1.1.le, h1.2.le⟩] at h
  have h2 := h1.1
  simp [h] at h2

/-- The strip without the punctures is measurable. -/
theorem measurableSet_puncturedStrip (C : Finset ℝ) : MeasurableSet (puncturedStrip C) := by
  have h : puncturedStrip C = strip ∩ ⋂ c ∈ C,
      {x : ℝ × ℝ | cornerSize c (Complex.equivRealProdCLM.symm x) ≠ 0} := by
    ext x; simp [puncturedStrip]
  rw [h]
  exact (measurableSet_Icc.prod MeasurableSet.univ).inter (Finset.measurableSet_biInter C
    fun c _ => (isOpen_ne_fun (contDiff_cornerSize c).continuous continuous_const).measurableSet)

/-- Almost every point for the punctured measure lies in the strip without the punctures. -/
theorem ae_mem_puncturedStrip (C : Finset ℝ) :
    ∀ᵐ x ∂puncturedMeasure C, x ∈ puncturedStrip C :=
  (ae_mem_interior C).mono fun _ hx => interior_strip_subset hx

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The sections of class `W^{1,p}` of the strip without the punctures with real values on the
edges. -/
abbrev PuncturedSections (d : ℕ) (hC : IsSpaced C) (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  puncturedSpace (CR.realSubspace d) hC p

variable {hC : IsSpaced C}

/-- The part of a section on the strip. -/
def mainPart : PuncturedSections d hC p →L[ℝ] chartSpace (CR.realSubspace d) p :=
  ((mainRestrict hC).comp (Submodule.subtypeL _)).codRestrict _
    fun ξ => (mem_puncturedSpace.1 ξ.2).1

/-- The part of a section in the coordinate at a puncture. -/
def cornerPart (c : C) : PuncturedSections d hC p →L[ℝ] chartSpace (CR.realSubspace d) p :=
  ((cornerRestrict hC c).comp (Submodule.subtypeL _)).codRestrict _
    fun ξ => (mem_puncturedSpace.1 ξ.2).2 c

/-- The representative of a section, zero off the strip without the punctures. -/
def rep : PuncturedSections d hC p →ₗ[ℝ] ℝ × ℝ → Fin d → ℂ where
  toFun ξ := (puncturedStrip C).indicator fun x =>
    mainCut hole C x • CR.rep (mainPart ξ) x +
      ∑ c : C, punctureCut outer c x • CR.rep (cornerPart c ξ) (holoMap (cornerMap c) x)
  map_add' ξ η := by
    funext x
    by_cases hx : x ∈ puncturedStrip C
    · have e : ∀ (a b : chartSpace (CR.realSubspace d) p) (y : ℝ × ℝ),
          CR.rep (a + b) y = CR.rep a y + CR.rep b y := fun a b y =>
        congrFun (map_add (CR.rep (F₀ := fun _ => CR.realSubspace d)
          (F₁ := fun _ => CR.realSubspace d)) a b) y
      simp only [Pi.add_apply, indicator_of_mem hx, map_add, e, smul_add, Finset.sum_add_distrib]
      abel
    · simp [indicator_of_notMem hx]
  map_smul' r ξ := by
    funext x
    by_cases hx : x ∈ puncturedStrip C
    · have e : ∀ (a : chartSpace (CR.realSubspace d) p) (y : ℝ × ℝ),
          CR.rep (r • a) y = r • CR.rep a y := fun a y =>
        congrFun (map_smul (CR.rep (F₀ := fun _ => CR.realSubspace d)
          (F₁ := fun _ => CR.realSubspace d)) r a) y
      simp only [Pi.smul_apply, indicator_of_mem hx, map_smul, e, RingHom.id_apply, smul_add,
        Finset.smul_sum, smul_comm r]
    · simp [indicator_of_notMem hx]

/-- The representative on the strip without the punctures. -/
theorem rep_apply (ξ : PuncturedSections d hC p) {x : ℝ × ℝ} (hx : x ∈ puncturedStrip C) :
    rep ξ x = mainCut hole C x • CR.rep (mainPart ξ) x +
      ∑ c : C, punctureCut outer c x • CR.rep (cornerPart c ξ) (holoMap (cornerMap c) x) := by
  simp only [rep, LinearMap.coe_mk, AddHom.coe_mk]
  exact indicator_of_mem hx _

/-- The representative vanishes off the strip without the punctures. -/
theorem rep_of_notMem (ξ : PuncturedSections d hC p) {x : ℝ × ℝ} (hx : x ∉ puncturedStrip C) :
    rep ξ x = 0 := by
  simp only [rep, LinearMap.coe_mk, AddHom.coe_mk]
  exact indicator_of_notMem hx _

/-- The coordinate at a puncture carries the strip without it into the strip. -/
theorem mapsTo_holoMap_cornerMap {c : ℝ} :
    MapsTo (holoMap (cornerMap c)) strip strip := fun x hx => by
  refine ⟨?_, trivial⟩
  have h := re_cornerMap_mem (c := c) (z := Complex.equivRealProdCLM.symm x)
    (by simpa [Complex.equivRealProdCLM_symm_apply] using hx.1)
  simpa [holoMap, Complex.equivRealProdCLM_apply] using h

/-- The coordinate at a puncture is continuous on the strip without the punctures. -/
theorem continuousOn_holoMap_cornerMap {c : ℝ} (hc : c ∈ C) :
    ContinuousOn (holoMap (cornerMap c)) (puncturedStrip C) :=
  Complex.equivRealProdCLM.continuous.comp_continuousOn (continuousOn_cornerMap.comp
    Complex.equivRealProdCLM.symm.continuous.continuousOn fun x hx =>
      ⟨by simpa [Complex.equivRealProdCLM_symm_apply] using hx.1.1, hx.2 c hc⟩)

/-- The representative is continuous on the strip without the punctures. -/
theorem continuousOn_rep (ξ : PuncturedSections d hC p) :
    ContinuousOn (rep ξ) (puncturedStrip C) := by
  refine ContinuousOn.congr ?_ fun x hx => rep_apply ξ hx
  refine (((contDiff_mainCut (contDiff_profile _ _) C).continuous.continuousOn).smul
    ((CR.continuousOn_rep _).mono puncturedStrip_subset)).add
      (continuousOn_finsetSum _ fun c _ => ?_)
  exact ((contDiff_punctureCut (contDiff_profile _ _) _).continuous.continuousOn).smul
    ((CR.continuousOn_rep _).comp (continuousOn_holoMap_cornerMap c.2)
      fun x hx => mapsTo_holoMap_cornerMap hx.1)

/-- The representative is the value of the section. -/
theorem rep_ae_eq (ξ : PuncturedSections d hC p) :
    (fun x => ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)) x).1)
      =ᵐ[puncturedMeasure C] rep ξ := by
  set η : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C) :=
    (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C))
  have hac : puncturedMeasure C ≪ volume.restrict strip := withDensity_absolutelyContinuous _ _
  have hall : ∀ᵐ x ∂puncturedMeasure C, ∀ c : C,
      (cornerExtend hC c (cornerRestrict hC c η) x).1 =
        punctureCut outer c x • CR.rep (cornerPart c ξ) (holoMap (cornerMap c) x) := by
    refine ae_all_iff.2 fun c => ?_
    set ζ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip) :=
      cornerRestrict hC c η
    set f : ℝ × ℝ → (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ) :=
      fun y => (CR.rep (cornerPart c ξ) y, (ζ y).2)
    have hf : (ζ : ℝ × ℝ → (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ))
        =ᵐ[volume.restrict strip] f :=
      (CR.rep_ae_eq (cornerPart c ξ)).mono fun y hy => Prod.ext hy rfl
    filter_upwards [coeFn_cornerExtend hC c ζ, ae_mem_interior C,
      (exists_isSubstitution_cornerExtend (Fin d → ℂ) hC c).choose_spec.choose_spec.congr_ae hf]
      with x hx hs hx'
    rw [hx]
    by_cases hA : x ∈ punctureRegion c
    · simp only [substitutionFun, indicator_of_mem hA] at hx'
      rw [hx', cornerExtendField, jetPull_apply]
    · have h : ¬cornerSize c (Complex.equivRealProdCLM.symm x) < 1 / 12 := fun h => hA ⟨hs, h⟩
      rw [cornerExtendField_eq_zero h, zero_apply,
        show punctureCut outer c x = 0 from profile_of_ge (by norm_num) (by linarith [not_lt.1 h]),
        zero_smul]
      rfl
  have he := extend_restrict hC η
  filter_upwards [Lp.coeFn_add (mainExtend C (mainRestrict hC η))
      (∑ c : C, cornerExtend hC c (cornerRestrict hC c η)),
    Lp.coeFn_finsetSum Finset.univ fun c : C => cornerExtend hC c (cornerRestrict hC c η),
    coeFn_mainExtend hC (mainRestrict hC η), hac.ae_le (CR.rep_ae_eq (mainPart ξ)), hall,
    ae_mem_puncturedStrip C] with x h₁ h₂ h₃ h₄ h₅ hS
  rw [he] at h₁
  rw [h₁, Pi.add_apply, h₂, Finset.sum_apply, Prod.fst_add, Prod.fst_sum, h₃, mainExtendField,
    jetPull_apply, rep_apply ξ hS, Finset.sum_congr rfl fun c _ => h₅ c, ← h₄]
  rfl

/-- The representative is real on the edges. -/
theorem rep_mem_edge (ξ : PuncturedSections d hC p) {x : ℝ × ℝ} (hx : x.1 = 0 ∨ x.1 = 1) :
    rep ξ x ∈ CR.realSubspace d := by
  by_cases hS : x ∈ puncturedStrip C
  · have hmem : ∀ (η : chartSpace (CR.realSubspace d) p) (y : ℝ × ℝ), y.1 = 0 ∨ y.1 = 1 →
        CR.rep η y ∈ CR.realSubspace d := by
      rintro η ⟨s, t⟩ (rfl | rfl)
      exacts [CR.rep_mem_left η t, CR.rep_mem_right η t]
    rw [rep_apply ξ hS]
    refine add_mem (Submodule.smul_mem _ _ (hmem _ _ hx))
      (sum_mem fun c _ => Submodule.smul_mem _ _ (hmem _ _ ?_))
    simpa [holoMap, Complex.equivRealProdCLM_apply] using
      re_cornerMap_eq_zero_or_one (c := (c : ℝ))
      (z := Complex.equivRealProdCLM.symm x)
      (by simpa [Complex.equivRealProdCLM_symm_apply] using hx)
  · rw [rep_of_notMem ξ hS]
    exact zero_mem _

/-- The cutoff away from the punctures is bounded by their number plus one. -/
theorem abs_mainCut_le (C : Finset ℝ) (x : ℝ × ℝ) : |mainCut hole C x| ≤ C.card + 1 := by
  have h0 : ∀ c ∈ C, punctureCut hole c x ∈ Icc (0 : ℝ) 1 := fun c _ => profile_mem_Icc _ _ _
  have h1 : ∑ c ∈ C, punctureCut hole c x ≤ C.card := by
    simpa using Finset.sum_le_card_nsmul C _ 1 fun c hc => (h0 c hc).2
  have h2 := Finset.sum_nonneg fun c hc => (h0 c hc).1
  rw [mainCut, abs_le]
  constructor <;> linarith

/-- The values of a section are bounded by its norm. -/
theorem exists_norm_rep_le (hp : 2 < p) (hp' : p ≠ ∞) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ξ : PuncturedSections d hC p) (x : ℝ × ℝ), ‖rep ξ x‖ ≤ K * ‖ξ‖ := by
  obtain ⟨K, hK, h⟩ := TR.exists_norm_rep_le (d := d) (p := p)
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d) hp hp'
  refine ⟨K * ((C.card + 1) * ‖(mainPart : PuncturedSections d hC p →L[ℝ] _)‖ +
    ∑ c : C, ‖(cornerPart c : PuncturedSections d hC p →L[ℝ] _)‖), by positivity, fun ξ x => ?_⟩
  by_cases hx : x ∈ puncturedStrip C
  · rw [rep_apply ξ hx, mul_assoc, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun c _ => ?_)))
    · rw [norm_smul, Real.norm_eq_abs, mul_assoc, mul_left_comm K]
      exact mul_le_mul (abs_mainCut_le C x) ((h _ x hx.1).trans (mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.le_opNorm _ _) hK)) (norm_nonneg _) (by positivity)
    · rw [norm_smul, Real.norm_eq_abs]
      have hc : |punctureCut outer c x| ≤ 1 := by
        have hp1 := profile_mem_Icc (17 / 256) (9 / 128)
          (cornerSize c (Complex.equivRealProdCLM.symm x))
        exact abs_le.2 ⟨le_trans (by norm_num) hp1.1, hp1.2⟩
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans
        ((h _ _ (mapsTo_holoMap_cornerMap hx.1)).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hK))
  · rw [rep_of_notMem ξ hx, norm_zero]
    positivity

/-- The height in the coordinate at a puncture. -/
theorem exp_height_cornerMap {c : ℝ} {x : ℝ × ℝ}
    (hx : cornerSize c (Complex.equivRealProdCLM.symm x) ≠ 0) :
    Real.exp (2 * π * (holoMap (cornerMap c) x).2) =
      cornerSize c (Complex.equivRealProdCLM.symm x) := by
  set z := Complex.equivRealProdCLM.symm x
  have hne : cornerExp c z - 1 ≠ 0 := fun h => hx (by simp [cornerSize, z, h])
  have h1 : (holoMap (cornerMap c) x).2 = (cornerMap c z).im := by
    simp [holoMap, z, Complex.equivRealProdCLM_apply]
  rw [h1, im_cornerMap, cornerSize, Complex.normSq_eq_norm_sq,
    show 2 * π * (Real.log ‖cornerExp c z - 1‖ / π) = 2 * Real.log ‖cornerExp c z - 1‖ by
      field_simp,
    mul_comm, Real.exp_mul, Real.exp_log (norm_pos_iff.2 hne), Real.rpow_two]

/-- The representative is small high up, low down and close to the punctures. -/
theorem exists_norm_rep_le_of_end (hp : 2 < p) (hp' : p ≠ ∞) (ξ : PuncturedSections d hC p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ x ∈ puncturedStrip C, (T ≤ |x.2| ∨ ∃ c ∈ C,
      cornerSize c (Complex.equivRealProdCLM.symm x) ≤ Real.exp (-(2 * π * T))) →
        ‖rep ξ x‖ ≤ ε := by
  obtain ⟨T₀, hT₀⟩ := TR.exists_norm_rep_le_of_large hp hp' (mainPart ξ)
    (div_pos hε (show (0 : ℝ) < C.card + 1 by positivity))
  choose Tc hTc using fun c : C => TR.exists_norm_rep_le_of_large hp hp' (cornerPart c ξ) hε
  obtain ⟨R, hR⟩ := (C.finite_toSet.image fun c => |c|).bddAbove
  obtain ⟨M, hM⟩ := (Finset.univ.image Tc).bddAbove
  refine ⟨max (max T₀ (R + 1)) (max (max M 1) 0), fun x hx hend => ?_⟩
  rw [rep_apply ξ hx]
  set T := max (max T₀ (R + 1)) (max (max M 1) 0)
  have hfar : ∀ c ∈ C, T ≤ |x.2| →
      ¬cornerSize c (Complex.equivRealProdCLM.symm x) < 1 / 4 := fun c hc h hlt => by
    have h1 := abs_lt.1 (abs_sub_lt_of_cornerSize_lt hlt)
    have h2 := abs_le.1 (hR ⟨c, hc, rfl⟩)
    simp [Complex.equivRealProdCLM_symm_apply] at h1
    have : R + 1 ≤ T := (le_max_right _ _).trans (le_max_left _ _)
    rcases abs_cases x.2 with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith
  rcases hend with h | ⟨c, hc, h⟩
  · rw [Finset.sum_eq_zero fun c _ => by
      rw [show punctureCut outer c x = 0 from profile_of_ge (by norm_num)
        (by linarith [not_lt.1 (hfar c c.2 h)]), zero_smul], add_zero, norm_smul]
    calc ‖mainCut hole C x‖ * ‖CR.rep (mainPart ξ) x‖
        ≤ (C.card + 1) * (ε / (C.card + 1)) :=
          mul_le_mul (abs_mainCut_le C x)
            (hT₀ x hx.1 (((le_max_left _ _).trans (le_max_left _ _)).trans h)) (norm_nonneg _)
            (by positivity)
      _ = ε := by field_simp
  · have hT1 : (1 : ℝ) ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have he : Real.exp (-(2 * π * T)) < 1 / 256 := by
      have h8 : (8 : ℝ) * Real.log 2 < 2 * π * T := by
        have := Real.log_two_lt_d9
        nlinarith [Real.pi_gt_three]
      rw [show (1 / 256 : ℝ) = Real.exp (-(8 * Real.log 2)) by
        rw [Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log two_pos]; norm_num]
      exact Real.exp_lt_exp.2 (by linarith)
    have hlt := h.trans_lt he
    have hmain : mainCut hole C x = 0 :=
      (mainCut_eventually_eq_zero hC (a := 1 / 128) (b := 1 / 64) (by norm_num) (by norm_num) hc
        (hlt.trans (by norm_num))).eq_of_nhds
    rw [hmain, zero_smul, zero_add, Finset.sum_eq_single_of_mem (⟨c, hc⟩ : C) (Finset.mem_univ _)
      fun b _ hb => ?_, norm_smul]
    · refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
        (hTc ⟨c, hc⟩ _ (mapsTo_holoMap_cornerMap hx.1) ?_)
      · rw [show punctureCut outer c x = 1 from profile_of_le (by norm_num) (by linarith),
          norm_one]
      · rw [← exp_height_cornerMap (hx.2 c hc), Real.exp_le_exp] at h
        have hM' : Tc ⟨c, hc⟩ ≤ T := (hM (Finset.mem_image_of_mem Tc (Finset.mem_univ _))).trans
          ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
        have : (holoMap (cornerMap c) x).2 ≤ -T := by nlinarith [Real.pi_pos]
        linarith [neg_le_abs (holoMap (cornerMap c) x).2]
    · have hge := hC.le_cornerSize hc b.2 (fun e => hb (Subtype.ext e.symm))
        (hlt.trans (by norm_num))
      rw [show punctureCut outer b x = 0 from profile_of_ge (by norm_num) (by linarith), zero_smul]

set_option maxSynthPendingDepth 3 in
/-- The value and the two scaled derivatives of a section, as jets in the sense of gluing. -/
theorem exists_jets (hp : 2 < p) (hp' : p ≠ ∞) :
    ∃ J : GLUB.Jets (puncturedMeasure C) p (Fin d → ℂ) (PuncturedSections d hC p),
      ∀ ξ : PuncturedSections d hC p, ∀ᵐ x ∂puncturedMeasure C,
        J.val ξ x = rep ξ x ∧
        J.ds ξ x =
          ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)) x).2.1 ∧
        J.dt ξ x =
          ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (puncturedMeasure C)) x).2.2 := by
  obtain ⟨K, hK, hKb⟩ := exists_norm_rep_le (d := d) (hC := hC) hp hp'
  set E := Fin d → ℂ
  set L₀ : E × E × E →L[ℝ] E := ContinuousLinearMap.fst ℝ E (E × E)
  set L₁ : E × E × E →L[ℝ] E :=
    (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))
  set L₂ : E × E × E →L[ℝ] E :=
    (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))
  set S : PuncturedSections d hC p →L[ℝ] Lp (E × E × E) p (puncturedMeasure C) :=
    Submodule.subtypeL _
  have hco : ∀ (L : E × E × E →L[ℝ] E) (ξ : PuncturedSections d hC p),
      (L.compLpL p _).comp S ξ =ᵐ[puncturedMeasure C]
        fun x => L ((ξ : Lp (E × E × E) p (puncturedMeasure C)) x) :=
    fun L ξ => L.coeFn_compLpL (ξ : Lp (E × E × E) p (puncturedMeasure C))
  refine ⟨{ val := (L₀.compLpL p _).comp S
            ds := (L₁.compLpL p _).comp S
            dt := (L₂.compLpL p _).comp S
            supConst := K
            supConst_nonneg := hK
            ae_norm_val_le := fun ξ => ?_ }, fun ξ => ?_⟩
  · filter_upwards [hco L₀ ξ, rep_ae_eq ξ] with x hx hx'
    exact (congrArg norm (hx.trans hx')).trans_le (hKb ξ x)
  · filter_upwards [hco L₀ ξ, hco L₁ ξ, hco L₂ ξ, rep_ae_eq ξ] with x a b c e
    exact ⟨a.trans e, b, c⟩

end FloerAnalysis.Punctured
