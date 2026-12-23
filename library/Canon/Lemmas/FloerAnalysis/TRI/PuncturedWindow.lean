/-
Where the derivatives of the cutoffs of the punctured strip live, and the compactness they give.
-/
import Canon.Lemmas.FloerAnalysis.CR.EquicontinuousReps
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOperator

/-!
# The supports of the derivatives of the cutoffs

The cutoffs of the charts of the punctured strip are constant outside a window of bounded heights
and away from the punctures.  A substitution that only sees a band of bounded heights in a chart
is compact on maps of class `W^{1,p}`, so the terms of order zero that the transfers add to the
operators are compact.

## Main results

* `FloerAnalysis.Punctured.isCompactOperator_comp_value`: a map that only sees a band is compact.
* `FloerAnalysis.Punctured.mem_window_of_main`, `FloerAnalysis.Punctured.mem_window_of_corner`:
  the derivatives of the cutoffs live in the window.
-/

open MeasureTheory Set Filter Topology HeegaardFloer
open scoped ENNReal NNReal Real ContDiff

noncomputable section

namespace FloerAnalysis.Punctured

open CR

variable {d : ℕ} {C : Finset ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- One on the heights of absolute value at most `R`, zero from `R + 1` on. -/
def bandCut (R : ℝ) (t : ℝ) : ℝ :=
  profile R (R + 1) t * profile R (R + 1) (-t)

/-- The band cutoff as a term of order zero. -/
def bandTerm (R : ℝ) (x : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  bandCut R x.2 • ContinuousLinearMap.id ℝ (Fin d → ℂ)

/-- The band cutoff is one on the band. -/
theorem bandCut_of_abs_le {R t : ℝ} (h : |t| ≤ R) : bandCut R t = 1 := by
  rw [bandCut, profile_of_le (by linarith) (le_of_abs_le h),
    profile_of_le (by linarith) ((neg_le_abs t).trans h), one_mul]

/-- The band term is continuous, bounded by one and zero far out. -/
theorem bandTerm_props (R : ℝ) :
    Continuous (bandTerm (d := d) R) ∧ (∀ x, ‖bandTerm (d := d) R x‖ ≤ 1) ∧
      ∀ x : ℝ × ℝ, R + 1 ≤ |x.2| → bandTerm (d := d) R x = 0 := by
  refine ⟨(((contDiff_profile R (R + 1)).continuous.comp continuous_snd).mul
      ((contDiff_profile R (R + 1)).continuous.comp continuous_snd.neg)).smul continuous_const,
    fun x => ?_, fun x hx => ?_⟩
  · have h1 := profile_mem_Icc R (R + 1) x.2
    have h2 := profile_mem_Icc R (R + 1) (-x.2)
    rw [bandTerm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ bandCut R x.2 from mul_nonneg h1.1 h2.1)]
    exact mul_le_one₀ (mul_le_one₀ h1.2 h2.1 h2.2) (norm_nonneg _)
      ContinuousLinearMap.norm_id_le
  · rw [bandTerm, bandCut]
    rcases le_abs.1 hx with h | h
    · rw [profile_of_ge (lt_add_one R) h, zero_mul]
      exact zero_smul ℝ (ContinuousLinearMap.id ℝ (Fin d → ℂ))
    · rw [profile_of_ge (lt_add_one R) h, mul_zero]
      exact zero_smul ℝ (ContinuousLinearMap.id ℝ (Fin d → ℂ))

/-- The term of order zero read on the maps of the sections. -/
theorem zeroOrder_eq_coeffMap {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ContinuousOn A (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (hb : ∃ B, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖A x‖ ≤ B)
    (ξ : chartSpace (realSubspace d) p) :
    zeroOrder A ξ = coeffMap A (valueLp (volume.restrict strip)
      (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip))) := by
  refine Lp.ext ?_
  filter_upwards [zeroOrder_ae_eq hA hb ξ, rep_ae_eq ξ,
    coeffMap_ae_eq hA hb (valueLp (volume.restrict strip)
      (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip))),
    (jetValue d).coeFn_compLpL
      (ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip))]
    with x e₁ e₂ e₃ e₄
  exact e₁.trans ((congrArg (A x) (e₂.symm.trans e₄.symm)).trans e₃.symm)

/-- Multiplication by the band cutoff on the maps of the strip. -/
def bandMap (R : ℝ) :
    Lp (Fin d → ℂ) p (volume.restrict strip) →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip) :=
  coeffMap (bandTerm R)

/-- The values of that multiplication. -/
theorem coeFn_bandMap (R : ℝ) (f : Lp (Fin d → ℂ) p (volume.restrict strip)) :
    bandMap R f =ᵐ[volume.restrict strip] fun x => bandTerm R x (f x) :=
  coeffMap_ae_eq (bandTerm_props R).1.continuousOn ⟨1, fun x _ => (bandTerm_props R).2.1 x⟩ f

/-- **A map that only sees a band is compact on sections.** -/
theorem isCompactOperator_comp_value (hp : 2 < p) (hp' : p ≠ ⊤) {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (G : Lp (Fin d → ℂ) p (volume.restrict strip) →L[ℝ] Z) {R : ℝ}
    (hG : ∀ f, G (bandMap R f) = G f) :
    IsCompactOperator (G ∘L valueLp (volume.restrict strip) ∘L
      (chartSpace (realSubspace d) p).subtypeL) := by
  obtain ⟨hc, hb, hz⟩ := bandTerm_props (d := d) R
  let K₀ : chartSpace (realSubspace d) p →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip) :=
    zeroOrder (bandTerm R)
  have hK : IsCompactOperator K₀ := isCompactOperator_zeroOrder (F₀ := fun _ => realSubspace d)
    (F₁ := fun _ => realSubspace d) (p := p) (hasEquicontinuousReps hp hp' _ _) hc.continuousOn
    ⟨1, fun x _ => hb x⟩ fun ε hε => ⟨R + 1, fun x _ hx => by rw [hz x hx, norm_zero]; exact hε.le⟩
  refine Eq.mpr (congrArg IsCompactOperator (funext fun ξ => ?_)) (hK.clm_comp G)
  exact (hG _).symm.trans
    (congrArg G (zeroOrder_eq_coeffMap hc.continuousOn ⟨1, fun x _ => hb x⟩ ξ).symm)

/-- A substitution that only sees a band does not notice the band cutoff. -/
theorem substitution_bandTerm {β : Type*} {mβ : MeasurableSpace β} {ν : Measure β}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {A : Set β} {τ : β → ℝ × ℝ}
    {M : β → (Fin d → ℂ) →L[ℝ] G} {c B : ℝ≥0} (h : IsSubstitution ν (volume.restrict strip) A τ M c B)
    {R : ℝ} (hR : ∀ᵐ x ∂ν, x ∈ A → M x ≠ 0 → |(τ x).2| ≤ R)
    (f : Lp (Fin d → ℂ) p (volume.restrict strip)) :
    substitution h (bandMap R f) = substitution h f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_substitution h (bandMap R f), coeFn_substitution h f,
    h.congr_ae (coeFn_bandMap R f), hR] with x e₁ e₂ e₃ e₄
  rw [e₁, e₂, e₃]
  by_cases hx : x ∈ A
  · simp only [substitutionFun, indicator_of_mem hx]
    by_cases h0 : M x = 0
    · simp [h0]
    · simp [bandTerm, bandCut_of_abs_le (e₄ hx h0)]
  · simp [substitutionFun, hx]

/-- A composite of two substitutions that only sees a band does not notice the band cutoff. -/
theorem substitution_comp_bandTerm {β γ : Type*} {mβ : MeasurableSpace β}
    {mγ : MeasurableSpace γ} {ν : Measure β} {ρ : Measure γ} {G H : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] {A : Set β} {τ : β → ℝ × ℝ}
    {M : β → (Fin d → ℂ) →L[ℝ] G} {A' : Set γ} {τ' : γ → β} {M' : γ → G →L[ℝ] H} {c c' B B' : ℝ≥0}
    (h : IsSubstitution ν (volume.restrict strip) A τ M c B)
    (h' : IsSubstitution ρ ν A' τ' M' c' B') {R : ℝ}
    (hR : ∀ᵐ y ∂ρ, y ∈ A' → τ' y ∈ A → M' y ≠ 0 → |(τ (τ' y)).2| ≤ R)
    (f : Lp (Fin d → ℂ) p (volume.restrict strip)) :
    substitution h' (substitution h (bandMap R f)) =
      substitution h' (substitution h f) := by
  refine Lp.ext ?_
  filter_upwards [substitution_comp_ae h h' (coeFn_bandMap R f),
    substitution_comp_ae h h' (ae_eq_refl (f : ℝ × ℝ → Fin d → ℂ)), hR] with y e₁ e₂ e₃
  rw [e₁, e₂]
  by_cases hy : y ∈ A'
  · simp only [substitutionFun, indicator_of_mem hy]
    by_cases h0 : M' y = 0
    · simp [h0]
    by_cases hA : τ' y ∈ A
    · simp [indicator_of_mem hA, bandTerm, bandCut_of_abs_le (e₃ hy hA h0)]
    · simp [indicator_of_notMem hA]
  · simp [substitutionFun, hy]

/-- Heights up to `R` and away from the punctures. -/
def window (C : Finset ℝ) (R : ℝ) : Set (ℝ × ℝ) :=
  {z | |z.2| ≤ R ∧ ∀ c ∈ C, 1 / 256 ≤ cornerSize c (Complex.equivRealProdCLM.symm z)}

/-- A height beyond every puncture. -/
theorem exists_heightBound (C : Finset ℝ) : ∃ R, 1 ≤ R ∧ ∀ c ∈ C, |c| + 1 / 4 ≤ R := by
  obtain ⟨R, hR⟩ := (C.finite_toSet.image fun c => |c| + 1 / 4).bddAbove
  exact ⟨max R 1, le_max_right _ _, fun c hc => (hR ⟨c, hc, rfl⟩).trans (le_max_left _ _)⟩

/-- Near a puncture the height is bounded. -/
theorem abs_le_of_cornerSize_lt {c R : ℝ} (hR : |c| + 1 / 4 ≤ R) {z : ℝ × ℝ}
    (h : cornerSize c (Complex.equivRealProdCLM.symm z) < 1 / 4) : |z.2| ≤ R := by
  have h1 := abs_sub_lt_of_cornerSize_lt h
  simp only [Complex.equivRealProdCLM_symm_apply] at h1
  simp at h1
  have h2 := abs_sub_abs_le_abs_sub z.2 c
  linarith

/-- A height whose exponential lies in a fixed range is bounded by one. -/
theorem abs_le_one_of_exp {t : ℝ} (h₁ : 1 / 256 ≤ Real.exp (2 * π * t))
    (h₂ : Real.exp (2 * π * t) ≤ 1 / 4) : |t| ≤ 1 := by
  have hπ := Real.pi_gt_three
  have h6 : (256 : ℝ) < Real.exp 6 := by
    rw [show (6 : ℝ) = (6 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    calc (256 : ℝ) < 2.7 ^ 6 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 6
  refine abs_le.2 ⟨?_, ?_⟩ <;> by_contra! hlt
  · have h3 : Real.exp (2 * π * t) ≤ Real.exp (-6) := Real.exp_le_exp.2 (by nlinarith)
    rw [Real.exp_neg] at h3
    have h4 : (Real.exp 6)⁻¹ < 1 / 256 := by
      rw [one_div]
      exact inv_strictAnti₀ (by norm_num) h6
    linarith
  · linarith [Real.one_le_exp (show 0 ≤ 2 * π * t by nlinarith)]

/-- Below the height `-1` in the coordinate at a puncture one is very close to it. -/
theorem exp_lt_of_lt_neg_one {t : ℝ} (h : t < -1) : Real.exp (2 * π * t) < 1 / 256 := by
  by_contra! hle
  by_cases h4 : Real.exp (2 * π * t) ≤ 1 / 4
  · linarith [(abs_le.1 (abs_le_one_of_exp hle h4)).1]
  · have : Real.exp (2 * π * t) ≤ Real.exp (-2) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_gt_three])
    rw [Real.exp_neg] at this
    have h2 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 2
    have h2' : (Real.exp 2)⁻¹ ≤ 1 / 4 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) h2
    linarith

/-- The differential of the cutoff away from the punctures lives in the window. -/
theorem mem_window_of_main (hC : IsSpaced C) {R a b : ℝ} (hR : ∀ c ∈ C, |c| + 1 / 4 ≤ R)
    (ha : 1 / 256 ≤ a) (hab : a < b) (hb : b < 1 / 12) {x : ℝ × ℝ}
    (h : fderiv ℝ (mainCut (profile a b) C) x ≠ 0) : x ∈ window C R := by
  refine ⟨?_, fun c hc => not_lt.1 fun hlt => h ?_⟩
  · by_contra hx
    have hall : ∀ c ∈ C, punctureCut (profile a b) c =ᶠ[𝓝 x] fun _ => 0 := fun c hc =>
      punctureCut_eventually_eq_zero hab (hb.trans_le (not_lt.1 fun hlt =>
        hx (abs_le_of_cornerSize_lt (hR c hc) (hlt.trans (by norm_num)))))
    have h0 : mainCut (profile a b) C =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [C.eventually_all.2 fun c hc => hall c hc] with y hy
      rw [mainCut, Finset.sum_eq_zero hy, sub_zero]
    exact h (by rw [h0.fderiv_eq, fderiv_fun_const]; rfl)
  · rw [(mainCut_eventually_eq_zero hC hab hb.le hc (hlt.trans_le ha)).fderiv_eq,
      fderiv_fun_const]
    rfl

/-- The differential of a cutoff in the coordinate at a puncture lives at bounded heights. -/
theorem exp_mem_of_endCut {a b : ℝ} (hab : a < b) {y : ℝ × ℝ}
    (h : fderiv ℝ (endCut (profile a b)) y ≠ 0) : Real.exp (2 * π * y.2) ∈ Icc a b := by
  refine ⟨not_lt.1 fun hlt => h ?_, not_lt.1 fun hlt => h ?_⟩
  · have h0 : endCut (profile a b) =ᶠ[𝓝 y] fun _ => 1 := by
      filter_upwards [(isOpen_lt (show Continuous fun y : ℝ × ℝ => Real.exp (2 * π * y.2) by
        fun_prop) (continuous_const (y := a))).mem_nhds hlt] with z hz
      exact profile_of_le hab hz.le
    rw [h0.fderiv_eq, fderiv_fun_const]
    rfl
  · rw [(endCut_eventually_eq_zero hab hlt).fderiv_eq, fderiv_fun_const]
    rfl

/-- The differential of a cutoff at a puncture lives at bounded moduli. -/
theorem cornerSize_mem_of_punctureCut {a b c : ℝ} (hab : a < b) {x : ℝ × ℝ}
    (h : fderiv ℝ (punctureCut (profile a b) c) x ≠ 0) :
    cornerSize c (Complex.equivRealProdCLM.symm x) ∈ Icc a b := by
  refine ⟨not_lt.1 fun hlt => h ?_, not_lt.1 fun hlt => h ?_⟩
  · have h0 : punctureCut (profile a b) c =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [(isOpen_lt (contDiff_cornerSize c).continuous
        (continuous_const (y := a))).mem_nhds hlt] with z hz
      exact profile_of_le hab hz.le
    rw [h0.fderiv_eq, fderiv_fun_const]
    rfl
  · rw [(punctureCut_eventually_eq_zero hab hlt).fderiv_eq, fderiv_fun_const]
    rfl

/-- The point over a height where the cutoff at a puncture varies lies in the window. -/
theorem mem_window_of_corner (hC : IsSpaced C) {R : ℝ} (hR : ∀ c ∈ C, |c| + 1 / 4 ≤ R) {c : ℝ}
    (hc : c ∈ C) {a b : ℝ} (ha : 1 / 256 ≤ a) (hab : a < b) (hb : b < 1 / 12) {y : ℝ × ℝ}
    (hy : y ∈ interior strip) (h : fderiv ℝ (endCut (profile a b)) y ≠ 0) :
    holoMap (cornerInv c) y ∈ window C R := by
  have he := exp_mem_of_endCut hab h
  have hs := cornerSize_holoMap_cornerInv (c := c) hy
  refine ⟨abs_le_of_cornerSize_lt (hR c hc) (hs ▸ he.2.trans_lt (hb.trans (by norm_num))), fun e hec => ?_⟩
  by_cases heq : c = e
  · subst heq
    rw [hs]
    exact ha.trans he.1
  · exact le_trans (by norm_num) (hC.le_cornerSize hc hec heq (hs ▸ he.2.trans_lt hb))

/-- A point of the window near a puncture has bounded height in the coordinate there. -/
theorem abs_le_one_of_window {R : ℝ} {c : ℝ} (hc : c ∈ C) {z : ℝ × ℝ} (hz : z ∈ window C R)
    (h : z ∈ punctureRegion c) : |(holoMap (cornerMap c) z).2| ≤ 1 := by
  refine abs_le_one_of_exp ?_ ?_ <;> rw [exp_holoMap_cornerMap h.1]
  · exact hz.2 c hc
  · exact h.2.le.trans (by norm_num)

end FloerAnalysis.Punctured
