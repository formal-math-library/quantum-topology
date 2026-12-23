/-
Decaying maps as sections of the punctured strip.
-/
import Canon.Lemmas.FloerAnalysis.TR.SectionSpace.Decay
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedClassical
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedPieces

/-!
# Decaying maps as sections of the punctured strip

A map of class `C¹` on the closed strip without the punctures that is real on the edges and whose
value and differential decay exponentially in each chart, that is at both ends of the strip and
in the coordinate at each puncture, is a section of the punctured strip.  Sections given by maps
with common decay converge when the maps and their differentials converge pointwise inside the
strip: both facts are those of the strip in each chart.

## Main definitions and results

* `FloerAnalysis.Punctured.HasPuncturedDecay`: the decay.
* `FloerAnalysis.Punctured.exists_section_of_decay`: the section.
* `FloerAnalysis.Punctured.tendsto_section_of_decay`: convergence of sections.
-/

open MeasureTheory Set Filter Topology HeegaardFloer
open scoped Real ContDiff ENNReal

noncomputable section

namespace FloerAnalysis.Punctured

variable {C : Finset ℝ} {d : ℕ}

/-- The map `f` is of class `C¹` on the strip without the punctures and real on the edges; away
from the punctures it and its differential are bounded by `K e^{-k |t|}`, and in the coordinate
at each puncture, where the partition lives, by `K e^{k t}`. -/
structure HasPuncturedDecay (C : Finset ℝ) (K k : ℝ) (f : ℝ × ℝ → Fin d → ℂ) : Prop where
  contDiffOn : ContDiffOn ℝ 1 f (puncturedStrip C)
  edge_mem : ∀ x ∈ puncturedStrip C, x.1 = 0 ∨ x.1 = 1 → f x ∈ CR.realSubspace d
  main_le : ∀ x ∈ puncturedStrip C,
    (∀ c ∈ C, 1 / 256 ≤ cornerSize c (Complex.equivRealProdCLM.symm x)) →
      ‖f x‖ ≤ K * Real.exp (-k * |x.2|) ∧
        ‖fderivWithin ℝ f strip x‖ ≤ K * Real.exp (-k * |x.2|)
  corner_le : ∀ c ∈ C, ∀ y ∈ strip, Real.exp (2 * π * y.2) ≤ 1 / 16 →
    ‖f (holoMap (cornerInv c) y)‖ ≤ K * Real.exp (k * y.2) ∧
      ‖fderivWithin ℝ (fun w => f (holoMap (cornerInv c) w)) strip y‖ ≤ K * Real.exp (k * y.2)

/-- The points of the plane deep in the coordinate at a puncture. -/
theorem isOpen_deep : IsOpen {y : ℝ × ℝ | Real.exp (2 * π * y.2) < 1 / 12} :=
  isOpen_lt (by fun_prop) continuous_const

/-- Deep in the coordinate at a puncture its inverse is smooth, also on the edges. -/
theorem contDiffAt_cornerInv {c : ℝ} {y : ℝ × ℝ} (hy : y.2 < 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (holoMap (cornerInv c)) y := by
  set w := Complex.equivRealProdCLM.symm y
  have hlt : ‖Complex.exp (-(π * Complex.I * w))‖ < 1 := by
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    simp [w, Complex.equivRealProdCLM_symm_apply]
    nlinarith [Real.pi_pos]
  have hs : 1 - Complex.exp (-(π * Complex.I * w)) ∈ Complex.slitPlane := Or.inl (by
    have := Complex.re_le_norm (Complex.exp (-(π * Complex.I * w)))
    simp only [Complex.sub_re, Complex.one_re]
    linarith)
  have h : ContDiffAt ℂ n (cornerInv c) w :=
    contDiffAt_const.add (((Complex.contDiffAt_log hs).comp w
      (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id).neg.cexp)).div_const _)
  have h₁ : ContDiffAt ℝ n (cornerInv c) (Complex.equivRealProdCLM.symm y) := h.restrict_scalars ℝ
  have h₂ : ContDiffAt ℝ n (fun z => cornerInv c (Complex.equivRealProdCLM.symm z)) y :=
    h₁.comp y Complex.equivRealProdCLM.symm.contDiff.contDiffAt
  exact Complex.equivRealProdCLM.contDiff.contDiffAt.comp y h₂

/-- Deep in the coordinate at a puncture the inverse lands in the strip without the punctures and
carries the edges to edges. -/
theorem cornerInv_mem (hC : IsSpaced C) {c : ℝ} (hc : c ∈ C) {y : ℝ × ℝ} (hy : y ∈ strip)
    (hdeep : Real.exp (2 * π * y.2) < 1 / 12) :
    holoMap (cornerInv c) y ∈ puncturedStrip C ∧
      (y.1 = 0 ∨ y.1 = 1 →
        (holoMap (cornerInv c) y).1 = 0 ∨ (holoMap (cornerInv c) y).1 = 1) := by
  set w := Complex.equivRealProdCLM.symm y with hw
  have hre : w.re ∈ Icc (0 : ℝ) 1 := by
    simpa [hw, Complex.equivRealProdCLM_symm_apply] using hy.1
  have him : w.im = y.2 := by simp [hw, Complex.equivRealProdCLM_symm_apply]
  have hne : Complex.exp (-(π * Complex.I * w)) ≠ 1 := fun h => by
    have h' := congrArg (‖·‖) h
    simp only [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at h'
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, zero_mul, Complex.mul_im, add_zero,
      zero_sub, neg_neg, him, mul_eq_zero, Real.pi_ne_zero, false_or] at h'
    rw [h'] at hdeep
    norm_num at hdeep
  have hsz := (cornerMap_cornerInv_closed (c := c) hre hne).2
  rw [him] at hsz
  have hsymm : Complex.equivRealProdCLM.symm (holoMap (cornerInv c) y) = cornerInv c w :=
    ContinuousLinearEquiv.symm_apply_apply _ _
  refine ⟨⟨⟨(re_cornerInv hre).1, trivial⟩, fun b hb => ?_⟩, fun he => ?_⟩
  · rw [hsymm]
    by_cases hbc : b = c
    · rw [hbc, hsz]
      exact (Real.exp_pos _).ne'
    · have := hC.le_cornerSize hc hb (Ne.symm hbc) (hsz ▸ hdeep)
      linarith
  · exact (re_cornerInv hre).2 (by
      simpa [hw, Complex.equivRealProdCLM_symm_apply] using he)

/-- The cutoff away from the punctures is bounded by their number plus one. -/
theorem abs_mainCut_inner_le (C : Finset ℝ) (x : ℝ × ℝ) : |mainCut inner C x| ≤ C.card + 1 := by
  have h0 : ∀ c ∈ C, punctureCut inner c x ∈ Icc (0 : ℝ) 1 := fun c _ => profile_mem_Icc _ _ _
  have h1 : ∑ c ∈ C, punctureCut inner c x ≤ C.card := by
    simpa using Finset.sum_le_card_nsmul C _ 1 fun c hc => (h0 c hc).2
  have h2 := Finset.sum_nonneg fun c hc => (h0 c hc).1
  rw [mainCut, abs_le]
  constructor <;> linarith

/-- A cut off map and its differential, where both are bounded. -/
theorem norm_smul_jet_le {χ : ℝ × ℝ → ℝ} {g : ℝ × ℝ → Fin d → ℂ} {x : ℝ × ℝ} {a b M : ℝ}
    (hx : x ∈ strip) (hχ : DifferentiableAt ℝ χ x) (hg : DifferentiableWithinAt ℝ g strip x)
    (ha : |χ x| ≤ a) (hb : ‖fderiv ℝ χ x‖ ≤ b) (h0 : ‖g x‖ ≤ M)
    (h1 : ‖fderivWithin ℝ g strip x‖ ≤ M) :
    ‖χ x • g x‖ ≤ (a + b) * M ∧ ‖fderivWithin ℝ (fun y => χ y • g y) strip x‖ ≤ (a + b) * M := by
  have ha0 := (abs_nonneg _).trans ha
  have hb0 := (norm_nonneg _).trans hb
  have hM := (norm_nonneg _).trans h0
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    calc |χ x| * ‖g x‖ ≤ a * M := mul_le_mul ha h0 (norm_nonneg _) ha0
      _ ≤ _ := by nlinarith
  · rw [(hχ.hasFDerivAt.hasFDerivWithinAt.fun_smul hg.hasFDerivWithinAt).fderivWithin
      (TR.uniqueDiffOn_strip x hx)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply]
    calc |χ x| * ‖fderivWithin ℝ g strip x‖ + ‖fderiv ℝ χ x‖ * ‖g x‖
        ≤ a * M + b * M := add_le_add (mul_le_mul ha h1 (norm_nonneg _) ha0)
          (mul_le_mul hb h0 (norm_nonneg _) hb0)
      _ = _ := by ring

variable {K k : ℝ}

/-- The two pieces of a decaying map in the charts decay as maps of the strip, with one constant
for all maps. -/
theorem exists_pieces_bound (hC : IsSpaced C) (hK : 0 ≤ K) :
    ∃ K', ∀ f : ℝ × ℝ → Fin d → ℂ, HasPuncturedDecay C K k f →
      (ContDiffOn ℝ 1 (fun x => mainCut inner C x • f x) strip ∧
        (∀ t : ℝ, mainCut inner C (0, t) • f (0, t) ∈ CR.realSubspace d ∧
          mainCut inner C (1, t) • f (1, t) ∈ CR.realSubspace d) ∧
        ∀ x ∈ strip, ‖mainCut inner C x • f x‖ ≤ K' * Real.exp (-k * |x.2|) ∧
          ‖fderivWithin ℝ (fun x => mainCut inner C x • f x) strip x‖ ≤
            K' * Real.exp (-k * |x.2|)) ∧
      ∀ c ∈ C, ContDiffOn ℝ 1 (fun y => endCut inner y • f (holoMap (cornerInv c) y)) strip ∧
        (∀ t : ℝ, endCut inner (0, t) • f (holoMap (cornerInv c) (0, t)) ∈ CR.realSubspace d ∧
          endCut inner (1, t) • f (holoMap (cornerInv c) (1, t)) ∈ CR.realSubspace d) ∧
        ∀ y ∈ strip, ‖endCut inner y • f (holoMap (cornerInv c) y)‖ ≤
            K' * Real.exp (-k * |y.2|) ∧
          ‖fderivWithin ℝ (fun y => endCut inner y • f (holoMap (cornerInv c) y)) strip y‖ ≤
            K' * Real.exp (-k * |y.2|) := by
  have hχ := contDiff_mainCut (P := inner) (contDiff_profile _ _) C
  have hψ := contDiff_endCut (P := inner) (contDiff_profile _ _)
  obtain ⟨M₁, hM₁⟩ := exists_bound_fderiv_mainCut C (a := 1 / 32) (b := 1 / 16)
    (by norm_num) (by norm_num)
  obtain ⟨M₂, hM₂⟩ := exists_bound_fderiv_endCut (a := 1 / 32) (b := 1 / 16)
    (by norm_num) (by norm_num)
  refine ⟨(C.card + 1 + |M₁| + (1 + |M₂|)) * K, fun f hf => ⟨?_, fun c hc => ?_⟩⟩
  · -- away from the punctures
    have hzero : ∀ x : ℝ × ℝ, (∃ c ∈ C, cornerSize c (Complex.equivRealProdCLM.symm x) < 1 / 256) →
        (fun y => mainCut inner C y • f y) =ᶠ[𝓝 x] fun _ => 0 := fun x ⟨c, hc, hlt⟩ =>
      (mainCut_eventually_eq_zero hC (a := 1 / 32) (b := 1 / 16) (by norm_num) (by norm_num) hc
        (hlt.trans (by norm_num))).mono fun y hy => by
          simp only [show mainCut inner C y = 0 from hy, zero_smul]
    have hfar : ∀ x ∈ strip, (¬∃ c ∈ C, cornerSize c (Complex.equivRealProdCLM.symm x) < 1 / 256) →
        x ∈ puncturedStrip C ∧
          ∀ c ∈ C, 1 / 256 ≤ cornerSize c (Complex.equivRealProdCLM.symm x) := fun x hx h => by
      push Not at h
      exact ⟨⟨hx, fun c hc h0 => absurd (h0 ▸ h c hc) (by norm_num)⟩, h⟩
    have hnhds : ∀ x ∈ puncturedStrip C, puncturedStrip C ∈ 𝓝[strip] x := fun x hx => by
      have ho : IsOpen {y : ℝ × ℝ | ∀ c ∈ C,
          cornerSize c (Complex.equivRealProdCLM.symm y) ≠ 0} := by
        simp only [ofPred_forall]
        exact isOpen_biInter_finset fun c _ =>
          isOpen_ne_fun (contDiff_cornerSize c).continuous continuous_const
      exact mem_nhdsWithin.2 ⟨_, ho, hx.2, fun y hy => ⟨hy.2, hy.1⟩⟩
    refine ⟨fun x hx => ?_, fun t => ?_, fun x hx => ?_⟩
    · by_cases h : ∃ c ∈ C, cornerSize c (Complex.equivRealProdCLM.symm x) < 1 / 256
      · exact contDiffWithinAt_const.congr_of_eventuallyEq
          ((hzero x h).filter_mono nhdsWithin_le_nhds) (hzero x h).eq_of_nhds
      · have hxP := (hfar x hx h).1
        exact ((hχ.of_le (by simp)).contDiffAt.contDiffWithinAt).smul
          ((hf.contDiffOn x hxP).mono_of_mem_nhdsWithin (hnhds x hxP))
    · have hreal : ∀ x ∈ strip, x.1 = 0 ∨ x.1 = 1 →
          mainCut inner C x • f x ∈ CR.realSubspace d := fun x hx he => by
        by_cases h : ∃ c ∈ C, cornerSize c (Complex.equivRealProdCLM.symm x) < 1 / 256
        · rw [show mainCut inner C x • f x = 0 from (hzero x h).eq_of_nhds]
          exact zero_mem _
        · exact Submodule.smul_mem _ _ (hf.edge_mem x (hfar x hx h).1 he)
      exact ⟨hreal _ ⟨by simp, trivial⟩ (Or.inl rfl), hreal _ ⟨by simp, trivial⟩ (Or.inr rfl)⟩
    · by_cases h : ∃ c ∈ C, cornerSize c (Complex.equivRealProdCLM.symm x) < 1 / 256
      · have h0 : 0 ≤ (C.card + 1 + |M₁| + (1 + |M₂|)) * K * Real.exp (-k * |x.2|) := by
          positivity
        have he : (fun y => mainCut inner C y • f y) =ᶠ[𝓝[strip] x] fun _ => (0 : Fin d → ℂ) :=
          (hzero x h).filter_mono nhdsWithin_le_nhds
        refine ⟨?_, ?_⟩
        · simpa [(hzero x h).eq_of_nhds] using h0
        · simpa [he.fderivWithin_eq (hzero x h).eq_of_nhds] using h0
      · obtain ⟨hxP, hge⟩ := hfar x hx h
        obtain ⟨hb0, hb1⟩ := hf.main_le x hxP hge
        obtain ⟨k₀, k₁⟩ := norm_smul_jet_le hx ((hχ.differentiable (by simp)) x)
          (((hf.contDiffOn x hxP).mono_of_mem_nhdsWithin (hnhds x hxP)).differentiableWithinAt
            one_ne_zero) (abs_mainCut_inner_le C x) ((hM₁ x hx).trans (le_abs_self _)) hb0 hb1
        have hle : ((C.card : ℝ) + 1 + |M₁|) * (K * Real.exp (-k * |x.2|)) ≤
            (C.card + 1 + |M₁| + (1 + |M₂|)) * K * Real.exp (-k * |x.2|) := by
          rw [← mul_assoc]
          gcongr ?_ * _ * _
          exact le_add_of_nonneg_right (by positivity)
        exact ⟨k₀.trans hle, k₁.trans hle⟩
  · -- in the coordinate at a puncture
    set τ := holoMap (cornerInv c) with hτ
    have hzero : ∀ y : ℝ × ℝ, 1 / 16 < Real.exp (2 * π * y.2) →
        (fun w => endCut inner w • f (τ w)) =ᶠ[𝓝 y] fun _ => 0 := fun y hy =>
      (endCut_eventually_eq_zero (a := 1 / 32) (b := 1 / 16) (by norm_num) hy).mono fun w hw => by
        simp only [show endCut inner w = 0 from hw, zero_smul]
    have hneg : ∀ y : ℝ × ℝ, Real.exp (2 * π * y.2) ≤ 1 / 16 → y.2 < 0 := fun y hy => by
      have : Real.exp (2 * π * y.2) < 1 := hy.trans_lt (by norm_num)
      nlinarith [Real.exp_lt_one_iff.1 this, Real.pi_pos]
    have hsm : ∀ y ∈ strip, Real.exp (2 * π * y.2) ≤ 1 / 16 →
        ContDiffWithinAt ℝ 1 (fun w => f (τ w)) strip y := fun y hy hle =>
      (hf.contDiffOn (τ y)
        (cornerInv_mem hC hc hy (hle.trans_lt (by norm_num))).1).comp_of_preimage_mem_nhdsWithin
        y (contDiffAt_cornerInv (hneg y hle)).contDiffWithinAt
        (mem_nhdsWithin.2 ⟨_, isOpen_deep,
          show Real.exp (2 * π * y.2) < 1 / 12 from hle.trans_lt (by norm_num),
          fun w hw => (cornerInv_mem hC hc hw.2 hw.1).1⟩)
    refine ⟨fun y hy => ?_, fun t => ?_, fun y hy => ?_⟩
    · by_cases h : 1 / 16 < Real.exp (2 * π * y.2)
      · exact contDiffWithinAt_const.congr_of_eventuallyEq
          ((hzero y h).filter_mono nhdsWithin_le_nhds) (hzero y h).eq_of_nhds
      · exact ((hψ.of_le (by simp)).contDiffAt.contDiffWithinAt).smul (hsm y hy (not_lt.1 h))
    · have hreal : ∀ y ∈ strip, y.1 = 0 ∨ y.1 = 1 →
          endCut inner y • f (τ y) ∈ CR.realSubspace d := fun y hy he => by
        by_cases h : 1 / 16 < Real.exp (2 * π * y.2)
        · rw [show endCut inner y • f (τ y) = 0 from (hzero y h).eq_of_nhds]
          exact zero_mem _
        · obtain ⟨hm, hedge⟩ := cornerInv_mem hC hc hy
            ((not_lt.1 h).trans_lt (by norm_num))
          exact Submodule.smul_mem _ _ (hf.edge_mem _ hm (hedge he))
      exact ⟨hreal _ ⟨by simp, trivial⟩ (Or.inl rfl), hreal _ ⟨by simp, trivial⟩ (Or.inr rfl)⟩
    · have h0 : 0 ≤ (C.card + 1 + |M₁| + (1 + |M₂|)) * K * Real.exp (-k * |y.2|) := by positivity
      by_cases h : 1 / 16 < Real.exp (2 * π * y.2)
      · have he : (fun w => endCut inner w • f (τ w)) =ᶠ[𝓝[strip] y] fun _ => (0 : Fin d → ℂ) :=
          (hzero y h).filter_mono nhdsWithin_le_nhds
        refine ⟨?_, ?_⟩
        · simpa [(hzero y h).eq_of_nhds] using h0
        · simpa [he.fderivWithin_eq (hzero y h).eq_of_nhds] using h0
      · obtain ⟨hb0, hb1⟩ := hf.corner_le c hc y hy (not_lt.1 h)
        have hexp : Real.exp (k * y.2) = Real.exp (-k * |y.2|) := by
          rw [abs_of_neg (hneg y (not_lt.1 h))]
          ring_nf
        rw [hexp] at hb0 hb1
        obtain ⟨k₀, k₁⟩ := norm_smul_jet_le hy ((hψ.differentiable (by simp)) y)
          ((hsm y hy (not_lt.1 h)).differentiableWithinAt one_ne_zero)
          (show |endCut inner y| ≤ 1 from abs_le.2 ⟨by
            linarith [(profile_mem_Icc (1 / 32) (1 / 16) (Real.exp (2 * π * y.2))).1,
              show endCut inner y = profile (1 / 32) (1 / 16) (Real.exp (2 * π * y.2)) from rfl],
            (profile_mem_Icc _ _ _).2⟩)
          ((hM₂ y hy).trans (le_abs_self _)) hb0 hb1
        have hle : (1 + |M₂|) * (K * Real.exp (-k * |y.2|)) ≤
            (C.card + 1 + |M₁| + (1 + |M₂|)) * K * Real.exp (-k * |y.2|) := by
          rw [← mul_assoc]
          gcongr ?_ * _ * _
          exact le_add_of_nonneg_left (by positivity)
        exact ⟨k₀.trans hle, k₁.trans hle⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {hC : IsSpaced C}

/-- The part at a puncture of a section, in the open strip. -/
theorem rep_cornerPart_eqOn (ξ : PuncturedSections d hC p) (c : C) :
    EqOn (CR.rep (cornerPart c ξ))
      (fun y => endCut inner y • rep ξ (holoMap (cornerInv (c : ℝ)) y)) openStrip := by
  set τ := holoMap (cornerInv (c : ℝ)) with hτ
  have hT : DifferentiableOn ℂ (cornerInv (c : ℝ)) complexStrip := fun w hw =>
    (hasDerivAt_cornerInv hw).differentiableAt.differentiableWithinAt
  have hψ := contDiff_endCut (P := inner) (contDiff_profile _ _)
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_openStrip
    ((CR.continuousOn_rep _).mono TR.openStrip_subset_strip)
    (hψ.continuous.continuousOn.smul ((continuousOn_rep ξ).comp (continuousOn_holoMap hT)
      fun y hy => interior_strip_subset (interior_strip_eq_openStrip.symm ▸
        mapsTo_holoMap mapsTo_cornerInv hy)))
  rw [restrict_openStrip]
  set η : Lp (TR.Jet d) p (puncturedMeasure C) := (ξ : Lp (TR.Jet d) p (puncturedMeasure C))
  filter_upwards [CR.rep_ae_eq (cornerPart c ξ), coeFn_cornerRestrict hC c η,
    (exists_isSubstitution_cornerRestrict (Fin d → ℂ) hC c).choose_spec.congr_ae
      (η' := fun x => (rep ξ x, (η x).2)) ((rep_ae_eq ξ).mono fun x hx => Prod.ext hx rfl),
    ae_restrict_mem_interior] with y h₁ h₂ h₃ hy
  rw [← h₁]
  show (cornerRestrict hC c η y).1 = _
  rw [h₂]
  by_cases hA : y ∈ endRegion
  · simp only [substitutionFun, indicator_of_mem hA] at h₃
    rw [h₃]
    simp [cornerRestrictField, hτ, endCut]
  · have h : ¬Real.exp (2 * π * y.2) < 1 / 12 := fun h => hA ⟨hy, h⟩
    rw [cornerRestrictField_eq_zero h,
      show endCut inner y = 0 from profile_of_ge (by norm_num) (by linarith [not_lt.1 h])]
    simp

/-- **A decaying map is a section.** -/
theorem exists_section_of_decay (hp' : p ≠ ⊤) (hK : 0 ≤ K) (hk : 0 < k)
    {f : ℝ × ℝ → Fin d → ℂ} (hf : HasPuncturedDecay C K k f) :
    ∃ ξ : PuncturedSections d hC p, EqOn (rep ξ) f (puncturedStrip C) := by
  obtain ⟨K', hK'⟩ := exists_pieces_bound (d := d) (k := k) hC hK
  obtain ⟨⟨hm1, hm2, hm3⟩, hc⟩ := hK' f hf
  obtain ⟨η, hη⟩ := TR.exists_section_of_decay (p := p) (F₀ := fun _ => CR.realSubspace d)
    (F₁ := fun _ => CR.realSubspace d) hp' hm1 hm2 hk hm3
  choose ζ hζ using fun c : C => TR.exists_section_of_decay (p := p)
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d) hp'
    (hc c c.2).1 (hc c c.2).2.1 hk (hc c c.2).2.2
  refine ⟨⟨mainExtend C η.1 + ∑ c : C, cornerExtend hC c (ζ c).1,
    add_mem (mainExtend_mem hC η.2) (sum_mem fun c _ => cornerExtend_mem hC c (ζ c).2)⟩, ?_⟩
  set ξ : PuncturedSections d hC p := ⟨mainExtend C η.1 + ∑ c : C, cornerExtend hC c (ζ c).1,
    add_mem (mainExtend_mem hC η.2) (sum_mem fun c _ => cornerExtend_mem hC c (ζ c).2)⟩
  have hac : puncturedMeasure C ≪ volume.restrict strip := withDensity_absolutelyContinuous _ _
  have hall : ∀ᵐ x ∂puncturedMeasure C, ∀ c : C,
      (cornerExtend hC c (ζ c).1 x).1 = punctureCut inner c x • f x := by
    refine ae_all_iff.2 fun c => ?_
    filter_upwards [coeFn_cornerExtend hC c (ζ c).1, ae_mem_interior C,
      (exists_isSubstitution_cornerExtend (Fin d → ℂ) hC c).choose_spec.choose_spec.congr_ae
        (hζ c)] with x hx hs hx'
    rw [hx]
    by_cases hA : x ∈ punctureRegion c
    · simp only [substitutionFun, indicator_of_mem hA] at hx'
      refine (congrArg Prod.fst hx').trans ?_
      rw [cornerExtendField, jetPull_apply]
      have hback : holoMap (cornerInv (c : ℝ)) (holoMap (cornerMap (c : ℝ)) x) = x := by
        simp only [holoMap, ContinuousLinearEquiv.symm_apply_apply,
          cornerInv_cornerMap (mem_interior_strip_iff.1 hs), ContinuousLinearEquiv.apply_symm_apply]
      simp only [TR.classicalJet, hback, endCut, exp_holoMap_cornerMap hs, smul_smul]
      congr 1
      rcases le_or_gt (1 / 16) (cornerSize c (Complex.equivRealProdCLM.symm x)) with h | h
      · show punctureCut outer c x * punctureCut inner c x = punctureCut inner c x
        rw [show punctureCut inner c x = 0 from profile_of_ge (by norm_num) h, mul_zero]
      · rw [show punctureCut outer c x = 1 from profile_of_le (by norm_num) (by linarith), one_mul]
        rfl
    · have h : ¬cornerSize c (Complex.equivRealProdCLM.symm x) < 1 / 12 := fun h => hA ⟨hs, h⟩
      rw [cornerExtendField_eq_zero h, zero_apply,
        show punctureCut inner c x = 0 from profile_of_ge (by norm_num) (by linarith [not_lt.1 h]),
        zero_smul]
      rfl
  have hae : rep ξ =ᵐ[puncturedMeasure C] f := by
    filter_upwards [rep_ae_eq ξ, Lp.coeFn_add (mainExtend C η.1)
        (∑ c : C, cornerExtend hC c (ζ c).1),
      Lp.coeFn_finsetSum Finset.univ fun c : C => cornerExtend hC c (ζ c).1,
      coeFn_mainExtend hC η.1, hac.ae_le hη, hall] with x h₀ h₁ h₂ h₃ h₄ h₅
    rw [← h₀]
    show (((mainExtend C η.1 + ∑ c : C, cornerExtend hC c (ζ c).1) :
      Lp (TR.Jet d) p (puncturedMeasure C)) x).1 = f x
    rw [h₁, Pi.add_apply, h₂, Finset.sum_apply, Prod.fst_add, Prod.fst_sum, h₃,
      mainExtendField, jetPull_apply, Finset.sum_congr rfl fun c _ => h₅ c]
    erw [h₄]
    simp only [TR.classicalJet, smul_smul]
    have hone : mainCut hole C x * mainCut inner C x = mainCut inner C x := by
      by_cases h : ∃ c ∈ C, cornerSize c (Complex.equivRealProdCLM.symm x) < 1 / 32
      · obtain ⟨c, hc', hlt⟩ := h
        rw [show mainCut inner C x = 0 from (mainCut_eventually_eq_zero hC (a := 1 / 32)
          (b := 1 / 16) (by norm_num) (by norm_num) hc' hlt).eq_of_nhds, mul_zero]
      · push Not at h
        rw [show mainCut hole C x = 1 from ?_, one_mul]
        rw [mainCut, Finset.sum_eq_zero fun c hc' => show punctureCut hole c x = 0 from
          profile_of_ge (by norm_num) (by linarith [h c hc']), sub_zero]
    rw [hone, ← Finset.sum_smul, Finset.sum_coe_sort C (fun c => punctureCut inner c x),
      ← add_smul, mainCut, sub_add_cancel, one_smul]
  have hopen : EqOn (rep ξ) f openStrip := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_openStrip
      ((continuousOn_rep ξ).mono (interior_strip_eq_openStrip ▸ interior_strip_subset))
      (hf.contDiffOn.continuousOn.mono (interior_strip_eq_openStrip ▸ interior_strip_subset))
    rw [restrict_openStrip]
    exact absolutelyContinuous_puncturedMeasure.ae_le hae
  refine hopen.of_subset_closure (continuousOn_rep ξ) hf.contDiffOn.continuousOn
    (interior_strip_eq_openStrip ▸ interior_strip_subset) fun x hx => ?_
  rw [openStrip, closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
  exact hx.1

set_option maxSynthPendingDepth 3 in
/-- **Convergence of sections.**  Sections given by maps with common decay converge when the maps
and their differentials converge pointwise inside the strip. -/
theorem tendsto_section_of_decay (hp' : p ≠ ⊤) (hK : 0 ≤ K) (hk : 0 < k) {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {f : ι → ℝ × ℝ → Fin d → ℂ}
    {g : ℝ × ℝ → Fin d → ℂ} (hg : HasPuncturedDecay C K k g)
    (hf : ∀ᶠ i in l, HasPuncturedDecay C K k (f i))
    (hlim : ∀ x ∈ openStrip, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (hlim' : ∀ x ∈ openStrip, Tendsto (fun i => fderiv ℝ (f i) x) l (𝓝 (fderiv ℝ g x)))
    {ξ : ι → PuncturedSections d hC p} {η : PuncturedSections d hC p}
    (hξ : ∀ᶠ i in l, EqOn (rep (ξ i)) (f i) (puncturedStrip C))
    (hη : EqOn (rep η) g (puncturedStrip C)) : Tendsto ξ l (𝓝 η) := by
  obtain ⟨K', hK'⟩ := exists_pieces_bound (d := d) (k := k) hC hK
  have hχ := contDiff_mainCut (P := inner) (contDiff_profile _ _) C
  have hψ := contDiff_endCut (P := inner) (contDiff_profile _ _)
  have hsub : openStrip ⊆ puncturedStrip C := interior_strip_eq_openStrip ▸ interior_strip_subset
  have hdiff : ∀ {h : ℝ × ℝ → Fin d → ℂ}, HasPuncturedDecay C K k h → ∀ x ∈ openStrip,
      HasFDerivAt h (fderiv ℝ h x) x := fun hh x hx =>
    (((hh.contDiffOn.mono hsub).contDiffAt (isOpen_openStrip.mem_nhds hx)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hval : ∀ (ζ : chartSpace (CR.realSubspace d) p) (h : ℝ × ℝ → Fin d → ℂ),
      EqOn (CR.rep ζ) h openStrip →
      (fun x => ((ζ : Lp (TR.Jet d) p (volume.restrict strip)) x).1)
        =ᵐ[volume.restrict strip] h := fun ζ h he => by
    filter_upwards [CR.rep_ae_eq ζ, ae_restrict_mem_interior] with x h₁ hx
    rw [← he (interior_strip_eq_openStrip ▸ hx), ← h₁]
    rfl
  have hmain : Tendsto (fun i => mainPart (ξ i)) l (𝓝 (mainPart η)) := by
    refine TR.tendsto_section_of_dominated hp' (f := fun i x => mainCut inner C x • f i x)
      (g := fun x => mainCut inner C x • g x) (hK' g hg).1.1 hk (hK' g hg).1.2.2
      (hf.mono fun i hi => ⟨(hK' _ hi).1.1, (hK' _ hi).1.2.2⟩)
      (fun x hx => (hlim x (interior_strip_eq_openStrip ▸ hx)).const_smul _)
      (fun x hx => ?_) (hξ.mono fun i hi => hval _ _ ((rep_mainPart_eqOn (ξ i)).trans
        fun x hx => by simp only [hi (hsub hx)]))
      (hval _ _ ((rep_mainPart_eqOn η).trans fun x hx => by simp only [hη (hsub hx)]))
    have hxo : x ∈ openStrip := interior_strip_eq_openStrip ▸ hx
    have hd : ∀ {h : ℝ × ℝ → Fin d → ℂ}, HasPuncturedDecay C K k h →
        fderiv ℝ (fun y => mainCut inner C y • h y) x =
          mainCut inner C x • fderiv ℝ h x + (fderiv ℝ (mainCut inner C) x).smulRight (h x) :=
      fun hh => (((hχ.differentiable (by simp)) x).hasFDerivAt.fun_smul (hdiff hh x hxo)).fderiv
    rw [hd hg]
    refine (((hlim' x hxo).const_smul (mainCut inner C x)).add
      ((((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (Fin d → ℂ))
        (fderiv ℝ (mainCut inner C) x)).continuous.tendsto _).comp (hlim x hxo))).congr' ?_
    exact hf.mono fun i hi => (hd hi).symm
  have hcorner : ∀ c : C, Tendsto (fun i => cornerPart c (ξ i)) l (𝓝 (cornerPart c η)) := by
    intro c
    set τ := holoMap (cornerInv (c : ℝ)) with hτ
    have hτm : MapsTo τ openStrip openStrip := mapsTo_holoMap mapsTo_cornerInv
    refine TR.tendsto_section_of_dominated hp' (f := fun i y => endCut inner y • f i (τ y))
      (g := fun y => endCut inner y • g (τ y)) ((hK' g hg).2 c c.2).1 hk ((hK' g hg).2 c c.2).2.2
      (hf.mono fun i hi => ⟨((hK' _ hi).2 c c.2).1, ((hK' _ hi).2 c c.2).2.2⟩)
      (fun y hy => (hlim _ (hτm (interior_strip_eq_openStrip ▸ hy))).const_smul _)
      (fun y hy => ?_) (hξ.mono fun i hi => hval _ _ ((rep_cornerPart_eqOn (ξ i) c).trans
        fun y hy => congrArg (endCut inner y • ·) (hi (hsub (hτm hy)))))
      (hval _ _ ((rep_cornerPart_eqOn η c).trans fun y hy =>
        congrArg (endCut inner y • ·) (hη (hsub (hτm hy)))))
    have hyo : y ∈ openStrip := interior_strip_eq_openStrip ▸ hy
    set k₀ := deriv (cornerInv (c : ℝ)) (Complex.equivRealProdCLM.symm y)
    have hτd : HasFDerivAt τ (planeMul k₀) y :=
      hasFDerivAt_holoMap (hasDerivAt_cornerInv (mem_interior_strip_iff.1 hy)).differentiableAt.hasDerivAt
    have hd : ∀ {h : ℝ × ℝ → Fin d → ℂ}, HasPuncturedDecay C K k h →
        fderiv ℝ (fun w => endCut inner w • h (τ w)) y =
          endCut inner y • (fderiv ℝ h (τ y)).comp (planeMul k₀) +
            (fderiv ℝ (endCut inner) y).smulRight (h (τ y)) :=
      fun hh => (((hψ.differentiable (by simp)) y).hasFDerivAt.fun_smul
        ((hdiff hh _ (hτm hyo)).comp y hτd)).fderiv
    rw [hd hg]
    refine (((((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (ℝ × ℝ) (Fin d → ℂ)).flip
        (planeMul k₀)).continuous.tendsto _).comp (hlim' _ (hτm hyo))).const_smul
          (endCut inner y)).add
      ((((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (Fin d → ℂ))
        (fderiv ℝ (endCut inner) y)).continuous.tendsto _).comp (hlim _ (hτm hyo))) |>.congr' ?_
    exact hf.mono fun i hi => (hd hi).symm
  rw [tendsto_subtype_rng]
  have hid : ∀ θ : PuncturedSections d hC p,
      mainExtend C (mainPart θ).1 + ∑ c : C, cornerExtend hC c (cornerPart c θ).1 =
        (θ : Lp (TR.Jet d) p (puncturedMeasure C)) := fun θ => extend_restrict hC _
  rw [← hid η]
  refine ((((mainExtend C).continuous.tendsto _).comp
    ((continuous_subtype_val.tendsto _).comp hmain)).add
      (tendsto_finsetSum _ fun c _ => ((cornerExtend hC c).continuous.tendsto _).comp
        ((continuous_subtype_val.tendsto _).comp (hcorner c)))).congr fun i => ?_
  exact hid (ξ i)

end FloerAnalysis.Punctured
