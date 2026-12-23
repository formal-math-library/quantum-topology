/-
A line is removable for weak partial derivatives of continuous maps of the plane.
-/
import Canon.FloerAnalysis.SobolevStrip
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Removing a line

A continuous map of the plane with a weak partial derivative on each of the two open half planes
`0 < s` and `s < 0`, given by one locally integrable function, has this function as weak partial
derivative on the whole plane.  The test function is multiplied by cutoffs vanishing near the
line; the term with the derivative of the cutoff, which is odd in `s`, tends to zero because the
map does not jump across the line.

## Main result

* `FloerAnalysis.LP.hasWeakPartial_univ_of_continuous`
-/

open MeasureTheory Filter Set Metric
open scoped Topology ContDiff

noncomputable section

namespace FloerAnalysis.LP

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The cutoff of the line: a smooth even function, `0` on `[-1, 1]` and `1` outside `[-2, 2]`. -/
def lineCutoff (r : ℝ) : ℝ :=
  Real.smoothTransition (r ^ 2 - 1)

/-- The cutoff of the line is smooth. -/
theorem contDiff_lineCutoff : ContDiff ℝ ∞ lineCutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.pow 2).sub contDiff_const)

/-- The derivative of the cutoff of the line is odd. -/
theorem deriv_lineCutoff_neg (r : ℝ) : deriv lineCutoff (-r) = -deriv lineCutoff r := by
  have h := deriv_comp_neg (f := lineCutoff) (x := r)
  have he : (fun x => lineCutoff (-x)) = lineCutoff := by funext x; simp [lineCutoff]
  rw [he] at h
  rw [h, neg_neg]

/-- The derivative of the cutoff of the line vanishes outside `[-2, 2]`. -/
theorem deriv_lineCutoff_eq_zero {r : ℝ} (hr : 2 < |r|) : deriv lineCutoff r = 0 := by
  have h : lineCutoff =ᶠ[𝓝 r] fun _ => 1 := by
    filter_upwards [(continuous_abs.tendsto r).eventually (eventually_gt_nhds hr)] with x hx
    exact Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs x])
  rw [h.deriv_eq, deriv_const]

/-- The derivative of the cutoff of the line is bounded. -/
theorem exists_abs_deriv_lineCutoff_le : ∃ M, ∀ r, |deriv lineCutoff r| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-2 : ℝ) 2)
    (contDiff_lineCutoff.continuous_deriv (by simp)).continuousOn
  refine ⟨max M 0, fun r => ?_⟩
  by_cases hr : 2 < |r|
  · simp [deriv_lineCutoff_eq_zero hr]
  · exact (hM r (mem_Icc.2 (abs_le.1 (not_lt.1 hr)))).trans (le_max_left _ _)

/-- The integral of a continuous map of compact support against the derivative of the cutoff of
the line at scale `1 / n` tends to zero. -/
theorem tendsto_integral_deriv_lineCutoff {G : ℝ × ℝ → V} (hG : Continuous G)
    (hGc : HasCompactSupport G) :
    Tendsto (fun n : ℕ => ∫ x, ((n + 1 : ℝ) * deriv lineCutoff ((n + 1) * x.1)) • G x)
      atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := exists_abs_deriv_lineCutoff_le
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  obtain ⟨S, hS⟩ := hGc.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  set σ : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ) with hσdef
  have hσ : MeasurePreserving σ volume volume :=
    (Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set B := 8 * M * (|S| + 1) with hB
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨δ, hδ, hGδ⟩ := Metric.uniformContinuous_iff.1
    (hGc.uniformContinuous_of_continuous hG) (ε / (B + 1)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / δ)
  refine ⟨N, fun n hn => ?_⟩
  set c : ℝ := n + 1 with hc
  have hc0 : 0 < c := by positivity
  have hcN : 4 / δ < c := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set K : ℝ × ℝ → V := fun x => (c * deriv lineCutoff (c * x.1)) • G x with hK
  have hdc : Continuous (deriv lineCutoff) := contDiff_lineCutoff.continuous_deriv (by simp)
  have hKi : Integrable K :=
    ((continuous_const.mul (hdc.comp (continuous_const.mul continuous_fst))).smul
      hG).integrable_of_hasCompactSupport hGc.smul_left
  set D : ℝ × ℝ → V := fun x => (c * deriv lineCutoff (c * x.1)) • (G x - G (σ x)) with hD
  have hKD : ∀ x, K x + K (σ x) = D x := fun x => by
    simp [hK, hD, hσdef, Homeomorph.prodCongr, deriv_lineCutoff_neg, sub_eq_add_neg]
  have hsum : ∫ x, D x = (2 : ℝ) • ∫ x, K x := by
    simp_rw [← hKD]
    rw [integral_add (g := fun x => K (σ x)) hKi
        ((hσ.integrable_comp_emb σ.measurableEmbedding).2 hKi),
      hσ.integral_comp σ.measurableEmbedding K, two_smul]
  set box : Set (ℝ × ℝ) := Icc (-(2 / c)) (2 / c) ×ˢ Icc (-(|S| + 1)) (|S| + 1) with hbox
  have hzero : ∀ x ∉ box, D x = 0 := by
    intro x hx
    by_cases h1 : 2 < |c * x.1|
    · simp [hD, deriv_lineCutoff_eq_zero h1]
    · have h1' : x.1 ∈ Icc (-(2 / c)) (2 / c) := by
        rw [not_lt, abs_mul, abs_of_pos hc0] at h1
        exact abs_le.1 (by rw [le_div_iff₀ hc0]; linarith)
      have h2 : |S| + 1 < |x.2| := by
        by_contra h
        exact hx ⟨h1', abs_le.1 (not_lt.1 h)⟩
      have hG0 : ∀ y : ℝ × ℝ, y.2 = x.2 → G y = 0 := fun y hy => by
        refine image_eq_zero_of_notMem_tsupport fun hy' => ?_
        have h3 := mem_closedBall_zero_iff.1 (hS hy')
        have h4 := norm_snd_le y
        rw [Real.norm_eq_abs, hy] at h4
        linarith [le_abs_self S]
      simp [hD, hG0 x rfl, hG0 (σ x) (by simp [hσdef, Homeomorph.prodCongr])]
  have hbd : ∀ x ∈ box, ‖D x‖ ≤ c * M * (ε / (B + 1)) := by
    intro x hx
    have hd : dist x (σ x) < δ := by
      have h1 : |x.1| ≤ 2 / c := abs_le.2 hx.1
      have h2 : 4 / c < δ := by
        rw [div_lt_iff₀ hc0]
        rw [div_lt_iff₀ hδ] at hcN
        linarith
      have h3 : dist x (σ x) = |x.1 + x.1| := by
        simp [Prod.dist_eq, hσdef, Homeomorph.prodCongr, Real.dist_eq]
      rw [h3]
      refine lt_of_le_of_lt ?_ h2
      have h4 := abs_add_le x.1 x.1
      have h5 : 4 / c = 2 / c + 2 / c := by ring
      linarith
    rw [hD, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hc0]
    gcongr
    · exact hM _
    · rw [← dist_eq_norm]
      exact (hGδ hd).le
  have hvol : volume.real box = 4 / c * (2 * (|S| + 1)) := by
    rw [measureReal_def, hbox, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal, ENNReal.toReal_ofReal]
    · ring
    all_goals
      have : (0 : ℝ) < 2 / c := by positivity
      linarith [abs_nonneg S]
  have hfin : volume box < ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hmain : ‖∫ x, D x‖ ≤ B * (ε / (B + 1)) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    refine (norm_setIntegral_le_of_norm_le_const hfin hbd).trans (le_of_eq ?_)
    rw [hvol, hB]
    field_simp
    ring
  rw [hsum, norm_smul, Real.norm_eq_abs, abs_two] at hmain
  rw [dist_zero_right]
  have h6 : B * (ε / (B + 1)) ≤ ε := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have h7 := norm_nonneg (∫ x, K x)
  rw [hK] at hmain h7
  linarith

variable [CompleteSpace V]

/-- **A line is removable.** A continuous map of the plane with the weak partial derivative `g` on
both open half planes has it on the whole plane, if `g` is locally integrable. -/
theorem hasWeakPartial_univ_of_continuous {v : ℝ × ℝ} {f g : ℝ × ℝ → V} (hf : Continuous f)
    (hg : LocallyIntegrable g) (h₀ : HasWeakPartial (Ioi (0 : ℝ) ×ˢ univ) v f g)
    (h₁ : HasWeakPartial (Iio (0 : ℝ) ×ˢ univ) v f g) :
    HasWeakPartial univ v f g := by
  have hint : ∀ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w →
      Integrable (fun x => w x • g x) ∧ Integrable (fun x => fderiv ℝ w x v • f x) := by
    intro w hw hc
    refine ⟨hg.integrable_smul_left_of_hasCompactSupport hw.continuous hc, ?_⟩
    exact ((((hw.continuous_fderiv (by simp)).clm_apply continuous_const)).smul hf
      ).integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v).smul_right
  have side : ∀ U : Set (ℝ × ℝ), IsOpen U → HasWeakPartial U v f g → ∀ w : ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ U →
      ∫ x, w x • g x = -∫ x, fderiv ℝ w x v • f x := by
    intro U hU h w hw hc hs
    have h' := (h w hw hc (hU.interior_eq.symm ▸ hs)).2.2
    rwa [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
      at h'
    · exact fun x hx => by simp [fderiv_of_notMem_tsupport ℝ (fun h => hx (hs h))]
    · exact fun x hx => by simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))]
  have off : ∀ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w →
      tsupport w ⊆ {x | x.1 ≠ 0} → ∫ x, w x • g x = -∫ x, fderiv ℝ w x v • f x := by
    intro w hw hc hs
    set a : ℝ × ℝ → ℝ := {x : ℝ × ℝ | 0 < x.1}.indicator w with ha
    have ha1 : ContDiff ℝ ∞ a := contDiff_iff_contDiffAt.2 fun x => by
      rcases lt_trichotomy x.1 0 with h | h | h
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h] with y hy
        simp [ha, (le_of_lt hy).not_gt]
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 (fun h' => hs h' h)] with y hy
        simp [ha, hy]
      · refine hw.contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h] with y hy
        simp [ha, hy]
    have hac : HasCompactSupport a := hc.mono (by simp [ha])
    have hbc : HasCompactSupport (w - a) := hc.sub hac
    have has : tsupport a ⊆ Ioi (0 : ℝ) ×ˢ univ := by
      have h1 : tsupport a ⊆ tsupport w ∩ {x : ℝ × ℝ | 0 ≤ x.1} :=
        closure_minimal (fun x hx => by
          simp only [ha, Function.mem_support, ne_eq, indicator_apply_eq_zero, not_forall] at hx
          exact ⟨subset_tsupport w hx.2, show (0 : ℝ) ≤ x.1 from (show (0 : ℝ) < x.1 from hx.1).le⟩)
          ((isClosed_tsupport w).inter (isClosed_le continuous_const continuous_fst))
      exact fun x hx => ⟨lt_of_le_of_ne (h1 hx).2 (Ne.symm (hs (h1 hx).1)), mem_univ _⟩
    have hbs : tsupport (w - a) ⊆ Iio (0 : ℝ) ×ˢ univ := by
      have h1 : tsupport (w - a) ⊆ tsupport w ∩ {x : ℝ × ℝ | x.1 ≤ 0} :=
        closure_minimal (fun x hx => by
          by_cases h : 0 < x.1
          · simp [ha, h] at hx
          · simp [ha, h] at hx
            exact ⟨subset_tsupport w hx, not_lt.1 h⟩)
          ((isClosed_tsupport w).inter (isClosed_le continuous_fst continuous_const))
      exact fun x hx => ⟨lt_of_le_of_ne (h1 hx).2 (hs (h1 hx).1), mem_univ _⟩
    have hb1 : ContDiff ℝ ∞ (w - a) := hw.sub ha1
    have ea := side _ (isOpen_Ioi.prod isOpen_univ) h₀ a ha1 hac has
    have eb := side _ (isOpen_Iio.prod isOpen_univ) h₁ _ hb1 hbc hbs
    have hdec : ∀ x, fderiv ℝ w x v = fderiv ℝ a x v + fderiv ℝ (w - a) x v := fun x => by
      rw [fderiv_sub ((hw.differentiable (by simp)) x) ((ha1.differentiable (by simp)) x)]
      simp
    calc ∫ x, w x • g x = ∫ x, (a x • g x + (w - a) x • g x) := by
          simp [← add_smul]
      _ = -∫ x, (fderiv ℝ a x v • f x + fderiv ℝ (w - a) x v • f x) := by
          rw [integral_add (hint a ha1 hac).1 (hint _ hb1 hbc).1,
            integral_add (hint a ha1 hac).2 (hint _ hb1 hbc).2, ea, eb, neg_add]
      _ = -∫ x, fderiv ℝ w x v • f x := by simp [hdec, add_smul]
  intro w hw hc _
  obtain ⟨hi₁, hi₂⟩ := hint w hw hc
  refine ⟨hi₁.integrableOn, hi₂.integrableOn, ?_⟩
  simp only [setIntegral_univ]
  set η : ℕ → ℝ × ℝ → ℝ := fun n x => lineCutoff ((n + 1 : ℝ) * x.1) with hη
  have hηd : ∀ n, ContDiff ℝ ∞ (η n) := fun n =>
    contDiff_lineCutoff.comp (contDiff_const.mul contDiff_fst)
  have hn : ∀ n : ℕ, ∫ x, η n x • (w x • g x) =
      -((∫ x, η n x • (fderiv ℝ w x v • f x)) +
        ∫ x, ((n + 1 : ℝ) * deriv lineCutoff ((n + 1) * x.1)) • ((w x * v.1) • f x)) := by
    intro n
    have hs : tsupport (fun x => η n x * w x) ⊆ {x : ℝ × ℝ | x.1 ≠ 0} := by
      have h1 : tsupport (fun x => η n x * w x) ⊆ {x : ℝ × ℝ | 1 ≤ |(n + 1 : ℝ) * x.1|} := by
        refine closure_minimal (fun x hx => ?_) (isClosed_le continuous_const
          (continuous_abs.comp (continuous_const.mul continuous_fst)))
        have hne := left_ne_zero_of_mul hx
        by_contra h
        have h' : |(n + 1 : ℝ) * x.1| < 1 := not_le.1 h
        refine hne (Real.smoothTransition.zero_of_nonpos ?_)
        nlinarith [sq_abs ((n + 1 : ℝ) * x.1), abs_nonneg ((n + 1 : ℝ) * x.1)]
      intro x hx h0
      have h2 : (1 : ℝ) ≤ |(n + 1 : ℝ) * x.1| := h1 hx
      rw [show x.1 = 0 from h0] at h2
      norm_num at h2
    have e := off _ ((hηd n).mul hw) hc.mul_left hs
    have hd : ∀ x, fderiv ℝ (fun x => η n x * w x) x v = η n x * fderiv ℝ w x v +
        w x * ((n + 1 : ℝ) * deriv lineCutoff ((n + 1) * x.1) * v.1) := by
      intro x
      have h1 : HasFDerivAt (η n) (deriv lineCutoff ((n + 1 : ℝ) * x.1) •
          ((n + 1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)) x :=
        ((contDiff_lineCutoff.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt x
          (hasFDerivAt_fst.const_mul _)
      rw [(h1.fun_mul ((hw.differentiable (by simp)) x).hasFDerivAt).fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        smul_eq_mul]
      ring
    have hi3 : Integrable fun x : ℝ × ℝ =>
        ((n + 1 : ℝ) * deriv lineCutoff ((n + 1) * x.1)) • ((w x * v.1) • f x) :=
      ((continuous_const.mul ((contDiff_lineCutoff.continuous_deriv (by simp)).comp
        (continuous_const.mul continuous_fst))).smul
          ((hw.continuous.mul continuous_const).smul hf)).integrable_of_hasCompactSupport
        hc.mul_right.smul_right.smul_left
    have hi4 : Integrable fun x => η n x • (fderiv ℝ w x v • f x) :=
      ((hηd n).continuous.smul (((hw.continuous_fderiv (by simp)).clm_apply continuous_const).smul
        hf)).integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v).smul_right.smul_left
    simp only [mul_smul] at e
    rw [← integral_add hi4 hi3, e]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hd, add_smul, smul_smul]
    congr 2
    ring
  have hae : ∀ᵐ x : ℝ × ℝ, x.1 ≠ 0 := by
    rw [ae_iff]
    have : {x : ℝ × ℝ | ¬x.1 ≠ 0} = ({0} : Set ℝ) ×ˢ univ := by ext; simp
    rw [this, Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hlim : ∀ h : ℝ × ℝ → V, Integrable h →
      Tendsto (fun n : ℕ => ∫ x, η n x • h x) atTop (𝓝 (∫ x, h x)) := by
    intro h hh
    refine tendsto_integral_of_dominated_convergence (fun x => ‖h x‖)
      (fun n => (hηd n).continuous.aestronglyMeasurable.smul hh.1) hh.norm
      (fun n => Eventually.of_forall fun x => ?_) ?_
    · rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨?_, ?_⟩)
      · simp only [hη, lineCutoff]
        linarith [Real.smoothTransition.nonneg (((n + 1 : ℝ) * x.1) ^ 2 - 1)]
      · exact Real.smoothTransition.le_one _
    · filter_upwards [hae] with x hx
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / |x.1|)
      filter_upwards [eventually_ge_atTop N] with n hnN
      have hx0 : 0 < |x.1| := abs_pos.2 hx
      have h2 : 2 ≤ |(n + 1 : ℝ) * x.1| := by
        have : (N : ℝ) ≤ n := by exact_mod_cast hnN
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
        rw [div_lt_iff₀ hx0] at hN
        nlinarith
      have h1 : η n x = 1 :=
        Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs ((n + 1 : ℝ) * x.1)])
      rw [h1, one_smul]
  have h3 := tendsto_integral_deriv_lineCutoff (G := fun x => (w x * v.1) • f x)
    ((hw.continuous.mul continuous_const).smul hf) hc.mul_right.smul_right
  refine tendsto_nhds_unique (hlim _ hi₁) ?_
  simpa [hn] using ((hlim _ hi₂).add h3).neg

end FloerAnalysis.LP
