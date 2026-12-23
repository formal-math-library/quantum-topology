/-
Functions of the strip that are smooth in `s` and an exponential of the time converge at an end.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.StripFraming
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponential variables at an end

## Main results

* `FloerAnalysis.Orientation.convergesAtEnd_of_eq_comp`: if `f (s, t) = G (s, e^{-σ c t})` near the
  end `σ` with `G` smooth near `[0, 1] × [0, 1]`, then `f` tends to `G (s, 0)` exponentially with
  all derivatives.
-/

open Set Filter HeegaardFloer
open scoped ContDiff Topology

noncomputable section

namespace FloerAnalysis.Orientation

universe u

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The coordinates `(s, e^{-c t})`. -/
def expCoords (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, Real.exp (-c * p.2))

theorem contDiff_expCoords (c : ℝ) : ContDiff ℝ ∞ (expCoords c) :=
  contDiff_fst.prodMk (Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd))

theorem expCoords_mem {c : ℝ} {p : ℝ × ℝ} (hs : p.1 ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ c * p.2) :
    expCoords c p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
  ⟨hs, (Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩

theorem hasFDerivAt_expCoords (c : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (expCoords c) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((-(c * Real.exp (-c * p.2))) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  refine (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk ?_
  have h : HasDerivAt (fun u : ℝ => Real.exp (-c * u)) (-(c * Real.exp (-c * p.2))) p.2 := by
    refine (((hasDerivAt_id p.2).const_mul (-c)).exp).congr_deriv ?_
    simp
    ring
  refine (h.hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).congr_fderiv ?_
  ext <;> simp [mul_comm]

/-- A function vanishing on the axis, composed with the exponential coordinates, decays with all
derivatives. -/
theorem exists_iteratedFDeriv_bound {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hKU : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ U) (c : ℝ) (n : ℕ) :
    ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] {H : ℝ × ℝ → G},
      ContDiffOn ℝ ∞ H U → (∀ s, (s, (0 : ℝ)) ∈ U → H (s, 0) = 0) →
        ∃ C : ℝ, ∀ p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 → 0 ≤ c * p.2 →
          ‖iteratedFDeriv ℝ n (H ∘ expCoords c) p‖ ≤ C * Real.exp (-c * p.2) := by
  induction n with
  | zero =>
    intro G _ _ H hH h0
    have hdc : ContinuousOn (fderiv ℝ H) U := hH.continuousOn_fderiv_of_isOpen hU (by simp)
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hdc.mono hKU)
    refine ⟨C, fun p hs ht => ?_⟩
    have hm := expCoords_mem (c := c) hs ht
    have hz : ((p.1, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨hs, le_rfl, zero_le_one⟩
    have h := (convex_Icc (0 : ℝ) 1 |>.prod (convex_Icc (0 : ℝ) 1)
      ).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (hH.contDiffAt (hU.mem_nhds (hKU hx))).differentiableAt (by simp)) hC hz hm
    rw [h0 p.1 (hKU hz), sub_zero] at h
    rw [norm_iteratedFDeriv_zero]
    refine h.trans (le_of_eq ?_)
    simp [expCoords, Prod.norm_def, (Real.exp_pos _).le, abs_of_pos (Real.exp_pos _)]
  | succ n ih =>
    intro G _ _ H hH h0
    have hd : ContDiffOn ℝ ∞ (fderiv ℝ H) U := hH.fderiv_of_isOpen hU le_rfl
    set T : (ℝ × ℝ → ℝ × ℝ →L[ℝ] G) := fun q =>
      ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) G (ContinuousLinearMap.fst ℝ ℝ ℝ)
          (fderiv ℝ H q (1, 0)) +
      ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) G (ContinuousLinearMap.snd ℝ ℝ ℝ)
        ((-c * q.2) • fderiv ℝ H q (0, 1)) with hT
    have hTs : ContDiffOn ℝ ∞ T U :=
      ((ContinuousLinearMap.contDiff _).comp_contDiffOn (hd.clm_apply contDiffOn_const)).add
        ((ContinuousLinearMap.contDiff _).comp_contDiffOn
          ((contDiff_const.mul contDiff_snd).contDiffOn.smul (hd.clm_apply contDiffOn_const)))
    have hT0 : ∀ s, (s, (0 : ℝ)) ∈ U → T (s, 0) = 0 := fun s hs => by
      have e : fderiv ℝ H (s, 0) (1, 0) = 0 := by
        have hl : HasDerivAt (fun u : ℝ => (u, (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s 0)
        have h1 := ((hH.contDiffAt (hU.mem_nhds hs)).differentiableAt (by simp)).hasFDerivAt
          |>.comp_hasDerivAt s hl
        have h2 : (H ∘ fun u : ℝ => (u, (0 : ℝ))) =ᶠ[𝓝 s] fun _ => 0 := by
          filter_upwards [(hU.preimage (Continuous.prodMk continuous_id
            continuous_const)).mem_nhds hs]
            with u hu using h0 u hu
        exact (h1.congr_of_eventuallyEq h2.symm).unique (hasDerivAt_const s 0)
      simp [hT, e]
    obtain ⟨C, hC⟩ := ih hTs hT0
    refine ⟨C, fun p hs ht => ?_⟩
    rw [← norm_iteratedFDeriv_fderiv]
    refine (le_of_eq ?_).trans (hC p hs ht)
    congr 1
    refine (Filter.EventuallyEq.iteratedFDeriv ℝ ?_ n).self_of_nhds
    filter_upwards [(hU.preimage (contDiff_expCoords c).continuous).mem_nhds
      (hKU (expCoords_mem hs ht))] with q hq
    rw [((hH.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt.comp q
      (hasFDerivAt_expCoords c q) |>.fderiv]
    refine ContinuousLinearMap.ext fun v => ?_
    have hsplit : ((v.1, -(c * Real.exp (-c * q.2)) * v.2) : ℝ × ℝ) =
        v.1 • ((1 : ℝ), (0 : ℝ)) + (v.2 * -(c * Real.exp (-c * q.2))) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp [mul_comm]
    simp only [hT, Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_apply, smul_eq_mul, hsplit, map_add, map_smul, add_apply,
      ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply]
    simp [expCoords, smul_smul]
    ring_nf

/-- A function of the strip that near an end is a smooth function of `s` and of a decaying
exponential converges there. -/
theorem convergesAtEnd_of_eq_comp {σ : ℤˣ} {c : ℝ} (hc : 0 < c) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hKU : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ U) {G : ℝ × ℝ → F} (hG : ContDiffOn ℝ ∞ G U)
    {f : ℝ × ℝ → F} {l : ℝ → F}
    (hf : ∀ p ∈ HeegaardFloer.strip, f p = G (expCoords (((σ : ℤ) : ℝ) * c) p))
    (hl : ∀ s ∈ Icc (0 : ℝ) 1, l s = G (s, 0)) : ConvergesAtEnd f l σ := by
  intro n
  set U' := U ∩ (fun q : ℝ × ℝ => (q.1, (0 : ℝ))) ⁻¹' U
  have hU' : IsOpen U' := hU.inter (hU.preimage (continuous_fst.prodMk continuous_const))
  have hKU' : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ U' := fun q hq =>
    ⟨hKU hq, hKU ⟨hq.1, le_rfl, zero_le_one⟩⟩
  have hH : ContDiffOn ℝ ∞ (fun q => G q - G (q.1, 0)) U' :=
    (hG.mono inter_subset_left).sub
      (hG.comp (contDiff_fst.prodMk contDiff_const).contDiffOn fun q hq => hq.2)
  set e := ((σ : ℤ) : ℝ) * c with he
  obtain ⟨C, hC⟩ := exists_iteratedFDeriv_bound hU' hKU' e n hH (fun s _ => sub_self _)
  refine ⟨c, hc, C, 0, fun p hp hpt => ?_⟩
  have hp0 : 0 ≤ e * p.2 := by
    rw [he, mul_right_comm]
    exact mul_nonneg hpt hc.le
  have heq : EqOn (fun q => f q - l q.1) ((fun q => G q - G (q.1, 0)) ∘ expCoords e)
      HeegaardFloer.strip := fun q hq => by
    simp [hf q hq, hl q.1 hq.1, expCoords]
  have hat : ContDiffAt ℝ n ((fun q => G q - G (q.1, 0)) ∘ expCoords e) p :=
    ((hH.contDiffAt (hU'.mem_nhds (hKU' (expCoords_mem hp.1 hp0)))).comp p
      (contDiff_expCoords e).contDiffAt).of_le (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_congr heq hp,
    iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_strip hat hp]
  refine (hC p hp.1 hp0).trans_eq ?_
  have hσ : ((σ : ℤ) : ℝ) * p.2 = |p.2| := by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simp only [Units.val_one, Int.cast_one, one_mul] at hpt ⊢
      exact (abs_of_nonneg hpt).symm
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul,
        one_mul] at hpt ⊢
      exact (abs_of_nonpos (by linarith)).symm
  rw [← hσ, he]
  ring_nf

/-- A smooth function that vanishes off the strip and converges to zero at both ends decays. -/
theorem mem_stripTargets_of_ends {d : ℕ} {f : ℝ × ℝ → Fin d → ℂ}
    (h0 : ∀ p ∉ HeegaardFloer.strip, f p = 0) (hf : ContDiffOn ℝ ∞ f HeegaardFloer.strip)
    (h : ∀ σ : ℤˣ, ConvergesAtEnd f (fun _ => 0) σ) : f ∈ stripTargets d := by
  refine ⟨h0, hf, fun n => ?_⟩
  obtain ⟨δ₁, hδ₁, C₁, R₁, hC₁⟩ := h 1 n
  obtain ⟨δ₂, hδ₂, C₂, R₂, hC₂⟩ := h (-1) n
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-R₂) R₁) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C₃, hC₃⟩ := hK.exists_bound_of_continuousOn
    ((hf.continuousOn_iteratedFDerivWithin (m := n) (by exact_mod_cast le_top)
      uniqueDiffOn_strip).mono (prod_mono Subset.rfl (subset_univ _)))
  set δ := min δ₁ δ₂
  refine ⟨δ, lt_min hδ₁ hδ₂,
    |C₁| + |C₂| + |C₃| * Real.exp (δ * (|R₁| + |R₂|)), fun p hp => ?_⟩
  have e := Real.exp_nonneg (-δ * |p.2|)
  have h₃ : 0 ≤ |C₃| * Real.exp (δ * (|R₁| + |R₂|)) := by positivity
  by_cases h1 : R₁ ≤ p.2
  · have := exp_bound_mono (min_le_left δ₁ δ₂) _ (hC₁ p hp (by simpa using h1))
    simp only [sub_zero] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ e)
    linarith [abs_nonneg C₂]
  by_cases h2 : R₂ ≤ -p.2
  · have := exp_bound_mono (min_le_right δ₁ δ₂) _ (hC₂ p hp (by simpa using h2))
    simp only [sub_zero] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ e)
    linarith [abs_nonneg C₁]
  have hb := hC₃ p ⟨hp.1, by linarith, by linarith⟩
  have ht : |p.2| ≤ |R₁| + |R₂| := abs_le.2
    ⟨by linarith [abs_nonneg R₁, le_abs_self R₂], by linarith [abs_nonneg R₂, le_abs_self R₁]⟩
  calc ‖iteratedFDerivWithin ℝ n f HeegaardFloer.strip p‖ ≤ |C₃| * 1 := by
        rw [mul_one]; exact hb.trans (le_abs_self _)
    _ ≤ |C₃| * (Real.exp (δ * (|R₁| + |R₂|)) * Real.exp (-δ * |p.2|)) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith [lt_min hδ₁ hδ₂])
    _ ≤ _ := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ e
        linarith [abs_nonneg C₁, abs_nonneg C₂]

end FloerAnalysis.Orientation
