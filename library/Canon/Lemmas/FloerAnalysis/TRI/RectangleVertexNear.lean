/-
The coefficients of a rectangle glued with a disc, as functions of the height.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBandTermNear
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexBounds
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexHeight

/-!
# The glued coefficients change slowly beyond a band

In the frame of a rectangle glued with a disc at an infinite end the coefficients of the equation
of nearby heights are those of the rectangle on a band.  Beyond it the family is, at both ends, a
path moved by a parameter that decays exponentially, so there the coefficients change slowly with
the height, the term of order zero at the zero section only over the moved core of the disc.

## Main results

* `FloerAnalysis.Punctured.exists_puncturedDensity_le_of_far`: the density far from the punctures.
* `FloerAnalysis.Punctured.exists_movedCore_jet`: the moved core has bounded measure.
* `FloerAnalysis.IsJoinedRectangleVertex.exists_isBandNear`: the glued coefficients are near those
  of the rectangle.
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology Real ENNReal

noncomputable section

namespace FloerAnalysis

namespace Punctured

/-- At distance one from the heights of the punctures the density is bounded. -/
theorem exists_puncturedDensity_le_of_far (C : Finset ℝ) :
    ∃ M > 0, ∀ x : ℝ × ℝ, (∀ c ∈ C, 1 ≤ |x.2 - c|) → puncturedDensity C x ≤ M := by
  obtain ⟨M, hM, hle⟩ := exists_density_le C (δ := 1 / 2) (by norm_num)
  refine ⟨M, hM, fun x hx => hle x fun c hc => ?_⟩
  rw [cornerSize, Complex.normSq_eq_norm_sq]
  refine pow_le_pow_left₀ (by norm_num) (le_trans ?_ (abs_norm_sub_norm_le _ _)) 2
  rw [norm_one, cornerExp_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  simp only [Complex.equivRealProdCLM_symm_apply, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_add,
    add_zero]
  rcases le_abs.1 (hx c hc) with h | h
  · refine le_trans ?_ (neg_le_abs _)
    have h₁ : Real.exp (-(π * (x.2 - c))) ≤ Real.exp (-1) :=
      Real.exp_le_exp.2 (by nlinarith [Real.two_le_pi])
    have h₂ : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith [Real.add_one_le_exp (1 : ℝ)])
    linarith
  · refine le_trans ?_ (le_abs_self _)
    have h₁ := Real.add_one_le_exp (-(π * (x.2 - c)))
    nlinarith [Real.two_le_pi]

variable {p : ℝ≥0∞} (d : ℕ)

/-- **The moved core of the disc.**  Its indicator times the norm of the constant one is below the
norm of a jet in `L^p` that is bounded independently of the move. -/
theorem exists_movedCore_jet (C : Finset ℝ) (j : Bool) (R₂ : ℝ) :
    ∃ E, 0 ≤ E ∧ ∀ᶠ T in atTop, ∃ gJ : Lp (TR.Jet d) p (puncturedMeasure C), ‖gJ‖ ≤ E ∧
      ∀ᵐ x ∂puncturedMeasure C,
        {y | discMove j T y ∈ core ∅ R₂}.indicator (fun _ => ‖(1 : Fin d → ℂ)‖) x ≤ ‖gJ x‖ := by
  obtain ⟨M, hM, hle⟩ := exists_puncturedDensity_le_of_far C
  set m := ENNReal.ofReal M * volume (Icc (0 : ℝ) 1 ×ˢ Icc (-R₂) R₂)
  have hm : m ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  refine ⟨‖(((1 : Fin d → ℂ), 0, 0) : TR.Jet d)‖ * m.toReal ^ (1 / p.toReal), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (|R₂| + (∑ c ∈ C, |c|) + 1)] with T hT
  set s := {y | discMove j T y ∈ core ∅ R₂} with hs
  have hdm : Continuous (discMove j T) := by unfold discMove; fun_prop
  have hmeas : MeasurableSet s := (isCompact_core ∅ R₂).measurableSet.preimage hdm.measurable
  have hfar : ∀ x ∈ s, ∀ c ∈ C, 1 ≤ |x.2 - c| := fun x hx c hc => by
    have hb := abs_le.2 hx.1.2
    have hc' : |c| ≤ ∑ c ∈ C, |c| := Finset.single_le_sum (fun _ _ => abs_nonneg _) hc
    have := le_abs_self R₂
    have := abs_nonneg R₂
    have h₀ : (0 : ℝ) ≤ ∑ c ∈ C, |c| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [discMove, Prod.snd_add] at hb
    have h2T : 2 * T ≤ |2 * GLUA.pieceShift T j| := by
      cases j <;> simp only [GLUA.pieceShift, cond_true, cond_false] <;>
        [exact le_abs_self _; exact le_trans (by linarith) (neg_le_abs _)]
    have := abs_sub_abs_le_abs_sub x.2 c
    have := abs_sub_abs_le_abs_sub (2 * GLUA.pieceShift T j) x.2
    rw [abs_sub_comm, sub_eq_add_neg x.2] at this
    linarith
  have hsm : puncturedMeasure C s ≤ m := by
    rw [puncturedMeasure, withDensity_apply _ hmeas]
    refine (setLIntegral_mono (g := fun _ => ENNReal.ofReal M) measurable_const fun x hx =>
      ENNReal.ofReal_le_ofReal (hle x (hfar x hx))).trans ?_
    rw [setLIntegral_const]
    refine mul_le_mul' le_rfl ((Measure.restrict_apply_le _ _).trans ?_)
    refine (measure_mono (fun x hx => hx.1 : s ⊆ discMove j T ⁻¹'
      (Icc (0 : ℝ) 1 ×ˢ Icc (-R₂) R₂))).trans_eq ?_
    exact measure_preimage_add_right volume _ _
  have hfin : puncturedMeasure C s ≠ ⊤ := ne_top_of_le_ne_top hm hsm
  refine ⟨indicatorConstLp p hmeas hfin (((1 : Fin d → ℂ), 0, 0) : TR.Jet d),
    norm_indicatorConstLp_le.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hm hsm) (by positivity)) (norm_nonneg _)
  · filter_upwards [indicatorConstLp_coeFn (p := p) (hs := hmeas) (hμs := hfin)
      (c := (((1 : Fin d → ℂ), 0, 0) : TR.Jet d))] with x hx
    rw [hx]
    by_cases h : x ∈ s
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]

variable {d} {C : Finset ℝ} {D : Set (ℝ × ℝ)} {S : Set ℝ} {r B L c δ : ℝ} {g : ℝ × ℝ → ℝ}
  {A a : TR.LeadCoeff d ℝ} {Z b : TR.ZeroCoeff d ℝ} {x x' : ℝ × ℝ} {κ : ℝ → ℝ}

/-- Coefficients that are those along a path at a slowly moving parameter change slowly. -/
theorem change_le_of_pathBounds (hP : HasPathBounds D S r B g A Z) (hB : 0 ≤ B)
    (hg : 0 ≤ g x') (hx' : x' ∈ D) (hκ : ∀ t, |t| ≤ δ → κ t ∈ S)
    (hlip : ∀ t t', |t| ≤ δ → |t'| ≤ δ → |κ t - κ t'| ≤ L * |t - t'|)
    (heq : ∀ t, |t| ≤ δ → ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      a x (c + t, v) = A x' (κ t, v) ∧ b x (c + t, v) = Z x' (κ t, v)) :
    (∀ t t', |t| ≤ δ → |t'| ≤ δ → ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      ‖a x (c + t, v) - a x (c + t', v)‖ ≤ B * L * |t - t'| ∧
      ‖scaledZero C b x (c + t, v) - scaledZero C b x (c + t', v)‖ ≤
        B * L * |t - t'| * (‖v‖ + g x')) ∧
    ∀ t, |t| ≤ δ → ∀ v ∈ closedBall (0 : Fin d → ℂ) r, ∀ v' ∈ closedBall (0 : Fin d → ℂ) r,
      ‖(a x (c + t, v) - a x (c, v)) - (a x (c + t, v') - a x (c, v'))‖ ≤
        B * L * |t| * ‖v - v'‖ ∧
      ‖(scaledZero C b x (c + t, v) - scaledZero C b x (c, v)) -
          (scaledZero C b x (c + t, v') - scaledZero C b x (c, v'))‖ ≤
        B * L * |t| * ‖v - v'‖ := by
  have hsc : ∀ u : Fin d → ℂ, ‖scale C x • u‖ ≤ ‖u‖ := fun u => by
    rw [norm_smul, Real.norm_of_nonneg (scale_spec C x).1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) (scale_spec C x).2.1
  have hd : ∀ t t', |t| ≤ δ → |t'| ≤ δ → B * |κ t - κ t'| ≤ B * L * |t - t'| :=
    fun t t' ht ht' => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlip t t' ht ht') hB
  refine ⟨fun t t' ht ht' v hv => ?_, fun t ht v hv v' hv' => ?_⟩
  · obtain ⟨e₁, e₂⟩ := heq t ht v hv
    obtain ⟨f₁, f₂⟩ := heq t' ht' v hv
    simp only [scaledZero, ← smul_sub, e₁, e₂, f₁, f₂]
    exact ⟨(hP.lead x' hx' _ (hκ t ht) _ (hκ t' ht') v hv).trans (hd t t' ht ht'),
      (hsc _).trans ((hP.zero x' hx' _ (hκ t ht) _ (hκ t' ht') v hv).trans
        (mul_le_mul_of_nonneg_right (hd t t' ht ht') (add_nonneg (norm_nonneg v) hg)))⟩
  · have h0 : |(0 : ℝ)| ≤ δ := by simpa using (abs_nonneg t).trans ht
    have hd0 := hd t 0 ht h0
    rw [sub_zero] at hd0
    obtain ⟨e₁, e₂⟩ := heq t ht v hv
    obtain ⟨f₁, f₂⟩ := heq t ht v' hv'
    have g₀ := heq 0 h0 v hv
    have k₀ := heq 0 h0 v' hv'
    rw [add_zero] at g₀ k₀
    simp only [scaledZero, ← smul_sub, e₁, e₂, f₁, f₂, g₀.1, g₀.2, k₀.1, k₀.2]
    exact ⟨(hP.lead_change x' hx' _ (hκ t ht) _ (hκ 0 h0) v hv v' hv').trans
        (mul_le_mul_of_nonneg_right hd0 (norm_nonneg _)),
      (hsc _).trans ((hP.zero_change x' hx' _ (hκ t ht) _ (hκ 0 h0) v hv v' hv').trans
        (mul_le_mul_of_nonneg_right hd0 (norm_nonneg _)))⟩

end Punctured

namespace IsJoinedRectangleVertex

open Punctured

variable {d : ℕ} {p : ℝ≥0∞} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {Ta Tb Tc Td : Set X} {j : Bool} {h c₀ : ℝ} {x y z v w : X}
  {Φ : Bool → (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : Bool → (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Bool → Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Bool → Set ((ℝ × ℝ) × X)} {ρ R R₂ r : ℝ}
  {J : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
  {Jc₁ Jc₂ : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {η₁ η₂ M₁ M₂ L₁ L₂ : ℝ} {σ₁ σ₂ : ℝ → ℝ}
  {U₁ U₂ : Set ℝ}

/-- A time beyond a band is on the side of one of the two ends. -/
theorem isDiscSide_or_not {j : Bool} {Rb t : ℝ} (ht : Rb < |t|) :
    IsDiscSide j Rb t ∨ IsDiscSide (!j) Rb t := by
  rcases lt_abs.1 ht with h | h <;> cases j <;>
    simp only [IsDiscSide, Bool.not_true, Bool.not_false, cond_true, cond_false] <;>
    [exact Or.inl h; exact Or.inr h; exact Or.inr (by linarith); exact Or.inl (by linarith)]

/-- A side beyond a later time is one beyond an earlier one. -/
theorem isDiscSide_mono {j : Bool} {a b t : ℝ} (hab : a ≤ b) (h : IsDiscSide j b t) :
    IsDiscSide j a t := by
  cases j <;> simp only [IsDiscSide, cond_true, cond_false] at h ⊢ <;> linarith

/-- **The glued coefficients are those of the rectangle on a band and change slowly beyond it.** -/
theorem exists_isBandNear
    (H : IsJoinedRectangleVertex j Ta Tb Tc Td h x y z v w Φ Ψ V W ρ R)
    {C : Finset ℝ} (hC : C = {0, h}) (h₁ : HasEndPath j J h c₀ Jc₁ η₁ M₁ L₁ σ₁)
    (h₂ : HasEndPath (!j) J h c₀ Jc₂ η₂ M₂ L₂ σ₂)
    (hpar : TR.IsStripCoeff U₁ ρ R₂ (TR.chartLead (Φ !j) Jc₁) (TR.chartZero (Φ !j) Jc₁))
    (hU₁ : Icc (-(1 / 4) : ℝ) (1 / 4) ⊆ U₁) (hU₂ : IsOpen U₂)
    (hU₂' : Icc (-(1 / 4) : ℝ) (1 / 4) ⊆ U₂)
    (hsm : ∀ x₀ : X, ContDiffOn ℝ ∞
      (fun b : ℝ × (ℝ × (Fin d → ℂ)) => PathCoefficients.coefficients (Jc₂ b.1) x₀ b.2)
      (U₂ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)))
    (hr : 0 < r) (hrρ : r < ρ) :
    ∃ B, 0 ≤ B ∧ ∃ E, 0 ≤ E ∧ ∀ ε > 0, ∀ᶠ Rb in atTop, ∀ᶠ T in atTop,
      ∃ (gJ : Lp (TR.Jet d) p (puncturedMeasure C)) (g : ℝ × ℝ → ℝ), ‖gJ‖ ≤ E ∧ (∀ a, 0 ≤ g a) ∧
        (∀ᵐ a ∂puncturedMeasure C, g a ≤ ‖gJ a‖) ∧
        ∀ δ, δ ≤ η₁ → δ ≤ η₂ →
          IsBandNear C (heightLead h (Φ j) J) (heightZero h (Φ j) J)
            (heightLead h (glueVertex j T Φ) J) (heightZero h (glueVertex j T Φ) J)
            c₀ δ r Rb ε B g := by
  subst hC
  have hh := H.rectangle.height_pos
  have hR := H.rectangle.time_nonneg
  obtain ⟨B₁, hB₁, hP₁⟩ := exists_pathBounds_of_isStripCoeff hpar
    (S := Icc (-(1 / 4) : ℝ) (1 / 4)) isCompact_Icc (convex_Icc _ _) hU₁ hr hrρ
  obtain ⟨B₂, hB₂, hP₂⟩ := H.rectangle.exists_pathBounds (!j) hU₂ Jc₂ hsm
    (S := Icc (-(1 / 4) : ℝ) (1 / 4)) isCompact_Icc (convex_Icc _ _) hU₂' hr hrρ
  obtain ⟨E, hE, hjet⟩ := exists_movedCore_jet (p := p) d ({0, h} : Finset ℝ) j (max R₂ 0)
  have hL₁ := h₁.bound_nonneg
  have hL₂ := h₂.bound_nonneg
  set B := B₁ * L₁ + B₂ * L₂
  have hBL₁ : 0 ≤ B₁ * L₁ := mul_nonneg hB₁ hL₁
  have hBL₂ : 0 ≤ B₂ * L₂ := mul_nonneg hB₂ hL₂
  refine ⟨B, add_nonneg hBL₁ hBL₂, E, hE, fun ε hε => ?_⟩
  have hsmall : Tendsto (fun Rb : ℝ => B * Real.exp (-(π * Rb))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop Real.pi_pos)).const_mul B
  filter_upwards [hsmall.eventually_le_const hε, eventually_ge_atTop (3 * h + R + h + 1),
    eventually_ge_atTop M₁, eventually_ge_atTop M₂] with Rb hRbε hRb hM₁ hM₂
  filter_upwards [hjet, eventually_gt_atTop (Rb + R + 1)] with T ⟨gJ, hgJ, hg⟩ hT
  set g := {a | discMove j T a ∈ core ∅ (max R₂ 0)}.indicator fun _ : ℝ × ℝ => ‖(1 : Fin d → ℂ)‖
    with hgdef
  have hg0 : ∀ a, 0 ≤ g a := fun a => indicator_nonneg (fun _ _ => norm_nonneg _) a
  refine ⟨gJ, g, hgJ, hg0, hg, fun δ hδ₁ hδ₂ => ?_⟩
  have hrρ' : ∀ {e : Fin d → ℂ}, e ∈ closedBall (0 : Fin d → ℂ) r → e ∈ ball (0 : Fin d → ℂ) ρ :=
    fun he => closedBall_subset_ball hrρ he
  have hexp : Real.exp (-(π * Rb)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  -- beyond the band both ends move slowly
  have hmain : ∀ a ∈ puncturedStrip ({0, h} : Finset ℝ), Rb < |a.2| →
      (∀ t t', |t| ≤ δ → |t'| ≤ δ → ∀ e ∈ closedBall (0 : Fin d → ℂ) r,
        ‖heightLead h (glueVertex j T Φ) J a (c₀ + t, e) -
            heightLead h (glueVertex j T Φ) J a (c₀ + t', e)‖ ≤
          B * Real.exp (-(π * Rb)) * |t - t'| ∧
        ‖scaledZero {0, h} (heightZero h (glueVertex j T Φ) J) a (c₀ + t, e) -
            scaledZero {0, h} (heightZero h (glueVertex j T Φ) J) a (c₀ + t', e)‖ ≤
          B * Real.exp (-(π * Rb)) * |t - t'| * (‖e‖ + g a)) ∧
      ∀ t, |t| ≤ δ → ∀ e ∈ closedBall (0 : Fin d → ℂ) r,
        ∀ e' ∈ closedBall (0 : Fin d → ℂ) r,
        ‖(heightLead h (glueVertex j T Φ) J a (c₀ + t, e) -
              heightLead h (glueVertex j T Φ) J a (c₀, e)) -
            (heightLead h (glueVertex j T Φ) J a (c₀ + t, e') -
              heightLead h (glueVertex j T Φ) J a (c₀, e'))‖ ≤
          B * Real.exp (-(π * Rb)) * |t| * ‖e - e'‖ ∧
        ‖(scaledZero {0, h} (heightZero h (glueVertex j T Φ) J) a (c₀ + t, e) -
              scaledZero {0, h} (heightZero h (glueVertex j T Φ) J) a (c₀, e)) -
            (scaledZero {0, h} (heightZero h (glueVertex j T Φ) J) a (c₀ + t, e') -
              scaledZero {0, h} (heightZero h (glueVertex j T Φ) J) a (c₀, e'))‖ ≤
          B * Real.exp (-(π * Rb)) * |t| * ‖e - e'‖ := by
    intro a ha haR
    have hband : 3 * h < |a.2| := by linarith
    have hstrip : a ∈ strip := puncturedStrip_subset ha
    have hmem : ∀ {η}, δ ≤ η → ∀ t, |t| ≤ δ → |c₀ + t - c₀| ≤ η := fun {η} hη t ht => by
      rw [add_sub_cancel_left]; exact ht.trans hη
    rcases isDiscSide_or_not (j := j) haR with hside | hside
    · obtain ⟨k₁, k₂⟩ := change_le_of_pathBounds (C := ({0, h} : Finset ℝ))
        (L := L₁ * Real.exp (-(π * Rb))) (x := a) (x' := discMove j T a)
        (κ := fun t => σ₁ (c₀ + t) * Real.exp (-(π * |a.2|))) (c := c₀) (δ := δ)
        (a := heightLead h (glueVertex j T Φ) J) (b := heightZero h (glueVertex j T Φ) J)
        hP₁ hB₁ (indicator_nonneg (fun _ _ => zero_le_one) _)
        (discMove_mem_strip hstrip)
        (fun t ht => abs_le.1 (h₁.small _ (hmem hδ₁ t ht) a hstrip (isDiscSide_mono hM₁ hside)))
        (fun t t' ht ht' => by
          have := h₁.abs_parameter_sub_le (hmem hδ₁ t ht) (hmem hδ₁ t' ht') haR.le
          rwa [add_sub_add_left_eq_sub] at this)
        fun t ht e he => h₁.glued_coefficients (T := T) H (hmem hδ₁ t ht) hstrip hband
          (isDiscSide_mono hM₁ hside) (isDiscSide_mono (by linarith) hside) (hrρ' he)
      have hBle : B₁ * (L₁ * Real.exp (-(π * Rb))) ≤ B * Real.exp (-(π * Rb)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hBL₂) (Real.exp_pos _).le
      refine ⟨fun t t' ht ht' e he => ?_, fun t ht e he e' he' => ?_⟩
      · refine ⟨(k₁ t t' ht ht' e he).1.trans (mul_le_mul_of_nonneg_right hBle (abs_nonneg _)),
          ?_⟩
        rcases Nat.eq_zero_or_pos d with hd | hd
        · subst hd
          rw [Subsingleton.elim (scaledZero {0, h} (heightZero h (glueVertex j T Φ) J) a
            (c₀ + t, e) - _) 0, norm_zero]
          exact mul_nonneg (by positivity) (add_nonneg (norm_nonneg _) (hg0 a))
        · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
          refine (k₁ t t' ht ht' e he).2.trans (mul_le_mul
            (mul_le_mul_of_nonneg_right hBle (abs_nonneg _)) (le_of_eq ?_)
            (add_nonneg (norm_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) _))
            (by positivity))
          simp only [hgdef, norm_one]
          rfl
      · exact ⟨(k₂ t ht e he e' he').1.trans (by gcongr),
          (k₂ t ht e he e' he').2.trans (by gcongr)⟩
    · have hrect : IsRectangleSide j T R a.2 := by
        cases j <;> simp only [IsDiscSide, IsRectangleSide, Bool.not_false, Bool.not_true,
          cond_true, cond_false] at hside ⊢ <;> linarith
      have hmemR : a ∈ rectangleStrip h := (rectangleStrip_eq h).symm ▸ ha
      obtain ⟨k₁, k₂⟩ := change_le_of_pathBounds (C := ({0, h} : Finset ℝ))
        (L := L₂ * Real.exp (-(π * Rb))) (x := a) (x' := a)
        (κ := fun t => σ₂ (c₀ + t) * Real.exp (-(π * |a.2|))) (c := c₀) (δ := δ)
        (a := heightLead h (glueVertex j T Φ) J) (b := heightZero h (glueVertex j T Φ) J)
        hP₂ hB₂ le_rfl ⟨hstrip, isDiscSide_mono (by linarith) hside⟩
        (fun t ht => abs_le.1 (h₂.small _ (hmem hδ₂ t ht) a hstrip (isDiscSide_mono hM₂ hside)))
        (fun t t' ht ht' => by
          have := h₂.abs_parameter_sub_le (hmem hδ₂ t ht) (hmem hδ₂ t' ht') haR.le
          rwa [add_sub_add_left_eq_sub] at this)
        fun t ht e he => by
          obtain ⟨e₁, e₂⟩ := H.rectangle_coefficients
            (J := fun _ : EuclideanSpace ℝ (Fin 0) => J) hmemR hrect (a := ((0, c₀ + t), e))
            (hrρ' he)
          obtain ⟨f₁, f₂⟩ := h₂.height_coefficients hh (Φ j) (hmem hδ₂ t ht) hstrip hband
            (isDiscSide_mono hM₂ hside) e
          exact ⟨e₁.trans f₁, e₂.trans f₂⟩
      have hBle : B₂ * (L₂ * Real.exp (-(π * Rb))) ≤ B * Real.exp (-(π * Rb)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hBL₁) (Real.exp_pos _).le
      refine ⟨fun t t' ht ht' e he => ⟨(k₁ t t' ht ht' e he).1.trans (by gcongr),
        (k₁ t t' ht ht' e he).2.trans ?_⟩, fun t ht e he e' he' =>
        ⟨(k₂ t ht e he e' he').1.trans (by gcongr), (k₂ t ht e he e' he').2.trans (by gcongr)⟩⟩
      exact mul_le_mul (mul_le_mul_of_nonneg_right hBle (abs_nonneg _))
        (add_le_add le_rfl (hg0 a)) (add_nonneg (norm_nonneg _) le_rfl) (by positivity)
  have hBexp : B * Real.exp (-(π * Rb)) ≤ B :=
    mul_le_of_le_one_right (add_nonneg hBL₁ hBL₂) hexp
  refine ⟨fun a ha haR t _ e he => ?_, fun a ha haR t t' ht ht' e he => ?_,
    fun a ha haR t t' ht ht' e he => ?_, fun a ha haR t ht e he e' he' => ?_,
    fun a ha haR t ht e he e' he' => ?_⟩
  · refine H.rectangle_coefficients (J := fun _ : EuclideanSpace ℝ (Fin 0) => J)
      ((rectangleStrip_eq h).symm ▸ ha) ?_ (a := ((0, c₀ + t), e)) (hrρ' he)
    have := abs_le.1 haR
    cases j <;> simp only [IsRectangleSide, cond_true, cond_false] <;> linarith
  · exact ((hmain a ha haR).1 t t' ht ht' e he).1.trans
      (mul_le_mul_of_nonneg_right hRbε (abs_nonneg _))
  · exact ((hmain a ha haR).1 t t' ht ht' e he).2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hRbε (abs_nonneg _)) (add_nonneg (norm_nonneg _) (hg0 a)))
  · exact ((hmain a ha haR).2 t ht e he e' he').1.trans (by gcongr)
  · exact ((hmain a ha haR).2 t ht e he e' he').2.trans (by gcongr)

end IsJoinedRectangleVertex

end FloerAnalysis
