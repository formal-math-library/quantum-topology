/-
Deck transformations of the base curve of a holomorphic curve in a flow box.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.Root
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Deck transformations

Near a point where its derivative has order `m` the base of a holomorphic curve in a flow box is a
covering with `m + 1` sheets, branched at the point.  The difference of two branches of the curve
over the base satisfies a Cauchy–Riemann inequality, since the structures on the contact planes
depend on the imaginary part of this difference.

## Main definitions

* `EmbeddedContact.IsDeck Q w ζ₀`: deck transformations of a function near a point.

## Main results

* `EmbeddedContact.IsFlowBoxCurve.exists_isDeck`: deck transformations exist.
* `EmbeddedContact.IsFlowBoxCurve.exists_norm_dbar_le`: the inequality.
-/

open Complex Filter Set Topology
open BorderedFloer.Strips.Adjunction (HasOrder)
open CauchyTransform (continuousAt_frame dbar exists_le_norm_frame frame frame_comm)
open scoped ContDiff

noncomputable section

namespace EmbeddedContact

/-- Derivatives of curves that are complex linear for a structure are complex linear in the
frame. -/
theorem frame_apply_of_eq {P T : ℂ →L[ℝ] ℂ} (hT : ∀ a, T (T a) = -a) (hP : P I = T (P 1)) (a : ℂ) :
    frame T (P a) = a * frame T (P 1) := by
  have h1 : P a = a.re • P 1 + a.im • T (P 1) := by
    rw [← hP, ← map_smul, ← map_smul, ← map_add, real_smul, real_smul, mul_one, re_add_im]
  rw [h1, map_add, map_smul, map_smul, frame_comm hT, real_smul, real_smul]
  conv_rhs => rw [← re_add_im a]
  ring

variable {A B P P₁ T j₁ j₂ : ℂ →L[ℝ] ℂ} {b : ℂ →L[ℝ] ℝ}

/-- The antilinear part of the change of coordinates between two branches of a base curve. -/
theorem norm_antilinear_le (h₁ : P₁ I = j₁ (P₁ 1)) (h₂ : P I = j₂ (P 1))
    (hj : ∀ a, j₂ (j₂ a) = -a) (hP : P ≠ 0) (hT : P₁ = P.comp T) {K : ℝ}
    (hK : ∀ a, ‖a‖ ≤ K * ‖frame j₂ a‖) :
    ‖T 1 + I * T I‖ ≤ K * ‖frame j₂‖ * ‖j₁ - j₂‖ * ‖T 1‖ := by
  have hp : P 1 ≠ 0 := fun h => hP (ContinuousLinearMap.ext fun a => norm_le_zero_iff.1 (by
    simpa [frame_apply_of_eq hj h₂ a, h] using hK (P a)))
  have hp' : 0 < ‖frame j₂ (P 1)‖ := norm_pos_iff.2 fun h => hp (norm_le_zero_iff.1 (by
    simpa [h] using hK (P 1)))
  have h1 : (T 1 + I * T I) * frame j₂ (P 1) = I * frame j₂ ((j₁ - j₂) (P (T 1))) := by
    have h2 : P (T I) = j₁ (P (T 1)) := by simpa [hT] using h₁
    rw [FunLike.coe_sub, Pi.sub_apply, map_sub, ← h2, frame_comm hj, frame_apply_of_eq hj h₂ (T I),
      frame_apply_of_eq hj h₂ (T 1)]
    linear_combination (T 1 * frame j₂ (P 1)) * I_mul_I
  have h3 : ‖P (T 1)‖ ≤ K * (‖T 1‖ * ‖frame j₂ (P 1)‖) := by
    simpa [frame_apply_of_eq hj h₂ (T 1)] using hK (P (T 1))
  refine le_of_mul_le_mul_right ?_ hp'
  rw [← norm_mul, h1, norm_mul, norm_I, one_mul]
  calc ‖frame j₂ ((j₁ - j₂) (P (T 1)))‖ ≤ ‖frame j₂‖ * (‖j₁ - j₂‖ * ‖P (T 1)‖) :=
        ((frame j₂).le_opNorm _).trans (mul_le_mul_of_nonneg_left ((j₁ - j₂).le_opNorm _)
          (norm_nonneg _))
    _ ≤ ‖frame j₂‖ * (‖j₁ - j₂‖ * (K * (‖T 1‖ * ‖frame j₂ (P 1)‖))) := by gcongr
    _ = _ := by ring

/-- The antilinear part of a difference of two branches. -/
theorem dbar_sub_comp (hA : A 1 + I * A I = b (P₁ I) - I * b (P₁ 1))
    (hB : B 1 + I * B I = b (P I) - I * b (P 1)) (hT : P₁ = P.comp T) :
    (A - B.comp T) 1 + I * (A - B.comp T) I = -(B 1 + I * b (P 1)) * (T 1 + I * T I) := by
  have h1 (a : ℂ) : B a + I * b (P a) = a * (B 1 + I * b (P 1)) := by
    have h2 (F : ℂ →L[ℝ] ℂ) : F a = a.re * F 1 + a.im * F I := by
      rw [← real_smul, ← real_smul, ← map_smul, ← map_smul, ← map_add, real_smul, real_smul,
        mul_one, re_add_im]
    have h3 := h2 (Complex.ofRealCLM.comp (b.comp P))
    simp only [ContinuousLinearMap.comp_apply, ofRealCLM_apply] at h3
    rw [h2 B, h3]
    conv_rhs => rw [← re_add_im a]
    linear_combination (-I * a.im) * hB + a.im * B I * I_mul_I
  have h4 := h1 (T 1)
  have h5 := h1 (T I)
  subst hT
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply] at hA ⊢
  linear_combination hA - h4 - I * h5 + b (P (T I)) * I_mul_I

variable {j : ℝ × ℂ → ℂ →L[ℝ] ℂ} {l : ℂ → ℂ →L[ℝ] ℝ} {W Q : ℂ → ℂ} {ζ₀ : ℂ}

/-- **Two branches over one base curve.**  Near a point of a curve in a flow box the difference of
two branches over the same points of the base satisfies a Cauchy–Riemann inequality. -/
theorem IsFlowBoxCurve.exists_norm_dbar_sub_le (h : IsFlowBoxCurve j l W Q ζ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p : ℂ × ℂ in 𝓝 (ζ₀, ζ₀), Q p.1 = Q p.2 → fderiv ℝ Q p.2 ≠ 0 →
      ∀ T : ℂ →L[ℝ] ℂ, fderiv ℝ Q p.1 = (fderiv ℝ Q p.2).comp T →
        ‖(fderiv ℝ W p.1 - (fderiv ℝ W p.2).comp T) 1 +
          I * (fderiv ℝ W p.1 - (fderiv ℝ W p.2).comp T) I‖ ≤
            C * ‖T‖ * |(W p.1).im - (W p.2).im| := by
  have hc := h.isCurveAt
  let J (ζ : ℂ) : ℂ →L[ℝ] ℂ := j ((W ζ).im, Q ζ)
  have hJ : ContinuousAt J ζ₀ := hc.contDiffAt_field.continuousAt
  obtain ⟨K, hK, hKe⟩ := exists_le_norm_frame hJ h.pos
  have hfr := continuousAt_frame hJ
  obtain ⟨κ, t, ht, hκ⟩ :=
    (h.contDiffAt_field.of_le (m := 1) ENat.LEInfty.out).exists_lipschitzOnWith
  have hτ : ContinuousAt (fun ζ => fderiv ℝ W ζ 1 + I * l (Q ζ) (fderiv ℝ Q ζ 1)) ζ₀ := by
    have h1 := (h.contDiffAt.fderiv_right (m := ∞) (by simp)).continuousAt
    have h2 := (h.contDiffAt_base.fderiv_right (m := ∞) (by simp)).continuousAt
    have h3 : ContinuousAt (fun ζ => l (Q ζ)) ζ₀ :=
      h.contDiffAt_form.continuousAt.comp h.contDiffAt_base.continuousAt
    exact (h1.clm_apply continuousAt_const).add (continuousAt_const.mul
      (continuous_ofReal.continuousAt.comp (h3.clm_apply (h2.clm_apply continuousAt_const))))
  have hWQ : ∀ᶠ ζ in 𝓝 ζ₀, ((W ζ).im, Q ζ) ∈ t :=
    ((continuous_im.continuousAt.comp h.contDiffAt.continuousAt).prodMk
      h.contDiffAt_base.continuousAt).eventually (eventually_mem_set.2 ht)
  have hev := (((hWQ.and (h.equation.and h.equation_base)).and (hc.sq_field.and hKe)).and
    ((hfr.norm.eventually (gt_mem_nhds (lt_add_one _))).and
      (hτ.norm.eventually (gt_mem_nhds (lt_add_one _)))))
  set M := ‖frame (J ζ₀)‖ + 1
  set M' := ‖fderiv ℝ W ζ₀ 1 + I * l (Q ζ₀) (fderiv ℝ Q ζ₀ 1)‖ + 1
  refine ⟨M' * (K * M * κ), by positivity, ?_⟩
  filter_upwards [hev.prod_nhds hev]
    with p ⟨⟨⟨⟨h1, h2, h3⟩, _⟩, _⟩, ⟨⟨h4, h5, h6⟩, h7, h8⟩, h9, h10⟩ hQ hne T hT
  have h11 : ‖J p.1 - J p.2‖ ≤ κ * |(W p.1).im - (W p.2).im| := by
    have := hκ.dist_le_mul _ h1 _ h4
    rwa [Prod.dist_eq, show dist ((W p.1).im, Q p.1).2 ((W p.2).im, Q p.2).2 = 0 from
      dist_eq_zero.2 hQ, max_eq_left dist_nonneg, dist_eq_norm] at this
  rw [dbar_sub_comp (b := l (Q p.2)) (hQ ▸ h2) h5 hT, norm_mul, norm_neg]
  calc _ ≤ M' * (K * ‖frame (J p.2)‖ * ‖J p.1 - J p.2‖ * ‖T 1‖) :=
        mul_le_mul h10.le (norm_antilinear_le h3 h6 h7 hne hT h8) (norm_nonneg _) (by positivity)
    _ ≤ M' * (K * M * (κ * |(W p.1).im - (W p.2).im|) * ‖T‖) := by
        have h12 : ‖T 1‖ ≤ ‖T‖ := by simpa using T.le_opNorm 1
        gcongr
    _ = _ := by ring

/-- The function `w` is a *deck transformation* of `Q` near `ζ₀`: of class `C¹`, and `C²` off the
point, which is the only fixed point, with `Q ∘ w = Q`. -/
structure IsDeck (Q w : ℂ → ℂ) (ζ₀ : ℂ) : Prop where
  contDiffAt : ContDiffAt ℝ 1 w ζ₀
  apply_self : w ζ₀ = ζ₀
  eventually : ∀ᶠ ζ in 𝓝[≠] ζ₀, ContDiffAt ℝ 2 w ζ ∧ w ζ ≠ ζ₀ ∧ w ζ ≠ ζ
  apply_comp : ∀ᶠ ζ in 𝓝 ζ₀, Q (w ζ) = Q ζ

/-- **The difference of two branches** satisfies a Cauchy–Riemann inequality off the point. -/
theorem IsFlowBoxCurve.exists_norm_dbar_le (h : IsFlowBoxCurve j l W Q ζ₀)
    (hm : ∀ᶠ ζ in 𝓝[≠] ζ₀, fderiv ℝ Q ζ ≠ 0) {w : ℂ → ℂ} (hw : IsDeck Q w ζ₀) :
    ∃ C : ℝ, ∀ᶠ ζ in 𝓝[≠] ζ₀, ContDiffAt ℝ 2 (fun ζ => W ζ - W (w ζ)) ζ ∧
      ‖dbar (fun ζ => W ζ - W (w ζ)) ζ‖ ≤ C * |(W ζ - W (w ζ)).im| := by
  obtain ⟨C, hC, hCe⟩ := h.exists_norm_dbar_sub_le
  have ht : Tendsto w (𝓝 ζ₀) (𝓝 ζ₀) := by
    simpa [hw.apply_self] using hw.contDiffAt.continuousAt.tendsto
  have ht' : Tendsto w (𝓝[≠] ζ₀) (𝓝[≠] ζ₀) := tendsto_nhdsWithin_iff.2
    ⟨ht.mono_left nhdsWithin_le_nhds, hw.eventually.mono fun _ h => h.2.1⟩
  have hW : ∀ᶠ ζ in 𝓝 ζ₀, ContDiffAt ℝ 2 W ζ ∧ ContDiffAt ℝ 2 Q ζ :=
    ((h.contDiffAt.of_le ENat.LEInfty.out).eventually (by simp)).and
      ((h.contDiffAt_base.of_le ENat.LEInfty.out).eventually (by simp))
  have hdw : ∀ᶠ ζ in 𝓝 ζ₀, ‖fderiv ℝ w ζ‖ < ‖fderiv ℝ w ζ₀‖ + 1 :=
    (hw.contDiffAt.fderiv_right (m := 0) (by simp)).continuousAt.norm.eventually
      (gt_mem_nhds (lt_add_one _))
  refine ⟨C * (‖fderiv ℝ w ζ₀‖ + 1), ?_⟩
  filter_upwards [hw.eventually, ht'.eventually hm,
    eventually_nhdsWithin_of_eventually_nhds (((hW.and (ht.eventually hW)).and hdw).and
      ((eventually_eventually_nhds.2 hw.apply_comp).and
        ((tendsto_id.prodMk_nhds ht).eventually hCe)))]
    with ζ ⟨h1, _⟩ h2 ⟨⟨⟨⟨h3, h4⟩, h5, h6⟩, h7⟩, h8, h9⟩
  have h10 := (h1.differentiableAt (by simp)).hasFDerivAt
  have h11 := (h3.differentiableAt (by simp)).hasFDerivAt.sub
    ((h5.differentiableAt (by simp)).hasFDerivAt.comp ζ h10)
  have h12 : fderiv ℝ Q ζ = (fderiv ℝ Q (w ζ)).comp (fderiv ℝ w ζ) :=
    (((h6.differentiableAt (by simp)).hasFDerivAt.comp ζ h10).congr_of_eventuallyEq
      (h8.mono fun x hx => hx.symm)).fderiv
  refine ⟨h3.sub (h5.comp ζ h1), ?_⟩
  rw [dbar, show fderiv ℝ (fun ζ => W ζ - W (w ζ)) ζ = _ from h11.fderiv, sub_im]
  exact (h9 h8.self_of_nhds.symm h2 _ h12).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7.le hC) (abs_nonneg _))

/-- **Deck transformations.**  A base curve of order `m` has `m` deck transformations. -/
theorem IsFlowBoxCurve.exists_isDeck (h : IsFlowBoxCurve j l W Q ζ₀) {m : ℕ}
    (hm : HasOrder (fun ζ => fderiv ℝ Q ζ 1) ζ₀ m) :
    ∃ w : Fin m → ℂ → ℂ, (∀ i, IsDeck Q (w i) ζ₀) ∧
      ∀ᶠ ζ in 𝓝[≠] ζ₀, Function.Injective fun i => w i ζ := by
  obtain ⟨φ, L, h1, h2, h3, h4, h5, h6, h7⟩ := h.exists_root hm one_le_two
  have hr := Complex.isPrimitiveRoot_exp (m + 1) m.succ_ne_zero
  set ρ := exp (2 * Real.pi * I / (m + 1 : ℕ))
  have hs {ζ : ℂ} (hζ : ζ ∈ φ.source) (hne : ζ ≠ ζ₀) : φ ζ ≠ 0 := fun h0 =>
    hne (φ.injOn hζ h1 (h0.trans h2.symm))
  have hρ (i : ℕ) : ρ ^ i ≠ 0 := pow_ne_zero _ (exp_ne_zero _)
  have h0 : (0 : ℂ) ∈ φ.target := h2 ▸ φ.map_source h1
  have hev (i : ℕ) : ∀ᶠ ζ in 𝓝 ζ₀, ζ ∈ φ.source ∧ ρ ^ i * φ ζ ∈ φ.target := by
    have h8 : ContinuousAt (fun ζ => ρ ^ i * φ ζ) ζ₀ := continuousAt_const.mul (φ.continuousAt h1)
    exact (φ.open_source.eventually_mem h1).and
      (h8.eventually (φ.open_target.eventually_mem (by simpa [h2] using h0)))
  have hφ (i : ℕ) {ζ : ℂ} (hζ : ρ ^ i * φ ζ ∈ φ.target) :
      φ (φ.symm (ρ ^ i * φ ζ)) = ρ ^ i * φ ζ := φ.right_inv hζ
  refine ⟨fun i ζ => φ.symm (ρ ^ (i + 1 : ℕ) * φ ζ), fun i => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact ContDiffAt.comp ζ₀ (h4.contDiffAt (φ.open_target.mem_nhds (by simpa [h2] using h0)))
      (contDiffAt_const.mul (h3.contDiffAt (φ.open_source.mem_nhds h1)))
  · change φ.symm (ρ ^ (i + 1 : ℕ) * φ ζ₀) = ζ₀
    rw [h2, mul_zero, ← h2, φ.left_inv h1]
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hev (i + 1)), self_mem_nhdsWithin]
      with ζ hζ hne
    have h8 := hs hζ.1 hne
    refine ⟨ContDiffAt.comp ζ (h6.contDiffAt ((φ.open_target.sdiff isClosed_singleton).mem_nhds
      ⟨hζ.2, mul_ne_zero (hρ _) h8⟩)) (contDiffAt_const.mul (h5.contDiffAt
        ((φ.open_source.sdiff isClosed_singleton).mem_nhds ⟨hζ.1, hne⟩))),
      fun h9 => ?_, fun h9 => ?_⟩
    · have h10 := hφ (i + 1) hζ.2
      rw [h9, h2] at h10
      exact mul_ne_zero (hρ _) h8 h10.symm
    · have h10 := hφ (i + 1) hζ.2
      rw [h9] at h10
      have h11 : ρ ^ (i + 1 : ℕ) = ρ ^ 0 := by
        rw [pow_zero]
        exact mul_right_cancel₀ h8 (h10.symm.trans (one_mul _).symm)
      exact absurd (hr.pow_inj (by omega) m.succ_pos h11) (Nat.succ_ne_zero _)
  · filter_upwards [hev (i + 1)] with ζ hζ
    rw [h7 _ (φ.map_target hζ.2), hφ _ hζ.2, mul_pow, ← pow_mul, mul_comm _ (m + 1), pow_mul,
      hr.pow_eq_one, one_pow, one_mul, ← h7 _ hζ.1]
  · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_all.2 fun i : Fin m =>
      hev (i + 1)), self_mem_nhdsWithin] with ζ hζ hne i k hik
    have h8 := hs (hζ i).1 hne
    have h9 := congrArg φ hik
    simp only [hφ _ (hζ _).2] at h9
    have := hr.pow_inj (by omega) (by omega) (mul_right_cancel₀ h8 h9)
    omega

end EmbeddedContact
