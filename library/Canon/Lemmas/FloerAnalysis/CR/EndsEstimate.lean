/-
The estimate for Cauchy-Riemann operators on the strip from the estimates at the two ends.
-/
import Canon.Lemmas.FloerAnalysis.CR.CompactOperator
import Canon.Lemmas.FloerAnalysis.CR.GaugeIso
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The estimate from the ends

If the operators of the limit terms `Sp`, `Sm` at the two ends are bounded below, the norm of a
section is bounded by the operator of `S` and by multiplication with a coefficient that tends to
zero at both ends: cut the section off to the two ends and the middle.

## Main results

* `FloerAnalysis.CR.exists_ends_estimate`: the estimate.
* `FloerAnalysis.CR.semiFredholm_of_ends`: the resulting finite kernel and closed range, when such
  multiplications are compact.
-/

open scoped ENNReal Topology ContDiff
open MeasureTheory Set

noncomputable section

namespace FloerAnalysis.CR

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)}

/-- A coefficient dominated by a scalar one gives a smaller term of order zero. -/
theorem norm_zeroOrder_le {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {w : ℝ × ℝ → ℝ}
    (hB : ContinuousOn B (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) (hw : ContinuousOn w
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) (hBw : ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
        ‖B x‖ ≤ w x)
    (hwb : ∃ C, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), w x ≤ C) (ξ : stripBoundarySpace F₀ F₁ p) :
    ‖zeroOrder B ξ‖ ≤
      ‖zeroOrder (fun x => w x • ContinuousLinearMap.id ℝ (Fin d → ℂ)) ξ‖ := by
  obtain ⟨C, hC⟩ := hwb
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [zeroOrder_ae_eq hB ⟨C, fun x hx => (hBw x hx).trans (hC x hx)⟩ ξ,
    zeroOrder_ae_eq (A := fun x => w x • ContinuousLinearMap.id ℝ (Fin d → ℂ))
      (hw.smul continuousOn_const) ⟨C, fun x hx => by
        have h0 : 0 ≤ w x := (norm_nonneg _).trans (hBw x hx)
        rw [norm_smul, Real.norm_of_nonneg h0]
        exact (mul_le_of_le_one_right h0 ContinuousLinearMap.norm_id_le).trans (hC x hx)⟩ ξ,
    ae_mem_strip] with x h₁ h₂ hx
  rw [h₁, h₂]
  simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul,
    Real.norm_of_nonneg ((norm_nonneg _).trans (hBw x hx))]
  exact (B x).le_of_opNorm_le (hBw x hx) _

/-- Cutting off a section by a function of `t`: a bounded map of the space of sections whose
composition with a Cauchy-Riemann operator differs from the cut off operator by a term of order
zero. -/
theorem exists_cutoff {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {C : ℝ}
    (hb : ∀ t, |φ t| ≤ C ∧ |deriv φ t| ≤ C) :
    ∃ Φ : stripBoundarySpace F₀ F₁ p →L[ℝ] stripBoundarySpace F₀ F₁ p,
      (∀ ξ, ⇑(jet (Φ ξ)) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] fun x =>
        (φ x.2 • (jet ξ x).1, φ x.2 • (jet ξ x).2.1,
          φ x.2 • (jet ξ x).2.2 + deriv φ x.2 • (jet ξ x).1)) ∧
      ∀ (A S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), ContinuousOn A
          (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) →
        (∃ K, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖A x‖ ≤ K) → ContinuousOn S
            (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) → (∃ K, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
            ‖S x‖ ≤ K) →
        ∀ ξ, ‖crOperator A (Φ ξ)‖ ≤ C * ‖crOperator S ξ‖ +
          ‖zeroOrder (fun x => φ x.2 • (A x - S x) +
            deriv φ x.2 • (Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ))) ξ‖ := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0).1
  set G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun x => φ x.2 • ContinuousLinearMap.id ℝ (Fin d → ℂ) with hG
  have hGs : ContDiff ℝ ∞ G := (hφ.comp contDiff_snd).smul contDiff_const
  have hGd : ∀ x v, fderiv ℝ G x v = (v.2 * deriv φ x.2) • ContinuousLinearMap.id ℝ (Fin d → ℂ) :=
    fun x v => by
      have h1 : HasFDerivAt (fun y : ℝ × ℝ => φ y.2)
          (deriv φ x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) x :=
        ((hφ.differentiable (by simp) x.2).hasDerivAt).comp_hasFDerivAt x hasFDerivAt_snd
      rw [hG, (h1.smul_const (ContinuousLinearMap.id ℝ (Fin d → ℂ))).fderiv]
      simp [mul_comm]
  have hid : ‖ContinuousLinearMap.id ℝ (Fin d → ℂ)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hGb : ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖G x‖ ≤ C ∧
      ‖fderiv ℝ G x‖ ≤ C := fun x _ => by
    refine ⟨?_, ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_⟩
    · rw [hG, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) hid).trans (hb x.2).1
    · rw [hGd, norm_smul, norm_mul, Real.norm_eq_abs (deriv φ x.2)]
      refine (mul_le_of_le_one_right (by positivity) hid).trans ?_
      rw [mul_comm]
      exact mul_le_mul (hb x.2).2 (norm_snd_le v) (norm_nonneg _) hC
  obtain ⟨hc, hcb⟩ := continuousOn_gaugeJet hGs hGb
  have hm := gauge_mem (F₀ := F₀) (F₁ := F₁) (F₀' := F₀) (F₁' := F₁) (p := p) hGs hGb
    (fun t v hv => Submodule.smul_mem _ _ hv) (fun t v hv => Submodule.smul_mem _ _ hv)
  set Φ := ((coeffMap fun x => gaugeJet (G x) (fderiv ℝ G x (1, 0)) (fderiv ℝ G x (0, 1))).comp
    (stripBoundarySpace F₀ F₁ p).subtypeL).codRestrict _ hm with hΦ
  have hjet : ∀ ξ, ⇑(jet (Φ ξ)) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] fun x =>
      (φ x.2 • (jet ξ x).1, φ x.2 • (jet ξ x).2.1,
        φ x.2 • (jet ξ x).2.2 + deriv φ x.2 • (jet ξ x).1) := fun ξ => by
    filter_upwards [coeffMap_ae_eq hc hcb (jet ξ)] with x hx
    refine hx.trans ?_
    simp only [gaugeJet_apply, hGd]
    simp [hG]
  refine ⟨Φ, hjet, fun A S hA hAb hS hSb ξ => ?_⟩
  set B := fun x : ℝ × ℝ => φ x.2 • (A x - S x) +
    deriv φ x.2 • (Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)) with hB
  have hBc : ContinuousOn B (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    ((hφ.continuous.comp continuous_snd).continuousOn.smul (hA.sub hS)).add
      (((hφ.continuous_deriv (by simp)).comp continuous_snd).continuousOn.smul continuousOn_const)
  have hBb : ∃ K, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖B x‖ ≤ K := by
    obtain ⟨KA, hKA⟩ := hAb
    obtain ⟨KS, hKS⟩ := hSb
    refine ⟨C * (KA + KS) + C, fun x hx => (norm_add_le _ _).trans (add_le_add ?_ ?_)⟩
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hb x.2).1 ((norm_sub_le _ _).trans (add_le_add (hKA x hx) (hKS x hx)))
        (norm_nonneg _) hC
    · rw [norm_smul, Real.norm_eq_abs, norm_smul, Complex.norm_I, one_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hid).trans (hb x.2).2
  have hpt : ⇑(crOperator A (Φ ξ)) =ᵐ[volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
      fun x => G x (crOperator S ξ x) + zeroOrder B ξ x := by
    filter_upwards [isCauchyRiemannOperator_crOperator hA hAb (Φ ξ),
      isCauchyRiemannOperator_crOperator (F₀ := F₀) (F₁ := F₁) hS hSb ξ,
      zeroOrder_ae_eq hBc hBb ξ, hjet ξ, rep_ae_eq ξ] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, h₃, ← h₅, show (↑(Φ ξ) : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) = jet (Φ ξ) from rfl, h₄]
    simp only [hB, hG, smul_apply, add_apply, sub_apply, ContinuousLinearMap.id_apply, map_smul,
      smul_add, smul_sub, smul_comm Complex.I]
    abel
  have hGLp : ⇑(coeffMap (p := p) G (crOperator S ξ)) =ᵐ[volume.restrict
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))]
      fun x => G x (crOperator S ξ x) :=
    coeffMap_ae_eq hGs.continuous.continuousOn ⟨C, fun x hx => (hGb x hx).1⟩ _
  have heq : crOperator A (Φ ξ) = coeffMap G (crOperator S ξ) + zeroOrder B ξ := by
    refine Lp.ext (hpt.trans ?_)
    filter_upwards [Lp.coeFn_add (coeffMap G (crOperator S ξ)) (zeroOrder B ξ), hGLp] with x h₁ h₂
    rw [h₁, Pi.add_apply, h₂]
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hGLp, ae_mem_strip] with x hx hxs
  rw [hx]
  exact (G x).le_of_opNorm_le (hGb x hxs).1 _

/-- Smooth cut-offs of the two ends and of the middle, with bounded derivatives. -/
theorem exists_smooth_cutoffs :
    ∃ (φp φm φ₀ : ℝ → ℝ) (M : ℝ), ContDiff ℝ ∞ φp ∧ ContDiff ℝ ∞ φm ∧ ContDiff ℝ ∞ φ₀ ∧
      (∀ t, φp t + φm t + φ₀ t = 1) ∧ (∀ t, deriv φp t + deriv φm t + deriv φ₀ t = 0) ∧
      (∀ t ≤ 0, φp t = 0) ∧ (∀ t ≥ 0, φm t = 0) ∧
      (∀ t, 2 ≤ |t| → deriv φp t = 0 ∧ deriv φm t = 0 ∧ deriv φ₀ t = 0 ∧ φ₀ t = 0) ∧
      ∀ t, |φp t| ≤ M ∧ |deriv φp t| ≤ M ∧ |φm t| ≤ M ∧ |deriv φm t| ≤ M ∧
        |φ₀ t| ≤ M ∧ |deriv φ₀ t| ≤ M := by
  set φp : ℝ → ℝ := Real.smoothTransition with hφp
  set φm : ℝ → ℝ := fun t => Real.smoothTransition (-t) with hφm
  set φ₀ : ℝ → ℝ := fun t => 1 - φp t - φm t with hφ₀
  have hsp : ContDiff ℝ ∞ φp := Real.smoothTransition.contDiff
  have hsm : ContDiff ℝ ∞ φm := Real.smoothTransition.contDiff.comp contDiff_neg
  have hs₀ : ContDiff ℝ ∞ φ₀ := (contDiff_const.sub hsp).sub hsm
  have hp0 : ∀ t ≤ 0, φp t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos ht
  have hm0 : ∀ t ≥ 0, φm t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 ht)
  -- the derivatives vanish away from a compact interval
  have hd : ∀ φ : ℝ → ℝ, (∀ t, 1 ≤ |t| → ∀ᶠ u in 𝓝 t, φ u = φ t) →
      ∀ t, 1 ≤ |t| → deriv φ t = 0 := fun φ h t ht => by
    rw [Filter.EventuallyEq.deriv_eq (h t ht : φ =ᶠ[𝓝 t] fun _ => φ t), deriv_const]
  have h1p : ∀ t, 2 ≤ |t| → ∀ᶠ u in 𝓝 t, φp u = φp t ∧ φm u = φm t := by
    intro t ht
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h] at ht
      filter_upwards [lt_mem_nhds (show (1 : ℝ) < t by linarith)] with u hu
      exact ⟨by rw [hφp, Real.smoothTransition.one_of_one_le hu.le,
        Real.smoothTransition.one_of_one_le (by linarith)], by rw [hm0 u (by linarith), hm0 t h]⟩
    · rw [abs_of_neg h] at ht
      filter_upwards [gt_mem_nhds (show t < -1 by linarith)] with u hu
      refine ⟨by rw [hp0 u (by linarith), hp0 t h.le], ?_⟩
      simp only [hφm]
      rw [Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith)]
  have h2 : ∀ t, 2 ≤ |t| → deriv φp t = 0 ∧ deriv φm t = 0 ∧ deriv φ₀ t = 0 ∧ φ₀ t = 0 := by
    intro t ht
    have ev := h1p t ht
    have e : ∀ φ : ℝ → ℝ, (∀ᶠ u in 𝓝 t, φ u = φ t) → deriv φ t = 0 := fun φ h => by
      rw [Filter.EventuallyEq.deriv_eq (h : φ =ᶠ[𝓝 t] fun _ => φ t), deriv_const]
    refine ⟨e _ (ev.mono fun u h => h.1), e _ (ev.mono fun u h => h.2),
      e _ (ev.mono fun u h => by simp only [hφ₀, h.1, h.2]), ?_⟩
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h] at ht
      simp [hφ₀, hm0 t h, hφp, Real.smoothTransition.one_of_one_le (show 1 ≤ t by linarith)]
    · rw [abs_of_neg h] at ht
      simp [hφ₀, hp0 t h.le, hφm, Real.smoothTransition.one_of_one_le (show 1 ≤ -t by linarith)]
  obtain ⟨M, hM⟩ : ∃ M, ∀ t, |φp t| ≤ M ∧ |deriv φp t| ≤ M ∧ |φm t| ≤ M ∧ |deriv φm t| ≤ M ∧
      |φ₀ t| ≤ M ∧ |deriv φ₀ t| ≤ M := by
    have hc : Continuous fun t => |deriv φp t| + |deriv φm t| + |deriv φ₀ t| :=
      ((hsp.continuous_deriv (by simp)).abs.add (hsm.continuous_deriv (by simp)).abs).add
        (hs₀.continuous_deriv (by simp)).abs
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).bddAbove_image hc.continuousOn
    have hK' : ∀ t, |deriv φp t| + |deriv φm t| + |deriv φ₀ t| ≤ max K 3 := fun t => by
      rcases le_total |t| 2 with h | h
      · exact (hK ⟨t, abs_le.1 h, rfl⟩).trans (le_max_left _ _)
      · obtain ⟨a, b, c, -⟩ := h2 t h
        simp [a, b, c]
    refine ⟨max K 3, fun t => ?_⟩
    have a := hK' t
    have p1 : |φp t| ≤ 1 := abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg t],
      Real.smoothTransition.le_one t⟩
    have m1 : |φm t| ≤ 1 := abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg (-t)],
      Real.smoothTransition.le_one (-t)⟩
    have o1 : |φ₀ t| ≤ 3 := abs_le.2
      ⟨by linarith [Real.smoothTransition.le_one t, Real.smoothTransition.le_one (-t)],
       by linarith [Real.smoothTransition.nonneg t, Real.smoothTransition.nonneg (-t)]⟩
    have := le_max_right K (3 : ℝ)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [abs_nonneg (deriv φp t), abs_nonneg (deriv φm t), abs_nonneg (deriv φ₀ t)]
  refine ⟨φp, φm, φ₀, M, hsp, hsm, hs₀, fun t => by simp [hφ₀], fun t => ?_, hp0, hm0, h2, hM⟩
  have hd₀ : deriv φ₀ t = -deriv φp t - deriv φm t :=
    ((((hsp.differentiable (by simp) t).hasDerivAt).const_sub 1).sub
      (hsm.differentiable (by simp) t).hasDerivAt).deriv
  rw [hd₀]
  ring

/-- The coefficient of the error of a cut-off: continuity, a bound, and its size where the
cut-off is constant. -/
theorem cutoff_coefficient {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {M K KS : ℝ}
    (hφb : ∀ t, |φ t| ≤ M ∧ |deriv φ t| ≤ M)
    {T S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hT : ContinuousOn T
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (hTK : ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖T x‖ ≤ K) (hS : ContinuousOn S
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (hSK : ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖S x‖ ≤ KS) :
    ContinuousOn (fun x => φ x.2 • (T x - S x) +
        deriv φ x.2 • (Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)))
            (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∧
      (∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖φ x.2 • (T x - S x) +
        deriv φ x.2 • (Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ))‖ ≤
          M * (K + KS) + M * ‖Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)‖) ∧
      ∀ x : ℝ × ℝ, deriv φ x.2 = 0 → ‖φ x.2 • (T x - S x) +
        deriv φ x.2 • (Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ))‖ ≤
          |φ x.2| * ‖S x - T x‖ := by
  refine ⟨((hφ.continuous.comp continuous_snd).continuousOn.smul (hT.sub hS)).add
    (((hφ.continuous_deriv (by simp)).comp continuous_snd).continuousOn.smul continuousOn_const),
    fun x hx => (norm_add_le _ _).trans (add_le_add ?_ ?_), fun x hx => ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hφb _).1 ((norm_sub_le _ _).trans (add_le_add (hTK x hx) (hSK x hx)))
      (norm_nonneg _) ((abs_nonneg _).trans (hφb x.2).1)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hφb _).2 (norm_nonneg _)
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hx, norm_zero, zero_mul, add_zero, Real.norm_eq_abs, norm_sub_rev]

/-- A section is the sum of its three cut-offs. -/
theorem eq_add_of_cutoffs {a b c : ℝ → ℝ} (h : ∀ t, a t + b t + c t = 1)
    (h' : ∀ t, deriv a t + deriv b t + deriv c t = 0)
    {ξ ξa ξb ξc : stripBoundarySpace F₀ F₁ p}
    (ha : ⇑(jet ξa) =ᵐ[volume.restrict
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] fun x => (a x.2 • (jet ξ x).1,
      a x.2 • (jet ξ x).2.1, a x.2 • (jet ξ x).2.2 + deriv a x.2 • (jet ξ x).1))
    (hb : ⇑(jet ξb) =ᵐ[volume.restrict
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] fun x => (b x.2 • (jet ξ x).1,
      b x.2 • (jet ξ x).2.1, b x.2 • (jet ξ x).2.2 + deriv b x.2 • (jet ξ x).1))
    (hc : ⇑(jet ξc) =ᵐ[volume.restrict
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))] fun x => (c x.2 • (jet ξ x).1,
      c x.2 • (jet ξ x).2.1, c x.2 • (jet ξ x).2.2 + deriv c x.2 • (jet ξ x).1)) :
    ξ = ξa + ξb + ξc := by
  refine Subtype.ext (Lp.ext (Filter.EventuallyEq.symm ?_))
  simp only [Submodule.coe_add]
  filter_upwards [Lp.coeFn_add (jet ξa + jet ξb) (jet ξc), Lp.coeFn_add (jet ξa) (jet ξb),
    ha, hb, hc] with x e₁ e₂ e₃ e₄ e₅
  rw [e₁, Pi.add_apply, e₂, Pi.add_apply, e₃, e₄, e₅]
  have h₁ := h x.2
  have h₂ := h' x.2
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_add, Prod.snd_add] <;>
    match_scalars <;> linarith

/-- The map of a cut off section is the cut off map. -/
theorem zeroOrder_id_cutoff {φ : ℝ → ℝ} (hφ : Continuous φ) {M : ℝ} (hM : ∀ t, |φ t| ≤ M)
    {ξ η : stripBoundarySpace F₀ F₁ p}
    (hη : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)),
        (jet η x).1 = φ x.2 • (jet ξ x).1) :
    zeroOrder (fun _ => ContinuousLinearMap.id ℝ (Fin d → ℂ)) η =
      zeroOrder (fun x => φ x.2 • ContinuousLinearMap.id ℝ (Fin d → ℂ)) ξ := by
  have hbd : ∃ R, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖φ x.2 • ContinuousLinearMap.id ℝ (Fin d
      → ℂ)‖ ≤ R :=
    ⟨M, fun x _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans (hM _)⟩
  refine Lp.ext ((zeroOrder_ae_eq continuousOn_const
    ⟨1, fun x _ => ContinuousLinearMap.norm_id_le⟩ η).trans ?_)
  filter_upwards [hη, rep_ae_eq ξ, rep_ae_eq η,
      zeroOrder_ae_eq (A := fun x => φ x.2 • ContinuousLinearMap.id ℝ (Fin d → ℂ))
    ((hφ.comp continuous_snd).continuousOn.smul continuousOn_const) hbd ξ] with x e₁ r₁ r₂ e₂
  rw [e₂, ← r₁, ← r₂, e₁]
  rfl

/-- The norm of a section is bounded by its Cauchy-Riemann operator and a decaying term of order
zero, when the operators of the limits of the term of order zero at both ends are bounded
below. -/
theorem exists_ends_estimate {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {Sp Sm : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : ContinuousOn S (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) (hSb : ∃ C, ∀ x ∈
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖S x‖ ≤ C)
    (hSp : ContinuousOn Sp (Icc 0 1)) (hSm : ContinuousOn Sm (Icc 0 1))
    (htop : ∀ ε > 0, ∃ R, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), R ≤ x.2 → ‖S x - Sp x.1‖ ≤ ε)
    (hbot : ∀ ε > 0, ∃ R, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), x.2 ≤ R → ‖S x - Sm x.1‖ ≤ ε)
    (hLP : ∃ C, ∀ ξ : stripBoundarySpace F₀ F₁ p, ‖ξ‖ ≤ C * (‖crOperator (fun _ => 0) ξ‖ +
      ‖zeroOrder (fun _ => ContinuousLinearMap.id ℝ (Fin d → ℂ)) ξ‖))
    (hp : ∃ C, ∀ ξ : stripBoundarySpace F₀ F₁ p, ‖ξ‖ ≤ C * ‖crOperator (fun x => Sp x.1) ξ‖)
    (hm : ∃ C, ∀ ξ : stripBoundarySpace F₀ F₁ p, ‖ξ‖ ≤ C * ‖crOperator (fun x => Sm x.1) ξ‖) :
    ∃ w : ℝ × ℝ → ℝ, ContinuousOn w (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∧ (∃ C, ∀ x ∈
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), |w x| ≤ C) ∧
      (∀ ε > 0, ∃ R, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), R ≤ |x.2| → |w x| ≤ ε) ∧
      ∃ C, ∀ ξ : stripBoundarySpace F₀ F₁ p, ‖ξ‖ ≤ C * (‖crOperator S ξ‖ +
        ‖zeroOrder (fun x => w x • ContinuousLinearMap.id ℝ (Fin d → ℂ)) ξ‖) := by
  obtain ⟨φp, φm, φ₀, M, hsp, hsm, hs₀, hsum, hdsum, hp0, hm0, h2, hM⟩ := exists_smooth_cutoffs
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0).1
  obtain ⟨Φp, hjp, hop⟩ := exists_cutoff (F₀ := F₀) (F₁ := F₁) (p := p) hsp
    fun t => ⟨(hM t).1, (hM t).2.1⟩
  obtain ⟨Φm, hjm, hom⟩ := exists_cutoff (F₀ := F₀) (F₁ := F₁) (p := p) hsm
    fun t => ⟨(hM t).2.2.1, (hM t).2.2.2.1⟩
  obtain ⟨Φ₀, hj₀, ho₀⟩ := exists_cutoff (F₀ := F₀) (F₁ := F₁) (p := p) hs₀
    fun t => ⟨(hM t).2.2.2.2.1, (hM t).2.2.2.2.2⟩
  have hA : ∀ T : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ContinuousOn T (Icc 0 1) →
      ContinuousOn (fun x : ℝ × ℝ => T x.1) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) ∧ ∃ K, ∀ x ∈
          (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖T x.1‖ ≤ K := fun T hT => by
    refine ⟨hT.comp continuous_fst.continuousOn fun x hx => hx.1, ?_⟩
    obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image hT.norm
    exact ⟨K, fun x hx => hK ⟨x.1, hx.1, rfl⟩⟩
  obtain ⟨hpc, Kp, hKp⟩ := hA Sp hSp
  obtain ⟨hmc, Km, hKm⟩ := hA Sm hSm
  obtain ⟨KS, hKS⟩ := hSb
  obtain ⟨cp, bp, sp⟩ := cutoff_coefficient hsp (fun t => ⟨(hM t).1, (hM t).2.1⟩) hpc hKp hS hKS
  obtain ⟨cm, bm, sm⟩ :=
    cutoff_coefficient hsm (fun t => ⟨(hM t).2.2.1, (hM t).2.2.2.1⟩) hmc hKm hS hKS
  obtain ⟨c₀, b₀, s₀⟩ := cutoff_coefficient hs₀
    (fun t => ⟨(hM t).2.2.2.2.1, (hM t).2.2.2.2.2⟩)
    (T := fun _ => 0) continuousOn_const (fun x _ => (norm_zero).le) hS hKS
  let J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)
  let Bp := fun x : ℝ × ℝ => φp x.2 • (Sp x.1 - S x) + deriv φp x.2 • J
  let Bm := fun x : ℝ × ℝ => φm x.2 • (Sm x.1 - S x) + deriv φm x.2 • J
  let B₀ := fun x : ℝ × ℝ =>
    φ₀ x.2 • ((0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) - S x) + deriv φ₀ x.2 • J
  let w := fun x : ℝ × ℝ => ‖Bp x‖ + ‖Bm x‖ + ‖B₀ x‖ + |φ₀ x.2|
  have hwc : ContinuousOn w (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    ((cp.norm.add cm.norm).add c₀.norm).add
      (hs₀.continuous.comp continuous_snd).abs.continuousOn
  have hw0 : ∀ x, 0 ≤ w x := fun x => by positivity
  obtain ⟨W, hW⟩ : ∃ W, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), |w x| ≤ W :=
    ⟨_, fun x hx => (abs_of_nonneg (hw0 x)).le.trans
      (add_le_add (add_le_add (add_le_add (bp x hx) (bm x hx)) (b₀ x hx)) (hM x.2).2.2.2.2.1)⟩
  refine ⟨w, hwc, ⟨W, hW⟩, fun ε hε => ?_, ?_⟩
  · obtain ⟨R₁, hR₁⟩ := htop (ε / (M + 1)) (by positivity)
    obtain ⟨R₂, hR₂⟩ := hbot (ε / (M + 1)) (by positivity)
    refine ⟨max 2 (max R₁ (-R₂)), fun x hx hR => ?_⟩
    obtain ⟨a, b, c, e⟩ := h2 _ ((le_max_left _ _).trans hR)
    have hε' : ∀ r y : ℝ, |r| ≤ M → 0 ≤ y → y ≤ ε / (M + 1) → |r| * y ≤ ε := fun r y hr hy0 hy => by
      refine (mul_le_mul hr hy hy0 hM0).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    have hz : ∀ (r y : ℝ), r = 0 → |r| * y = 0 := fun r y hr => by subst hr; simp
    have e₀ : ‖B₀ x‖ ≤ 0 := (s₀ x c).trans_eq (hz _ _ e)
    have e₁ : |φ₀ x.2| = 0 := abs_eq_zero.2 e
    refine (abs_of_nonneg (hw0 x)).le.trans ?_
    show ‖Bp x‖ + ‖Bm x‖ + ‖B₀ x‖ + |φ₀ x.2| ≤ ε
    rcases le_or_gt 0 x.2 with h | h
    · have em : ‖Bm x‖ ≤ 0 := (sm x b).trans_eq (hz _ _ (hm0 _ h))
      have hR' : R₁ ≤ x.2 :=
        ((le_max_left R₁ _).trans (le_max_right 2 _)).trans (hR.trans_eq (abs_of_nonneg h))
      have ep : ‖Bp x‖ ≤ ε := (sp x a).trans (hε' _ _ (hM x.2).1 (norm_nonneg _) (hR₁ x hx hR'))
      linarith
    · have ep : ‖Bp x‖ ≤ 0 := (sp x a).trans_eq (hz _ _ (hp0 _ h.le))
      have hR' : x.2 ≤ R₂ := by
        linarith [((le_max_right R₁ (-R₂)).trans (le_max_right 2 _)).trans
          (hR.trans_eq (abs_of_neg h))]
      have em : ‖Bm x‖ ≤ ε :=
        (sm x b).trans (hε' _ _ (hM x.2).2.2.1 (norm_nonneg _) (hR₂ x hx hR'))
      linarith
  obtain ⟨C₀, hC₀⟩ := hLP
  obtain ⟨Cp, hCp⟩ := hp
  obtain ⟨Cm, hCm⟩ := hm
  refine ⟨(|Cp| + |Cm| + |C₀|) * (M + 2), fun ξ => ?_⟩
  let k := ‖zeroOrder (fun x => w x • ContinuousLinearMap.id ℝ (Fin d → ℂ)) ξ‖
  have hdom : ∀ B, ContinuousOn B (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) → (∀ x, ‖B x‖ ≤ w x) →
      ‖zeroOrder B ξ‖ ≤ k :=
    fun B hB hBw => norm_zeroOrder_le hB hwc (fun x _ => hBw x)
      ⟨W, fun x hx => (le_abs_self _).trans (hW x hx)⟩ ξ
  have hwp : ∀ x, ‖Bp x‖ ≤ w x := fun x => by
    show ‖Bp x‖ ≤ ‖Bp x‖ + ‖Bm x‖ + ‖B₀ x‖ + |φ₀ x.2|
    linarith [norm_nonneg (Bm x), norm_nonneg (B₀ x), abs_nonneg (φ₀ x.2)]
  have hwm : ∀ x, ‖Bm x‖ ≤ w x := fun x => by
    show ‖Bm x‖ ≤ ‖Bp x‖ + ‖Bm x‖ + ‖B₀ x‖ + |φ₀ x.2|
    linarith [norm_nonneg (Bp x), norm_nonneg (B₀ x), abs_nonneg (φ₀ x.2)]
  have hw₀ : ∀ x, ‖B₀ x‖ ≤ w x := fun x => by
    show ‖B₀ x‖ ≤ ‖Bp x‖ + ‖Bm x‖ + ‖B₀ x‖ + |φ₀ x.2|
    linarith [norm_nonneg (Bp x), norm_nonneg (Bm x), abs_nonneg (φ₀ x.2)]
  have hwi : ∀ x : ℝ × ℝ, ‖φ₀ x.2 • ContinuousLinearMap.id ℝ (Fin d → ℂ)‖ ≤ w x := fun x => by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans
      (le_add_of_nonneg_left (by positivity))
  have h1 : ‖Φp ξ‖ ≤ |Cp| * (M * ‖crOperator S ξ‖ + k) :=
    (hCp _).trans (mul_le_mul (le_abs_self _) ((hop _ S hpc ⟨Kp, hKp⟩ hS ⟨KS, hKS⟩ ξ).trans
      (add_le_add le_rfl (hdom _ cp hwp))) (norm_nonneg _) (abs_nonneg _))
  have h1' : ‖Φm ξ‖ ≤ |Cm| * (M * ‖crOperator S ξ‖ + k) :=
    (hCm _).trans (mul_le_mul (le_abs_self _) ((hom _ S hmc ⟨Km, hKm⟩ hS ⟨KS, hKS⟩ ξ).trans
      (add_le_add le_rfl (hdom _ cm hwm))) (norm_nonneg _) (abs_nonneg _))
  have h3 : ‖Φ₀ ξ‖ ≤ |C₀| * ((M * ‖crOperator S ξ‖ + k) + k) := by
    refine (hC₀ _).trans (mul_le_mul (le_abs_self _) (add_le_add
      ((ho₀ _ S continuousOn_const ⟨0, fun x _ => (norm_zero).le⟩ hS ⟨KS, hKS⟩ ξ).trans
        (add_le_add le_rfl (hdom _ c₀ hw₀))) ?_)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) (abs_nonneg _))
    rw [zeroOrder_id_cutoff hs₀.continuous (fun t => (hM t).2.2.2.2.1)
      ((hj₀ ξ).mono fun x hx => congrArg Prod.fst hx)]
    exact hdom _ ((hs₀.continuous.comp continuous_snd).continuousOn.smul continuousOn_const) hwi
  have hn : ‖ξ‖ ≤ ‖Φp ξ‖ + ‖Φm ξ‖ + ‖Φ₀ ξ‖ :=
    (congrArg norm (eq_add_of_cutoffs hsum hdsum (hjp ξ) (hjm ξ) (hj₀ ξ))).le.trans
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
  have hk : 0 ≤ k := norm_nonneg _
  have hb' : M * ‖crOperator S ξ‖ + k + k ≤ (M + 2) * (‖crOperator S ξ‖ + k) := by
    nlinarith [norm_nonneg (crOperator S ξ)]
  have hp' := mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_right hk) hb')
    (add_nonneg (abs_nonneg Cp) (abs_nonneg Cm))
  have h0' := mul_le_mul_of_nonneg_left hb' (abs_nonneg C₀)
  linarith

/-- When decaying terms of order zero are compact, bounded below ends give a finite dimensional
kernel and a closed range. -/
theorem semiFredholm_of_ends [CompleteSpace (stripBoundarySpace F₀ F₁ p)]
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {Sp Sm : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : ContinuousOn S (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) (hSb : ∃ C, ∀ x ∈
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖S x‖ ≤ C)
    (hSp : ContinuousOn Sp (Icc 0 1)) (hSm : ContinuousOn Sm (Icc 0 1))
    (htop : ∀ ε > 0, ∃ R, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), R ≤ x.2 → ‖S x - Sp x.1‖ ≤ ε)
    (hbot : ∀ ε > 0, ∃ R, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), x.2 ≤ R → ‖S x - Sm x.1‖ ≤ ε)
    (hLP : ∃ C, ∀ ξ : stripBoundarySpace F₀ F₁ p, ‖ξ‖ ≤ C * (‖crOperator (fun _ => 0) ξ‖ +
      ‖zeroOrder (fun _ => ContinuousLinearMap.id ℝ (Fin d → ℂ)) ξ‖))
    (hp : ∃ C, ∀ ξ : stripBoundarySpace F₀ F₁ p, ‖ξ‖ ≤ C * ‖crOperator (fun x => Sp x.1) ξ‖)
    (hm : ∃ C, ∀ ξ : stripBoundarySpace F₀ F₁ p, ‖ξ‖ ≤ C * ‖crOperator (fun x => Sm x.1) ξ‖)
    (hcomp : ∀ B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ContinuousOn B
        (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) →
      (∃ C, ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), ‖B x‖ ≤ C) → (∀ ε > 0, ∃ R, ∀ x ∈
          (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)), R ≤ |x.2| → ‖B x‖ ≤ ε) →
      IsCompactOperator (zeroOrder (F₀ := F₀) (F₁ := F₁) (p := p) B)) :
    FiniteDimensional ℝ (crOperator (F₀ := F₀) (F₁ := F₁) (p := p) S).ker ∧
      IsClosed ((crOperator (F₀ := F₀) (F₁ := F₁) (p := p) S).range :
        Set (Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))) := by
  obtain ⟨w, hw, ⟨W, hW⟩, hw0, C, hC⟩ :=
    exists_ends_estimate hS hSb hSp hSm htop hbot hLP hp hm
  have hn : ∀ x, ‖w x • ContinuousLinearMap.id ℝ (Fin d → ℂ)‖ ≤ |w x| := fun x => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  refine semiFredholm_of_norm_le _ _ (hcomp _ (hw.smul continuousOn_const)
    ⟨W, fun x hx => (hn x).trans (hW x hx)⟩ fun ε hε => ?_) hC
  obtain ⟨R, hR⟩ := hw0 ε hε
  exact ⟨R, fun x hx h => (hn x).trans (hR x hx h)⟩

end FloerAnalysis.CR
