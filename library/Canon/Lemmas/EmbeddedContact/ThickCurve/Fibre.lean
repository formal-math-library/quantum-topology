/-
Integrals of closed two-forms over the fibres of a product.
-/
import Canon.Lemmas.Analysis.ParametricSetIntegral
import Canon.Lemmas.EmbeddedContact.Index.PlaneCoord
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Integrals of closed two-forms over fibres

Let `τ` be a closed two-form on `ℂ × ℂ` whose support is compact in the fibres of the first
projection. The integral of a function against `τ` over a fibre is differentiable in the fibre, and
its derivative does not contain derivatives of `τ`: integrate by parts.

* `EmbeddedContact.hasFDerivAt_integral_fibre`
-/

open Complex MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

namespace EmbeddedContact

/-- Integration by parts with a function of compact support. -/
theorem integral_fderiv_mul {g h : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (hh : ContDiff ℝ 1 h) (v : ℂ) :
    ∫ z, fderiv ℝ g z v * h z = -∫ z, g z * fderiv ℝ h z v := by
  have hg' : Continuous fun z => fderiv ℝ g z v :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hh' : Continuous fun z => fderiv ℝ h z v :=
    (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := g) (g := h)
    ((hg'.mul hh.continuous).integrable_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) v).mul_right)
    ((hg.continuous.mul hh').integrable_of_hasCompactSupport hc.mul_right)
    ((hg.continuous.mul hh.continuous).integrable_of_hasCompactSupport hc.mul_right)
    (fun x _ => hg.differentiable one_ne_zero x) fun x _ => hh.differentiable one_ne_zero x,
    neg_neg]

variable {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {w₀ : ℂ} {R : ℝ} {h : ℂ → ℂ}

/-- The derivative of a closed two-form in one direction, by those in two others. -/
theorem fderiv_apply_of_extDeriv {p : ℂ × ℂ} (hd : extDeriv τ p = 0) (x y z : ℂ × ℂ) :
    fderiv ℝ τ p x ![y, z] = fderiv ℝ τ p y ![x, z] - fderiv ℝ τ p z ![x, y] := by
  have h := congrArg (fun t => t ![x, y, z]) hd
  have h₁ : Fin.removeNth 1 ![x, y, z] = ![x, z] := by
    ext i : 1
    fin_cases i <;> rfl
  have h₂ : Fin.removeNth 2 ![x, y, z] = ![x, y] := by
    ext i : 1
    fin_cases i <;> rfl
  simp only [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply] at h
  simp [Fin.sum_univ_three, h₁, h₂] at h
  linarith

/-- Integrals over the fibres of a closed two-form that is defined on whole fibres. -/
theorem hasFDerivAt_integral_of_extDeriv {U : Set ℂ} (hU : IsOpen U)
    (hτ : ContDiffOn ℝ ∞ τ (U ×ˢ univ)) (hd : ∀ p ∈ U ×ˢ univ, extDeriv τ p = 0)
    (h0 : ∀ w z, R < ‖z‖ → τ (w, z) = 0) (hh : ContDiff ℝ ∞ h) (hw : w₀ ∈ U) :
    ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt (fun w => ∫ z, (τ (w, z) ![(0, 1), (0, I)] : ℂ) * h z) D w₀ ∧
      ∀ b, D b = ∫ z, ((τ (w₀, z) ![(0, I), (b, 0)] : ℂ) * fderiv ℝ h z 1 +
        (τ (w₀, z) ![(b, 0), (0, 1)] : ℂ) * fderiv ℝ h z I) := by
  have hO : IsOpen (U ×ˢ (univ : Set ℂ)) := hU.prod isOpen_univ
  have hK : IsCompact (closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  have hv (u v : ℂ × ℂ) : ContDiffOn ℝ ∞ (fun p => (τ p ![u, v] : ℂ)) (U ×ˢ univ) :=
    ofRealCLM.contDiff.comp_contDiffOn
      ((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![u, v]).contDiff.comp_contDiffOn hτ)
  have hF : ContDiffOn ℝ 1 (fun p => (τ p ![(0, 1), (0, I)] : ℂ) * h p.2) (U ×ˢ univ) :=
    ((hv _ _).mul (hh.comp contDiff_snd).contDiffOn).of_le (by simp)
  have hg (u v : ℂ × ℂ) : ContDiff ℝ 1 fun z => (τ (w₀, z) ![u, v] : ℂ) :=
    ((hv u v).comp_contDiff (contDiff_prodMk_right w₀) fun z => ⟨hw, mem_univ z⟩).of_le (by simp)
  have hg0 (u v : ℂ × ℂ) (w z : ℂ) (hz : z ∉ closedBall 0 R) : (τ (w, z) ![u, v] : ℂ) = 0 := by
    rw [h0 w z (by simpa using hz)]
    simp
  have hc (u v : ℂ × ℂ) : HasCompactSupport fun z => (τ (w₀, z) ![u, v] : ℂ) :=
    HasCompactSupport.intro hK (hg0 u v w₀)
  have hev (u v : ℂ × ℂ) (z : ℂ) : HasFDerivAt (fun p => (τ p ![u, v] : ℂ))
      (ofRealCLM ∘L ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![u, v] ∘L fderiv ℝ τ (w₀, z))
      (w₀, z) :=
    ofRealCLM.hasFDerivAt.comp _
      ((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![u, v]).hasFDerivAt.comp _
        ((hτ.contDiffAt (hO.mem_nhds ⟨hw, mem_univ z⟩)).differentiableAt (by simp)).hasFDerivAt)
  have hg' (u v : ℂ × ℂ) (z c : ℂ) : fderiv ℝ (fun z => (τ (w₀, z) ![u, v] : ℂ)) z c =
      (fderiv ℝ τ (w₀, z) (0, c) ![u, v] : ℂ) :=
    DFunLike.congr_fun ((hev u v z).comp z (hasFDerivAt_prodMk_right w₀ z)).fderiv c
  have hF' (b z : ℂ) : fderivWithin ℝ (fun p => (τ p ![(0, 1), (0, I)] : ℂ) * h p.2) (U ×ˢ univ)
      (w₀, z) (b, 0) =
        fderiv ℝ (fun z => (τ (w₀, z) ![(b, 0), (0, I)] : ℂ)) z 1 * h z -
          fderiv ℝ (fun z => (τ (w₀, z) ![(b, 0), (0, 1)] : ℂ)) z I * h z := by
    have h₁ := (hev (0, 1) (0, I) z).mul ((hh.differentiable (by simp) z).hasFDerivAt.comp (w₀, z)
      hasFDerivAt_snd)
    rw [fderivWithin_of_isOpen hO ⟨hw, mem_univ z⟩, hg', hg', ← sub_mul, ← ofReal_sub,
      ← fderiv_apply_of_extDeriv (hd _ ⟨hw, mem_univ z⟩)]
    refine (DFunLike.congr_fun h₁.fderiv (b, 0)).trans ?_
    simp [mul_comm]
  have hi (u v : ℂ × ℂ) (c : ℂ) :
      Integrable fun z => fderiv ℝ (fun z => (τ (w₀, z) ![u, v] : ℂ)) z c * h z :=
    ((((hg u v).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hh.continuous).integrable_of_hasCompactSupport ((hc u v).fderiv_apply (𝕜 := ℝ) c).mul_right
  have hi' (u v : ℂ × ℂ) (c : ℂ) : Integrable fun z => (τ (w₀, z) ![u, v] : ℂ) * fderiv ℝ h z c :=
    ((hg u v).continuous.mul ((hh.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport (hc u v).mul_right
  have hs (u v : ℂ × ℂ) (c z : ℂ) (hz : z ∉ closedBall 0 R) :
      fderiv ℝ (fun z => (τ (w₀, z) ![u, v] : ℂ)) z c = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ fun h' => hz (closure_minimal (fun y hy =>
      by_contra fun hy' => Function.mem_support.1 hy (hg0 u v w₀ y hy')) isClosed_closedBall h')]
    rfl
  have hint (w : ℂ) : ∫ z in closedBall 0 R, (τ (w, z) ![(0, 1), (0, I)] : ℂ) * h z =
      ∫ z, (τ (w, z) ![(0, 1), (0, I)] : ℂ) * h z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [hg0 _ _ w z hz, zero_mul]
  have key := ParametricSetIntegral.hasFDerivAt_setIntegral (μ := volume) (w := fun _ => 1) hU
    uniqueDiffOn_univ hK (subset_univ _) continuousOn_const hF hw
  have key' := ParametricSetIntegral.fderiv_setIntegral_apply (μ := volume) (w := fun _ => 1) hU
    uniqueDiffOn_univ hK (subset_univ _) continuousOn_const hF hw
  simp only [one_smul, hint] at key key'
  refine ⟨_, key, fun b => ?_⟩
  rw [← key.fderiv, key', integral_add (hi' _ _ _) (hi' _ _ _)]
  simp only [hF', form_swap _ (b, 0) (0, I), ofReal_neg, neg_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by simp [hs _ _ _ z hz],
    integral_sub (hi _ _ _) (hi _ _ _), integral_fderiv_mul (hg _ _) (hc _ _) (hh.of_le (by simp)),
    integral_fderiv_mul (hg _ _) (hc _ _) (hh.of_le (by simp)), sub_neg_eq_add, ← integral_neg]

/-- **Integrals over the fibres** of a closed two-form that vanishes near their boundary. -/
theorem hasFDerivAt_integral_fibre {s : ℝ} (hs : 0 < s)
    (hτ : ContDiffOn ℝ ∞ τ (ball w₀ s ×ˢ ball 0 R))
    (hd : ∀ p ∈ ball w₀ s ×ˢ ball 0 R, extDeriv τ p = 0) {R' : ℝ} (hR : R' < R)
    (h0 : ∀ p ∈ ball w₀ s ×ˢ ball 0 R, R' ≤ ‖p.2‖ → τ p = 0) (hh : ContDiff ℝ ∞ h) :
    ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt (fun w => ∫ z in ball 0 R, (τ (w, z) ![(0, 1), (0, I)] : ℂ) * h z)
      D w₀ ∧ ∀ b, D b = ∫ z in ball 0 R, ((τ (w₀, z) ![(0, I), (b, 0)] : ℂ) * fderiv ℝ h z 1 +
        (τ (w₀, z) ![(b, 0), (0, 1)] : ℂ) * fderiv ℝ h z I) := by
  let O : Set (ℂ × ℂ) := ball w₀ s ×ˢ ball 0 R
  have hO : IsOpen O := isOpen_ball.prod isOpen_ball
  have h₁ (p : ℂ × ℂ) (hp : p ∈ O) : O.indicator τ =ᶠ[𝓝 p] τ :=
    Filter.eventuallyEq_of_mem (hO.mem_nhds hp) fun q hq => indicator_of_mem hq τ
  have h₂ (p : ℂ × ℂ) (hp : R' < ‖p.2‖) : O.indicator τ p = 0 := by
    by_cases hp' : p ∈ O
    · rw [indicator_of_mem hp', h0 p hp' hp.le]
    · exact indicator_of_notMem hp' τ
  have h₃ (p : ℂ × ℂ) (hp : R' < ‖p.2‖) : O.indicator τ =ᶠ[𝓝 p] fun _ => 0 :=
    Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_snd.norm).mem_nhds hp) h₂
  have h₄ (p : ℂ × ℂ) (hp : p ∈ ball w₀ s ×ˢ univ) : p ∈ O ∨ R' < ‖p.2‖ :=
    (lt_or_ge ‖p.2‖ R).imp (fun h => ⟨hp.1, by simpa using h⟩) hR.trans_le
  obtain ⟨D, hD, hD'⟩ := hasFDerivAt_integral_of_extDeriv (τ := O.indicator τ) (R := R')
    isOpen_ball (fun p hp => ((h₄ p hp).elim
      (fun h => (hτ.contDiffAt (hO.mem_nhds h)).congr_of_eventuallyEq (h₁ p h))
      fun h => contDiffAt_const.congr_of_eventuallyEq (h₃ p h)).contDiffWithinAt)
    (fun p hp => (h₄ p hp).elim (fun h => (h₁ p h).extDeriv_eq.trans (hd p h))
      fun h => (h₃ p h).extDeriv_eq.trans (by
        ext
        simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]))
    (fun w z => h₂ (w, z)) hh (mem_ball_self hs)
  have h₅ (w : ℂ) (hw : w ∈ ball w₀ s) (G : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ → ℂ → ℂ)
      (hG : ∀ z, G 0 z = 0) :
      ∫ z, G (O.indicator τ (w, z)) z = ∫ z in ball 0 R, G (τ (w, z)) z := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball 0 R) fun z hz => by
      rw [indicator_of_notMem fun h => hz h.2, hG]]
    exact setIntegral_congr_fun measurableSet_ball fun z hz => by
      simp only [indicator_of_mem (show (w, z) ∈ O from ⟨hw, hz⟩)]
  refine ⟨D, hD.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (ball_mem_nhds w₀ hs)
    fun w hw => (h₅ w hw (fun t z => (t ![(0, 1), (0, I)] : ℂ) * h z) (by simp)).symm), fun b => ?_⟩
  exact (hD' b).trans (h₅ w₀ (mem_ball_self hs) (fun t z => (t ![(0, I), (b, 0)] : ℂ) *
    fderiv ℝ h z 1 + (t ![(b, 0), (0, 1)] : ℂ) * fderiv ℝ h z I) (by simp))

end EmbeddedContact
