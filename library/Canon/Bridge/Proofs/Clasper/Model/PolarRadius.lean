/-
Closed plane curves which are polar graphs.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Closed plane curves which are polar graphs

A smooth closed plane curve which turns strictly about the origin and meets each ray from it once
is the polar graph of a smooth periodic radius.

## Main results

* `Clasper.ModelBridge.exists_polarRadius`
-/

noncomputable section

open Set Filter Topology Function Real
open scoped ContDiff

namespace Clasper.ModelBridge

variable {z : ℝ → ℂ}

/-- The derivative of `(t, r) ↦ r z t` where the curve turns. -/
theorem exists_hasFDerivAt_cone (hz : ContDiff ℝ ∞ z) {t r : ℝ} (hr : 0 < r)
    (hturn : ((starRingEnd ℂ) (z t) * deriv z t).im ≠ 0) :
    ∃ L : (ℝ × ℝ) ≃L[ℝ] ℂ,
      HasFDerivAt (fun x : ℝ × ℝ => x.2 • z x.1) (L : (ℝ × ℝ) →L[ℝ] ℂ) (t, r) := by
  have hd : HasDerivAt z (deriv z t) t := (hz.differentiable (by simp) t).hasDerivAt
  have h1 : HasFDerivAt (fun x : ℝ × ℝ => z x.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv z t)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
      (t, r) :=
    hd.hasFDerivAt.comp (t, r) hasFDerivAt_fst
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := (t, r))).smul h1
  set D : (ℝ × ℝ) →L[ℝ] ℂ := r • ((ContinuousLinearMap.toSpanSingleton ℝ (deriv z t)).comp
    (ContinuousLinearMap.fst ℝ ℝ ℝ)) + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (z t) with hD
  have hinj : Injective D.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ h
    have he : (r * a : ℂ) * deriv z t + (b : ℂ) * z t = 0 := by
      simpa [hD, Complex.real_smul, mul_assoc] using h
    have hi := congrArg (fun w => ((starRingEnd ℂ) (z t) * w).im) he
    simp only [mul_add, mul_zero, Complex.zero_im, Complex.add_im] at hi
    have e1 : ((starRingEnd ℂ) (z t) * ((r * a : ℂ) * deriv z t)).im =
        r * a * ((starRingEnd ℂ) (z t) * deriv z t).im := by
      simp [Complex.mul_im, Complex.mul_re]; ring
    have e2 : ((starRingEnd ℂ) (z t) * ((b : ℂ) * z t)).im = 0 := by
      simp [Complex.mul_im, Complex.mul_re]; ring
    rw [e1, e2, add_zero] at hi
    have ha : a = 0 := by
      rcases mul_eq_zero.1 hi with h' | h'
      · exact (mul_eq_zero.1 h').resolve_left hr.ne'
      · exact absurd h' hturn
    subst ha
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_add, mul_eq_zero,
      Complex.ofReal_eq_zero] at he
    rcases he with hb | hb
    · rw [hb]; rfl
    · exact absurd (by simp [hb]) hturn
  have hrank : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by
    simp [Complex.finrank_real_complex]
  refine ⟨(LinearEquiv.ofInjectiveOfFinrankEq D.toLinearMap hinj hrank).toContinuousLinearEquiv, ?_⟩
  refine h2.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  exact (LinearMap.congr_fun (LinearEquiv.coe_ofInjectiveOfFinrankEq D.toLinearMap hinj hrank)
      v).symm

/-- **A turning closed curve that meets each ray once is a polar graph.** -/
theorem exists_polarRadius (hz : ContDiff ℝ ∞ z) (hp : Periodic z (2 * π))
    (hturn : ∀ t, ((starRingEnd ℂ) (z t) * deriv z t).im ≠ 0)
    (hray : ∀ s t (r : ℝ), 0 < r → z s = r • z t → ∃ n : ℤ, s = t + n * (2 * π)) :
    ∃ R : ℝ → ℝ, ContDiff ℝ ∞ R ∧ Periodic R (2 * π) ∧ (∀ φ, 0 < R φ) ∧
      (∀ t, ‖z t‖ = R (z t).arg) ∧
      ∀ φ, ∃ t, z t = (R φ : ℂ) * Complex.exp (φ * Complex.I) := by
  have hne : ∀ t, z t ≠ 0 := fun t h => hturn t (by simp [h])
  set S : Set ℂ := {η | ∃ (t r : ℝ), 0 < r ∧ r • z t = η} with hS
  have hcone : ∀ t r : ℝ, 0 < r → ∀ᶠ η in 𝓝 (r • z t), η ∈ S := by
    intro t r hr
    obtain ⟨L, hL⟩ := exists_hasFDerivAt_cone hz hr (hturn t)
    have hc : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => x.2 • z x.1) (t, r) :=
      (contDiff_snd.smul (hz.comp contDiff_fst)).contDiffAt
    have hs := hc.hasStrictFDerivAt' hL (by simp)
    rw [← hs.map_nhds_eq_of_equiv, eventually_map]
    filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds hr)] with x hx
    exact ⟨x.1, x.2, hx, rfl⟩
  have hperiod : ∀ t, z t = z (toIcoMod two_pi_pos 0 t) := fun t => (hp.sub_zsmul_eq _).symm
  -- every direction is met
  have hP : {φ : ℝ | Complex.exp (φ * Complex.I) ∈ S} = univ := by
    have hcont : Continuous fun φ : ℝ => Complex.exp (φ * Complex.I) := by fun_prop
    refine IsClopen.eq_univ ⟨?_, ?_⟩ ?_
    · have e : {φ : ℝ | Complex.exp (φ * Complex.I) ∈ S} =
          (fun φ : ℝ => Complex.exp (φ * Complex.I)) ⁻¹'
          ((fun t => ‖z t‖⁻¹ • z t) '' Icc 0 (2 * π)) := by
        ext φ
        constructor
        · rintro ⟨t, r, hr, h⟩
          refine ⟨toIcoMod two_pi_pos 0 t, Ico_subset_Icc_self (by
            simpa using toIcoMod_mem_Ico two_pi_pos 0 t), ?_⟩
          have hn := congrArg norm h
          rw [norm_smul, Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I] at hn
          show ‖z _‖⁻¹ • z _ = _
          rw [← hperiod, show ‖z t‖⁻¹ = r from (eq_inv_of_mul_eq_one_left hn).symm]
          exact h
        · rintro ⟨t, -, h⟩
          exact ⟨t, _, inv_pos.2 (norm_pos_iff.2 (hne t)), h⟩
      rw [e]
      exact ((isCompact_Icc.image ((hz.continuous.norm.inv₀ fun t =>
        norm_ne_zero_iff.2 (hne t)).smul hz.continuous)).isClosed).preimage hcont
    · refine isOpen_iff_mem_nhds.2 fun φ ⟨t, r, hr, h⟩ => ?_
      have := hcone t r hr
      rw [h] at this
      exact hcont.continuousAt.eventually this
    · exact ⟨(z 0).arg, 0, ‖z 0‖⁻¹, inv_pos.2 (norm_pos_iff.2 (hne 0)), by
        rw [inv_smul_eq_iff₀ (norm_ne_zero_iff.2 (hne 0)), Complex.real_smul,
          Complex.norm_mul_exp_arg_mul_I]⟩
  have hall : ∀ φ : ℝ, ∃ t r : ℝ, 0 < r ∧ r • z t = Complex.exp (φ * Complex.I) :=
    fun φ => (hP.symm ▸ mem_univ φ : φ ∈ {φ : ℝ | Complex.exp (φ * Complex.I) ∈ S})
  choose τ ρ hρ hτ using hall
  -- the radius does not depend on the choice
  have huniq : ∀ {s : ℝ} {φ r : ℝ}, 0 < r → r • z s = Complex.exp (φ * Complex.I) →
      z s = z (τ φ) := by
    intro s φ r hr h
    obtain ⟨n, rfl⟩ := hray s (τ φ) (r⁻¹ * ρ φ) (mul_pos (inv_pos.2 hr) (hρ φ))
      (by rw [mul_smul, hτ, ← h, inv_smul_smul₀ hr.ne'])
    exact hp.int_mul n _
  refine ⟨fun φ => ‖z (τ φ)‖, ?_, fun φ => ?_, fun φ => norm_pos_iff.2 (hne _), fun t => ?_,
    fun φ => ⟨τ φ, ?_⟩⟩
  · refine contDiff_iff_contDiffAt.2 fun φ => ?_
    obtain ⟨L, hL⟩ := exists_hasFDerivAt_cone hz (hρ φ) (hturn (τ φ))
    have hc : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => x.2 • z x.1) (τ φ, ρ φ) :=
      (contDiff_snd.smul (hz.comp contDiff_fst)).contDiffAt
    set inv := hc.localInverse hL (by simp)
    have hinv : ContDiffAt ℝ ∞ inv (Complex.exp (φ * Complex.I)) := by
      have := hc.to_localInverse hL (by simp)
      rwa [hτ] at this
    have he : ContDiffAt ℝ ∞ (fun ψ : ℝ => Complex.exp (ψ * Complex.I)) φ :=
      ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp).contDiffAt
    have hτ' : inv (Complex.exp (φ * Complex.I)) = (τ φ, ρ φ) := by
      rw [← hτ φ]; exact hc.localInverse_apply_image hL (by simp)
    have hg : ContDiffAt ℝ ∞ (fun ψ : ℝ => ‖z (inv (Complex.exp (ψ * Complex.I))).1‖) φ := by
      refine ContDiffAt.norm ℝ (hz.contDiffAt.comp φ ((hinv.comp φ he).fst)) ?_
      simp [hτ', hne]
    refine hg.congr_of_eventuallyEq ?_
    have hr := ((hc.hasStrictFDerivAt' hL (by simp)).eventually_right_inverse)
    simp only [hτ] at hr
    have hpos : ∀ᶠ ψ : ℝ in 𝓝 φ, 0 < (inv (Complex.exp (ψ * Complex.I))).2 := by
      refine (hinv.comp φ he).continuousAt.snd.eventually (lt_mem_nhds ?_)
      simp [hτ', hρ φ]
    filter_upwards [he.continuousAt.eventually hr, hpos] with ψ h1 h2
    exact congrArg norm (huniq h2 h1).symm
  · show ‖z (τ (φ + 2 * π))‖ = ‖z (τ φ)‖
    rw [huniq (φ := φ) (hρ (φ + 2 * π)) (by
      rw [hτ]; push_cast; rw [add_mul, Complex.exp_periodic])]
  · show ‖z t‖ = ‖z (τ (z t).arg)‖
    rw [← huniq (inv_pos.2 (norm_pos_iff.2 (hne t))) (s := t)]
    rw [inv_smul_eq_iff₀ (norm_ne_zero_iff.2 (hne t)), Complex.real_smul,
      Complex.norm_mul_exp_arg_mul_I]
  · have h := hτ φ
    have hn := congrArg norm h
    rw [norm_smul, Real.norm_of_nonneg (hρ φ).le, Complex.norm_exp_ofReal_mul_I] at hn
    rw [← h, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_comm ‖z (τ φ)‖, hn,
      Complex.ofReal_one, one_mul]

end Clasper.ModelBridge
