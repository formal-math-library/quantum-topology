/-
Mollifications of continuous functions that are weakly holomorphic.
-/
import Canon.Lemmas.Analysis.DiracSystem.Mollify
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.Liouville

/-!
# Weakly holomorphic functions

The mollifications of a continuous weak solution of an equation of the first order with constant
coefficients solve the equation. So a bounded continuous function on `ℂ × ℂ` that is weakly
holomorphic in the first variable does not depend on it.

## Main results

* `WeakHolomorphic.tendstoUniformlyOn_mollify`: mollifications converge uniformly on compact sets.
* `WeakHolomorphic.fderiv_mollify_sub`: the equation of the mollifications.
* `WeakHolomorphic.apply_eq_of_bounded`: bounded functions.
-/

open Complex DiracSystem Filter MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

namespace WeakHolomorphic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A mollification is near the values of the function. -/
theorem norm_mollify_sub_le {w : E → F} (hw : Continuous w) {ε C : ℝ} (hε : 0 < ε) {x : E} {c : F}
    (h : ∀ t, ‖t‖ < ε → ‖w (x - t) - c‖ ≤ C) : ‖mollify μ ε w x - c‖ ≤ C := by
  have hi : Integrable (mollifier μ ε) μ :=
    (contDiff_mollifier ε).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_mollifier hε)
  have h1 : mollify μ ε w x - c = ∫ t, mollifier μ ε t • (w (x - t) - c) ∂μ := by
    simp only [smul_sub]
    rw [integral_sub _ (hi.smul_const _), integral_smul_const, integral_mollifier hε, one_smul,
      mollify_apply]
    exact ((contDiff_mollifier ε).continuous.smul
      (hw.comp (by fun_prop))).integrable_of_hasCompactSupport
      (hasCompactSupport_mollifier hε).smul_right
  rw [h1]
  refine (norm_integral_le_of_norm_le (hi.mul_const C) (.of_forall fun t => ?_)).trans_eq ?_
  · rw [norm_smul, Real.norm_of_nonneg (mollifier_nonneg hε t)]
    rcases lt_or_ge ‖t‖ ε with ht | ht
    · exact mul_le_mul_of_nonneg_left (h t ht) (mollifier_nonneg hε t)
    · rw [mollifier_eq_zero hε ht, zero_mul, zero_mul]
  · rw [integral_mul_const, integral_mollifier hε, one_mul]

/-- **Mollifications** of a continuous function converge uniformly on compact sets. -/
theorem tendstoUniformlyOn_mollify {w : E → F} (hw : Continuous w) {K : Set E} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n : ℕ => mollify μ (1 / (n + 1)) w) w atTop K := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.mem_uniformity_dist.1 (hK.uniformContinuousAt_of_continuousAt w
    (fun x _ => hw.continuousAt) (Metric.dist_mem_uniformity (half_pos hε)))
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hδ]
    with n hn x hx
  rw [dist_comm, dist_eq_norm]
  refine (norm_mollify_sub_le hw (by positivity) fun t ht => ?_).trans_lt (half_lt_self hε)
  have h1 : dist x (x - t) < δ := by
    rw [dist_eq_norm, sub_sub_cancel]
    exact ht.trans hn
  have h2 := h h1 hx
  rw [← dist_eq_norm, dist_comm]
  exact (le_of_lt h2)

/-- Mollifications of Lipschitz functions. -/
theorem lipschitzOnWith_mollify {w : E → F} (hw : Continuous w) {C : NNReal} {r ε : ℝ} (hε : 0 < ε)
    (h : LipschitzOnWith C w (ball 0 (r + ε))) :
    LipschitzOnWith C (mollify μ ε w) (ball 0 r) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  have hs {x t : E} (hx : x ∈ ball 0 r) (ht : ‖t‖ < ε) : x - t ∈ ball 0 (r + ε) := by
    rw [mem_ball_zero_iff] at hx ⊢
    exact (norm_sub_le x t).trans_lt (add_lt_add hx ht)
  have hi {w : E → F} (hw : Continuous w) : Integrable (fun t => mollifier μ ε t • w (x - t)) μ :=
    ((contDiff_mollifier ε).continuous.smul
      (hw.comp (by fun_prop))).integrable_of_hasCompactSupport
      (hasCompactSupport_mollifier hε).smul_right
  have hw' : Continuous fun s => w (s + (y - x)) := hw.comp (by fun_prop)
  have h1 := norm_mollify_sub_le (μ := μ) (w := fun s => w s - w (s + (y - x))) (hw.sub hw') hε
    (x := x) (c := 0) (C := C * dist x y) fun t ht => by
      rw [sub_zero, show x - t + (y - x) = y - t by abel, ← dist_eq_norm]
      refine (h.dist_le_mul _ (hs hx ht) _ (hs hy ht)).trans_eq ?_
      rw [dist_sub_right]
  have h2 : mollify μ ε (fun s => w s - w (s + (y - x))) x = mollify μ ε w x - mollify μ ε w y := by
    simp only [mollify_apply, smul_sub]
    rw [integral_sub (hi hw) (hi hw')]
    congr with t
    rw [show x - t + (y - x) = y - t by abel]
  rwa [sub_zero, h2, ← dist_eq_norm] at h1

/-- The mollifications of a weak solution of an equation with constant coefficients. -/
theorem fderiv_mollify_sub {w f : E → ℂ} (hw : Continuous w) {v v' : E}
    (h : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, (fderiv ℝ ψ x v' - I * fderiv ℝ ψ x v) * w x ∂μ = ∫ x, ψ x * f x ∂μ)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    fderiv ℝ (mollify μ ε w) x v' - I * fderiv ℝ (mollify μ ε w) x v = -mollify μ ε f x := by
  set ρ : E → ℝ := mollifier μ ε
  have hρ : ContDiff ℝ ∞ ρ := contDiff_mollifier ε
  have hρc : HasCompactSupport ρ := hasCompactSupport_mollifier hε
  have hd (s v : E) : fderiv ℝ (fun s => ρ (x - s)) s v = -fderiv ℝ ρ (x - s) v := by
    have h1 := (((hρ.differentiable (by simp)) (x - s)).hasFDerivAt.comp s
      ((hasFDerivAt_id s).const_sub x)).fderiv
    simp only [Function.comp_def] at h1
    simp [h1]
  have h1 := h _ (hρ.comp (contDiff_const.sub contDiff_id))
    (hρc.comp_homeomorph (Homeomorph.subLeft x))
  have hi (v : E) : Integrable (fun t => fderiv ℝ ρ t v • w (x - t)) μ :=
    (((hρ.continuous_fderiv (by simp)).clm_apply continuous_const).smul
      (hw.comp (by fun_prop))).integrable_of_hasCompactSupport (hρc.fderiv_apply ℝ v).smul_right
  rw [fderiv_mollify_apply hε hw.locallyIntegrable, fderiv_mollify_apply hε hw.locallyIntegrable,
    ← integral_const_mul, ← integral_sub (hi v') ((hi v).const_mul I), mollify_apply,
    ← integral_sub_left_eq_self (fun t => ρ t • f (x - t)) μ x, ← integral_sub_left_eq_self _ μ x]
  simp only [sub_sub_cancel, hd, Function.comp_def, id] at h1 ⊢
  simp only [real_smul]
  rw [← h1, ← integral_neg]
  congr with s
  push_cast
  ring

/-- Continuous functions that are weakly holomorphic in one direction and bounded do not depend on
it. -/
theorem apply_eq_of_bounded {W : ℂ × ℂ → ℂ} {C : ℝ} (hW : Continuous W) (hC : ∀ p, ‖W p‖ ≤ C)
    (h : ∀ ψ : ℂ × ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ p, (fderiv ℝ ψ p (I, 0) - I * fderiv ℝ ψ p (1, 0)) * W p = 0) (ζ z : ℂ) :
    W (ζ, z) = W (0, z) := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have h1 (p : ℂ × ℂ) := (tendstoUniformlyOn_mollify (μ := volume) hW
    (isCompact_singleton (x := p))).tendsto_at rfl
  refine tendsto_nhds_unique (h1 (ζ, z)) ((h1 (0, z)).congr fun n => ?_)
  set ε : ℝ := 1 / (n + 1)
  have hε : 0 < ε := by positivity
  have h2 : Differentiable ℂ fun ζ => mollify volume ε W (ζ, z) := fun ζ => by
    have h3 : HasFDerivAt (fun ζ => mollify volume ε W (ζ, z)) _ ζ :=
      HasFDerivAt.comp ζ ((contDiff_mollify hε hW.locallyIntegrable).differentiable (by simp)
        (ζ, z)).hasFDerivAt (hasFDerivAt_prodMk_left ζ z)
    refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h3.differentiableAt, ?_⟩
    have h4 := fderiv_mollify_sub (μ := volume) hW (f := 0) (v := (1, 0)) (v' := (I, 0))
      (fun ψ hψ hc => by simpa using h ψ hψ hc) hε (ζ, z)
    rw [h3.fderiv]
    have h5 : mollify volume ε (0 : ℂ × ℂ → ℂ) (ζ, z) = 0 := by simp [mollify_apply]
    rw [h5, neg_zero, sub_eq_zero] at h4
    simpa using h4
  refine h2.apply_eq_apply_of_bounded ?_ _ _
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := C)).subset ?_
  rintro _ ⟨ζ, rfl⟩
  have h3 := norm_mollify_sub_le (μ := volume) hW hε (x := (ζ, z)) (c := 0) (C := C)
    fun t _ => by simpa using hC _
  simpa using h3

end WeakHolomorphic
