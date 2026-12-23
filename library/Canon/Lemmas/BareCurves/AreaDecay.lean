/-
The area of a tame map in small balls.
-/
import Canon.Lemmas.BareCurves.SmallParts

/-!
# The area in small balls

By Stokes' theorem the area that a tame map has in a ball is at most a constant times the area in
the shell about the ball.  So it decays in proportion to a power of the radius.

## Main results

* `BareCurves.exists_forall_measure_ball_le`: a ball and its shell.
* `BareCurves.exists_forall_measure_ball_le_pow`: the decay of the area.
-/

open Filter Manifold MeasureTheory Set SkeinCount Topology
open FurtherProofs.OoguriVafa
open scoped ContDiff

noncomputable section

namespace BareCurves

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- **A ball and its shell**: the area in a ball is at most a constant times the area between this
ball and a larger one. -/
theorem exists_forall_measure_ball_le {C : ℝ} (hC : 0 ≤ C) : ∃ K > 0,
    ∀ (σ : SymplecticForm 𝓘(ℝ, E) X) (L : Set X) (w : X → V) (u : BareMap L)
      (μ : Measure u.carrier) (s r : ℝ) (x : X),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w → IsTameMap σ u w C → IsAreaMeasure u σ μ → 0 < s → 8 * s ≤ r →
    HasPrimitiveNear σ L w C r x → μ.real {q | ‖w (u.toFun q) - w x‖ < s} ≤
      K * (μ.real {q | ‖w (u.toFun q) - w x‖ < 8 * s} -
        μ.real {q | ‖w (u.toFun q) - w x‖ < s}) := by
  obtain ⟨D, hD, hDV⟩ := exists_cutoff V 1
  refine ⟨C * (C * 16) * D + 1, by positivity, fun σ L w u μ s r x hw hu hμ hs hsr hx => ?_⟩
  have := hμ.1
  obtain ⟨κ, hκ, hκd, hκl, hκ0⟩ := hu.exists_primitive hw hx
  let f : u.carrier → V := w ∘ u.toFun
  have hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ f := hw.comp hu.contMDiff
  have hball : ∀ t : ℝ, IsOpen {q | ‖f q - w x‖ < t} := fun t =>
    isOpen_lt (hf.continuous.sub continuous_const).norm continuous_const
  have hmono : {q | ‖f q - w x‖ < s} ⊆ {q | ‖f q - w x‖ < 8 * s} := fun q hq =>
    (show ‖f q - w x‖ < s from hq).trans_le (by linarith)
  have hr : ∀ {q}, ‖f q - w x‖ < 8 * s → ‖f q - w x‖ < r := fun h => h.trans_le hsr
  have h16 : ∀ {q q'}, ‖f q - w x‖ < 8 * s → ‖f q' - w x‖ < 8 * s →
      ‖κ q - κ q'‖ ≤ C * (16 * s) := fun {q q'} h h' => by
    refine (hκl q q' (hr h) (hr h')).trans (mul_le_mul_of_nonneg_left ?_ hC)
    have := norm_sub_le_norm_sub_add_norm_sub (f q) (w x) (f q')
    rw [norm_sub_rev (w x)] at this
    exact this.trans (by linarith)
  -- the primitive is close to a constant
  obtain ⟨κ₀, hκ₀, hκb⟩ : ∃ κ₀ : V →L[ℝ] ℝ,
      (∀ q, ‖f q - w x‖ < 8 * s → ‖κ q - κ₀‖ ≤ C * (16 * s)) ∧
        ∀ q ∈ (𝓡∂ 2).boundary u.carrier, ‖f q - w x‖ < 8 * s → κ₀ = 0 := by
    by_cases hb : ∃ q ∈ (𝓡∂ 2).boundary u.carrier, ‖f q - w x‖ < 8 * s
    · obtain ⟨q, hq, hqs⟩ := hb
      exact ⟨0, fun q' hq' => hκ0 q hq (hr hqs) ▸ h16 hq' hqs, fun _ _ _ => rfl⟩
    · push Not at hb
      by_cases hne : ∃ q, ‖f q - w x‖ < 8 * s
      · obtain ⟨q, hq⟩ := hne
        exact ⟨κ q, fun q' hq' => h16 hq' hq, fun q' hq' h => absurd h (hb q' hq').not_gt⟩
      · push Not at hne
        exact ⟨0, fun q hq => absurd hq (hne q).not_gt, fun _ _ _ => rfl⟩
  obtain ⟨G₁, hG₁, hG₁1, hG₁2, hG₁3, -⟩ := hDV (fun _ => w x) hs
  obtain ⟨G₂, hG₂, hG₂1, hG₂2, hG₂3, hG₂4⟩ := hDV (fun _ => w x) (s := 2 * s) (by positivity)
  obtain ⟨G₃, hG₃, hG₃1, hG₃2, hG₃3, -⟩ := hDV (fun _ => w x) (s := 4 * s) (by positivity)
  let g : u.carrier → ℝ := fun q => 1 - G₂ (f q)
  let ψ : u.carrier → ℝ := fun q => D / s * (G₁ (f q) * (1 - G₃ (f q)))
  have hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g := (contDiff_const.sub hG₂).contMDiff.comp hf
  have hψ : Continuous ψ := continuous_const.mul ((hG₁.continuous.comp hf.continuous).mul
    (continuous_const.sub (hG₃.continuous.comp hf.continuous)))
  have hψ0 : ∀ q, 0 ≤ ψ q := fun q => mul_nonneg (by positivity)
    (mul_nonneg (hG₁1 _).1 (sub_nonneg.2 (hG₃1 _).2))
  have hψs : ∀ q, ψ q ≠ 0 → ‖f q - w x‖ < 8 * s ∧ ¬ ‖f q - w x‖ < s := fun q hq => by
    refine ⟨lt_of_not_ge fun h => hq ?_, fun h => hq ?_⟩
    · simp only [ψ, hG₃3 (f q) fun _ => by linarith, sub_self, mul_zero]
    · simp only [ψ, hG₁2 (f q) 0 h.le, zero_mul, mul_zero]
  have hgs : ∀ q, g q ≠ 0 → ‖f q - w x‖ < 8 * s := fun q hq => by
    refine lt_of_not_ge fun h => hq ?_
    simp only [g, hG₂3 (f q) fun _ => by linarith, sub_self]
  have h1 := integral_smul_le (fun c v => hu.isSmoothForm.continuousInCharts _ c v) hf hκ
    (contMDiff_const (c := (w x, κ₀))) hg hψ hψ0 (fun p j => ?_)
    (fun p hp => hκd p (hr (hgs p hp))) (fun p hp => ⟨?_, ?_⟩)
    (C := C) (d := C * (16 * s)) fun p hp => ⟨hu.sq_norm_le p, mfderiv_const, hκ₀ p (hψs p hp).1⟩
  · rw [← hμ.2 _ hg.continuous, ← hμ.2 _ hψ] at h1
    have h2 : μ.real {q | ‖f q - w x‖ < s} ≤ ∫ q, g q ∂μ := by
      rw [← integral_indicator_one (hball _).measurableSet]
      refine integral_mono_of_nonneg (.of_forall fun q => indicator_nonneg (by simp) q)
        (.of_bound hg.continuous.aestronglyMeasurable 1 (.of_forall fun q =>
          (Real.norm_of_nonneg (sub_nonneg.2 (hG₂1 _).2)).trans_le (sub_le_self _ (hG₂1 _).1)))
        (.of_forall fun q => ?_)
      by_cases hq : q ∈ {q | ‖f q - w x‖ < s}
      · rw [indicator_of_mem hq]
        have h3 : G₂ (f q) = 0 := hG₂2 _ 0 (by linarith [show ‖f q - w x‖ < s from hq])
        exact (by simp only [g, h3, sub_zero, Pi.one_apply] : g q = _).ge
      · rw [indicator_of_notMem hq]
        exact sub_nonneg.2 (hG₂1 _).2
    have h3 : ∫ q, ψ q ∂μ ≤
        μ.real ({q | ‖f q - w x‖ < 8 * s} \ {q | ‖f q - w x‖ < s}) * (D / s) := by
      rw [← smul_eq_mul, ← integral_indicator_const _
        ((hball _).measurableSet.diff (hball _).measurableSet)]
      refine integral_mono_of_nonneg (.of_forall hψ0) ((integrable_const _).indicator
        ((hball _).measurableSet.diff (hball _).measurableSet)) (.of_forall fun q => ?_)
      rcases eq_or_ne (ψ q) 0 with h0 | h0
      · rw [h0]
        exact indicator_nonneg (fun _ _ => by positivity) _
      · rw [indicator_of_mem (show q ∈ _ \ _ from hψs q h0)]
        exact mul_le_of_le_one_right (by positivity) (mul_le_one₀ (hG₁1 _).2
          (sub_nonneg.2 (hG₃1 _).2) (sub_le_self _ (hG₃1 _).1))
    rw [measureReal_sdiff hmono (hball _).measurableSet] at h3
    have h4 := sub_nonneg.2 (measureReal_mono (μ := μ) hmono)
    calc _ ≤ C * (C * (16 * s)) * ((μ.real {q | ‖f q - w x‖ < 8 * s} -
            μ.real {q | ‖f q - w x‖ < s}) * (D / s)) :=
          h2.trans (h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
      _ = C * (C * 16) * D * (μ.real {q | ‖f q - w x‖ < 8 * s} -
            μ.real {q | ‖f q - w x‖ < s}) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) h4
  · have h2 : partialDeriv g j p = -fderiv ℝ G₂ (f p) (partialDeriv f j p) :=
      DFunLike.congr_fun (((hG₂.differentiable (by simp) (f p)).hasFDerivAt.const_sub
        1).hasMFDerivAt.comp p ((hf p).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv _
    have h3 : 0 ≤ ψ p * ‖partialDeriv f j p‖ := mul_nonneg (hψ0 p) (norm_nonneg _)
    rw [h2, abs_neg]
    rcases eq_or_ne (G₂ (f p)) 0 with h4 | h4
    · rwa [IsLocalMin.fderiv_eq_zero (.of_forall fun v => h4.trans_le (hG₂1 v).1), zero_apply,
        abs_zero]
    rcases eq_or_ne (G₂ (f p)) 1 with h5 | h5
    · rwa [IsLocalMax.fderiv_eq_zero (.of_forall fun v => (hG₂1 v).2.trans_eq h5.symm), zero_apply,
        abs_zero]
    have h6 : ψ p = D / s := by
      have h7 : G₁ (f p) = 1 := hG₁3 _ fun i => le_of_not_ge fun h => h4 (hG₂2 _ i h)
      have h8 : G₃ (f p) = 0 := hG₃2 _ 0 (le_of_not_ge fun h => h5 (hG₂3 _ fun _ => by linarith))
      simp only [ψ, h7, h8, sub_zero, mul_one]
    rw [h6]
    refine ((fderiv ℝ G₂ (f p)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      ((hG₂4 _).trans ?_) (norm_nonneg _))
    exact div_le_div_of_nonneg_left hD.le hs (by linarith)
  · rcases eq_or_ne (g p) 0 with h0 | h0
    · rw [h0, zero_mul]
    · rw [hκ0 p hp (hr (hgs p h0)), zero_apply, mul_zero]
  · rcases eq_or_ne (ψ p) 0 with h0 | h0
    · rw [h0, zero_mul]
    · rw [hκb p hp (hψs p h0).1, zero_apply, mul_zero]

/-- **The decay of the area** in small balls. -/
theorem exists_forall_measure_ball_le_pow {C : ℝ} (hC : 0 ≤ C) : ∃ θ ∈ Ioo (0 : ℝ) 1,
    ∀ (σ : SymplecticForm 𝓘(ℝ, E) X) (L : Set X) (w : X → V) (u : BareMap L)
      (μ : Measure u.carrier) (r : ℝ) (x : X) (n : ℕ),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w → IsTameMap σ u w C → IsAreaMeasure u σ μ → 0 < r →
    HasPrimitiveNear σ L w C r x →
    μ.real {q | ‖w (u.toFun q) - w x‖ < r / 8 ^ n} ≤ θ ^ n * μ.real univ := by
  obtain ⟨K, hK, hKV⟩ := exists_forall_measure_ball_le E X V hC
  refine ⟨K / (1 + K), ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩,
    fun σ L w u μ r x n hw hu hμ hr hx => ?_⟩
  have := hμ.1
  induction n with
  | zero => simpa using measureReal_mono (subset_univ _)
  | succ n ih =>
    have h1 := hKV σ L w u μ (r / 8 ^ (n + 1)) r x hw hu hμ (by positivity) ?_ hx
    · rw [show 8 * (r / 8 ^ (n + 1)) = r / 8 ^ n by rw [pow_succ]; field_simp] at h1
      have h2 : μ.real {q | ‖w (u.toFun q) - w x‖ < r / 8 ^ (n + 1)} ≤
          K / (1 + K) * μ.real {q | ‖w (u.toFun q) - w x‖ < r / 8 ^ n} := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      refine h2.trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq ?_)
      rw [pow_succ]
      ring
    · rw [pow_succ, mul_div_assoc', div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ 8 ^ n := one_le_pow₀ (by norm_num)
      nlinarith

end BareCurves
