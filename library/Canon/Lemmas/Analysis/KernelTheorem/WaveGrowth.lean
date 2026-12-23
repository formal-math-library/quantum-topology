/-
The derivatives of waves grow at most polynomially in their index.
-/
import Canon.Lemmas.Analysis.KernelTheorem.Waves
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# The growth of waves

The derivative of a wave is the other wave of its index times a linear map, so that the derivatives
grow at most polynomially in the index, also in smooth coordinates.

## Main results

* `KernelTheorem.norm_iteratedFDeriv_wave_le`: the derivatives of a wave.

* `KernelTheorem.exists_norm_iteratedFDerivWithin_wave_le`: the derivatives of order `r` of a wave
  in smooth coordinates times a smooth map are bounded on a compact set by a multiple of the
  `r`-th power of the weight of the index.
-/

open Set EllipticTorus
open scoped ContDiff Topology

noncomputable section

namespace KernelTheorem

variable {ι : Type*} [Fintype ι]

/-- The derivatives of a wave. -/
theorem norm_iteratedFDeriv_wave_le (r : ℕ) (l : (ι → ℤ) × Bool) (x : ι → ℝ) :
    ‖iteratedFDeriv ℝ r (wave l) x‖ ≤ (2 * Real.pi * weight l.1) ^ r := by
  obtain ⟨k, b⟩ := l
  have hw := (weight_pos k).le
  let M : (ι → ℝ) →L[ℝ] ℝ := ∑ i, (k i : ℝ) • ContinuousLinearMap.proj i
  have hMv : ∀ v, M v = ∑ i, (k i : ℝ) * v i := fun v => by simp [M]
  have hM : ‖M‖ ≤ weight k := M.opNorm_le_bound hw fun v => by
    rw [hMv, Real.norm_eq_abs]
    calc |∑ i, (k i : ℝ) * v i| ≤ ∑ i, |(k i : ℝ)| * ‖v‖ := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) (abs_nonneg _))
      _ ≤ weight k * ‖v‖ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (by rw [weight]; linarith) (norm_nonneg v)
  have hd : ∀ b, fderiv ℝ (wave (k, b)) = (ContinuousLinearMap.toSpanSingleton ℝ
      ((bif b then -(2 * Real.pi) else 2 * Real.pi) • M)) ∘ wave (k, !b) := fun b => by
    funext x
    refine ContinuousLinearMap.ext fun v => ?_
    have h := fderiv_character_apply k x v
    have hc := (contDiff_character k (k := 1)).differentiable one_ne_zero x
    have hs : (∑ i, (k i : ℂ) * (v i : ℂ)) = ((M v : ℝ) : ℂ) := by
      rw [hMv]; push_cast; rfl
    rw [hs] at h
    rcases b with _ | _
    · have h1 : fderiv ℝ (wave (k, false)) x v = (fderiv ℝ (character k) x v).im :=
        DFunLike.congr_fun (Complex.imCLM.hasFDerivAt.comp x hc.hasFDerivAt).fderiv v
      rw [h1, h]
      simp [wave]
      ring
    · have h1 : fderiv ℝ (wave (k, true)) x v = (fderiv ℝ (character k) x v).re :=
        DFunLike.congr_fun (Complex.reCLM.hasFDerivAt.comp x hc.hasFDerivAt).fderiv v
      rw [h1, h]
      simp [wave]
      ring
  induction r generalizing b with
  | zero => simpa using abs_wave_le (k, b) x
  | succ r ih =>
    rw [← norm_iteratedFDeriv_fderiv, hd]
    refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _
      (contDiff_wave (k, !b) (r := r)).contDiffAt le_rfl).trans ?_
    rw [pow_succ, mul_comm]
    refine mul_le_mul (ih _) ?_ (norm_nonneg _) (by positivity)
    rw [ContinuousLinearMap.norm_toSpanSingleton, norm_smul]
    refine mul_le_mul (le_of_eq ?_) hM (norm_nonneg _) (by positivity)
    cases b <;> simp [abs_of_pos Real.pi_pos]

/-- The derivatives of a smooth map up to some order have a common bound on a compact set. -/
theorem exists_bound_iteratedFDerivWithin {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {O K : Set E} (hO : IsOpen O) (hK : IsCompact K)
    (hKO : K ⊆ O) {g : E → V} (hg : ContDiffOn ℝ ∞ g O) (r : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ i ≤ r, ∀ y ∈ K, ‖iteratedFDerivWithin ℝ i g O y‖ ≤ B := by
  choose B hB using fun i : ℕ => hK.exists_bound_of_continuousOn
    ((hg.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top)
      hO.uniqueDiffOn).mono hKO)
  refine ⟨1 + ∑ i ∈ Finset.range (r + 1), |B i|,
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _), fun i hi y hy => ?_⟩
  have h1 := Finset.single_le_sum (f := fun i => |B i|) (fun i _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  linarith [hB i y hy, le_abs_self (B i)]

/-- **The growth of waves** in smooth coordinates, times a smooth map. -/
theorem exists_norm_iteratedFDerivWithin_wave_le {E V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {O K : Set E} (hO : IsOpen O)
    (hK : IsCompact K) (hKO : K ⊆ O) {j : E → ι → ℝ} (hj : ContDiffOn ℝ ∞ j O) {θ : E → V}
    (hθ : ContDiffOn ℝ ∞ θ O) (r : ℕ) : ∃ C, ∀ l : (ι → ℤ) × Bool, ∀ y ∈ K,
      ‖iteratedFDerivWithin ℝ r (fun y => wave l (j y) • θ y) O y‖ ≤ C * weight l.1 ^ r := by
  have hu : UniqueDiffOn ℝ O := hO.uniqueDiffOn
  obtain ⟨D, hD1, hD⟩ := exists_bound_iteratedFDerivWithin hO hK hKO hj r
  obtain ⟨B, hB1, hB⟩ := exists_bound_iteratedFDerivWithin hO hK hKO hθ r
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  refine ⟨∑ i ∈ Finset.range (r + 1),
    (r.choose i : ℝ) * (i.factorial * (2 * Real.pi) ^ r * D ^ r) * B, fun l y hy => ?_⟩
  have hw := one_le_weight l.1
  have h1 : 1 ≤ 2 * Real.pi * weight l.1 := one_le_mul_of_one_le_of_one_le hpi hw
  refine (norm_iteratedFDerivWithin_smul_le (N := ∞) (f := fun y => wave l (j y))
    ((contDiff_wave l).comp_contDiffOn hj) hθ hu (hKO hy) (by exact_mod_cast le_top)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hir : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hc : ‖iteratedFDerivWithin ℝ i (fun y => wave l (j y)) O y‖ ≤
      i.factorial * (2 * Real.pi * weight l.1) ^ r * D ^ i := by
    refine norm_iteratedFDerivWithin_comp_le (g := wave l) (t := univ) (N := ∞)
      (contDiff_wave l).contDiffOn hj (by exact_mod_cast le_top) uniqueDiffOn_univ hu
      (mapsTo_univ _ _) (hKO hy) (fun a ha => ?_) fun a ha har => ?_
    · rw [iteratedFDerivWithin_univ]
      exact (norm_iteratedFDeriv_wave_le a l _).trans (pow_le_pow_right₀ h1 (ha.trans hir))
    · exact (hD a (har.trans hir) y hy).trans (le_self_pow₀ hD1 (Nat.one_le_iff_ne_zero.1 ha))
  calc (r.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fun y => wave l (j y)) O y‖ *
        ‖iteratedFDerivWithin ℝ (r - i) θ O y‖
      ≤ (r.choose i : ℝ) * (i.factorial * (2 * Real.pi * weight l.1) ^ r * D ^ r) * B := by
        gcongr
        · exact hc.trans (by gcongr)
        · exact hB _ (Nat.sub_le _ _) y hy
    _ = _ := by rw [mul_pow]; ring

end KernelTheorem
