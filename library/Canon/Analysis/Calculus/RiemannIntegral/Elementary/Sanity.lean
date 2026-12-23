import Canon.Analysis.Calculus.RiemannIntegral.Elementary
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section

open Filter Set Topology MeasureTheory intervalIntegral

namespace RiemannIntegralElementarySanity

/-- A function continuous on all of `[a, b]` (with `a ≤ b`) is piecewise continuous on `[a, b]`,
with `k = 1` and `f₁ = f`.
Checks: nt-def-piecewise-continuous-function. -/
theorem piecewiseContinuousOn_of_continuousOn {E : Type*} [TopologicalSpace E] {f : ℝ → E}
    {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) : PiecewiseContinuousOn f a b := by
  refine ⟨1, ![a, b], fun _ => f, rfl, rfl, ?_, fun i => ?_⟩
  · exact Fin.monotone_iff_le_succ.2 fun i => by
      rw [Subsingleton.elim i 0]
      simpa using hab
  · rw [Subsingleton.elim i 0]
    exact ⟨by simpa using hf, fun _ _ => rfl⟩

/-- The floor function `t ↦ ⌊t⌋` is piecewise continuous on `[0, 2]` (partition `0, 1, 2`, with
constant pieces `0` and `1`), although it is discontinuous at `1`.
Checks: nt-def-piecewise-continuous-function. -/
theorem piecewiseContinuousOn_floor :
    PiecewiseContinuousOn (fun t : ℝ => (⌊t⌋ : ℝ)) 0 2 := by
  refine ⟨2, fun i => ((i : ℕ) : ℝ), fun i _ => ((i : ℕ) : ℝ), by simp, by simp, ?_,
    fun i => ⟨continuousOn_const, fun t ht => ?_⟩⟩
  · intro i j hij
    exact Nat.cast_le.2 (Fin.le_iff_val_le_val.1 hij)
  · simp only [mem_Ioo, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at ht
    have hfl : ⌊t⌋ = ((i : ℕ) : ℤ) :=
      Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    change (⌊t⌋ : ℝ) = ((i : ℕ) : ℝ)
    rw [hfl, Int.cast_natCast]

/-- `t ↦ t⁻¹` is not piecewise continuous on `[0, 1]`: the piece on the first subinterval
`[0, c]` with `c > 0` would be continuous at `0` but agree with `t⁻¹` on `(0, c)`.
Checks: nt-def-piecewise-continuous-function. -/
theorem not_piecewiseContinuousOn_inv :
    ¬ PiecewiseContinuousOn (fun t : ℝ => t⁻¹) 0 1 := by
  rintro ⟨k, x, g, h0, hk, hx, hg⟩
  obtain ⟨i, hi0, hi1⟩ : ∃ i : Fin k, x i.castSucc ≤ 0 ∧ 0 < x i.succ := by
    by_contra! H
    have hle : ∀ j : Fin (k + 1), x j ≤ 0 := fun j =>
      Fin.induction (motive := fun j => x j ≤ 0) h0.le (fun i hi => H i hi) j
    have h1 := hle (Fin.last k)
    rw [hk] at h1
    norm_num at h1
  have hc : x i.castSucc = 0 := le_antisymm hi0 (by rw [← h0]; exact hx (Fin.zero_le _))
  obtain ⟨hcont, heq⟩ := hg i
  rw [hc] at hcont heq
  have h1 : Tendsto (g i) (𝓝[>] 0) (𝓝 (g i 0)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hi1]
    exact Tendsto.mono_left (hcont 0 ⟨le_rfl, hi1.le⟩) (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have h3 : (fun t : ℝ => t⁻¹) =ᶠ[𝓝[>] 0] g i := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hi1]
    exact eventually_nhdsWithin_of_forall fun t ht => heq ht
  exact not_tendsto_nhds_of_tendsto_atTop (tendsto_inv_nhdsGT_zero.congr' h3) _ h1

/-- No function is piecewise continuous on `[a, b]` when `b < a`: there is no partition
`a = x₀ ≤ ⋯ ≤ xₖ = b`.
Checks: nt-def-piecewise-continuous-function. -/
theorem not_piecewiseContinuousOn_of_lt {E : Type*} [TopologicalSpace E] (f : ℝ → E) {a b : ℝ}
    (h : b < a) : ¬ PiecewiseContinuousOn f a b := by
  rintro ⟨k, x, g, h0, hk, hx, -⟩
  have hab := hx (Fin.zero_le (Fin.last k))
  rw [h0, hk] at hab
  exact absurd hab (not_le.2 h)

/-- `∫_1^∞ (cos t · t - sin t) / t² dt = -sin 1` as an improper integral: the integrand is the
derivative of `sin t / t`, so `∫_1^b = sin b / b - sin 1 → -sin 1`. The integral converges only
conditionally, so the Lebesgue integral over `(1, ∞)` does not exist.
Checks: nt-def-improper-integral. -/
theorem hasImproperIntegral_deriv_sin_div :
    HasImproperIntegral (fun t : ℝ => (Real.cos t * t - Real.sin t * 1) / t ^ 2) 1
      (-Real.sin 1) := by
  have hderiv : ∀ t : ℝ, t ≠ 0 → HasDerivAt (fun s : ℝ => Real.sin s / s)
      ((Real.cos t * t - Real.sin t * 1) / t ^ 2) t :=
    fun t ht => (Real.hasDerivAt_sin t).div (hasDerivAt_id' t) ht
  have hint : ∀ b : ℝ, 1 ≤ b → IntervalIntegrable
      (fun t : ℝ => (Real.cos t * t - Real.sin t * 1) / t ^ 2) volume 1 b := by
    intro b hb
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hb]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
    have : 0 < t := lt_of_lt_of_le one_pos ht.1
    positivity
  have hval : ∀ b : ℝ, 1 ≤ b →
      ∫ t in (1 : ℝ)..b, (Real.cos t * t - Real.sin t * 1) / t ^ 2 =
        Real.sin b / b - Real.sin 1 / 1 := by
    intro b hb
    refine integral_eq_sub_of_hasDerivAt (fun t ht => hderiv t ?_) (hint b hb)
    rw [uIcc_of_le hb] at ht
    exact (lt_of_lt_of_le one_pos ht.1).ne'
  refine ⟨hint, ?_⟩
  have hsin : Tendsto (fun b : ℝ => Real.sin b / b) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop 0] with b hb
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hb, ← one_div]
    gcongr
    exact Real.abs_sin_le_one b
  have hlim := hsin.sub_const (Real.sin 1 / 1)
  rw [zero_sub, div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with b hb
  rw [hval b hb, div_one]

/-- The value of the improper integral of the previous proposition: `improperIntegral` returns
the limit `-sin 1`.
Checks: nt-def-improper-integral. -/
theorem improperIntegral_deriv_sin_div :
    improperIntegral (fun t : ℝ => (Real.cos t * t - Real.sin t * 1) / t ^ 2) 1 =
      -Real.sin 1 := by
  have h := hasImproperIntegral_deriv_sin_div
  have hex : ∃ I, HasImproperIntegral
      (fun t : ℝ => (Real.cos t * t - Real.sin t * 1) / t ^ 2) 1 I := ⟨_, h⟩
  rw [improperIntegral, dif_pos hex]
  exact tendsto_nhds_unique hex.choose_spec.2 h.2

/-- `t ↦ t⁻¹` has no improper integral on `[0, ∞)`, with any value: it is not integrable near
`0`. (Mathlib's junk value `∫ t in 0..b, t⁻¹ = 0` must not make it converge to `0`.)
Checks: nt-def-improper-integral. -/
theorem not_hasImproperIntegral_inv (I : ℝ) :
    ¬ HasImproperIntegral (fun t : ℝ => t⁻¹) 0 I := by
  rintro ⟨h, -⟩
  have h1 := h 1 zero_le_one
  rw [intervalIntegrable_inv_iff] at h1
  norm_num at h1

/-- The divergent improper integral `∫_0^∞ 1 dt` gets the value `0`, as Mathlib does for integrals
that do not exist.
Checks: nt-def-improper-integral. -/
theorem improperIntegral_one : improperIntegral (fun _ : ℝ => (1 : ℝ)) 0 = 0 := by
  rw [improperIntegral, dif_neg]
  rintro ⟨I, -, hI⟩
  simp only [integral_one, sub_zero] at hI
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_id I hI

end RiemannIntegralElementarySanity
