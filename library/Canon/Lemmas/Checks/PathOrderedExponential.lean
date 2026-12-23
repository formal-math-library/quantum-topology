/-
The holonomy of a connection along a path as a path ordered exponential.
-/
import Canon.Gauge.HolonomyRepresentation
import Canon.Lemmas.FurtherTheory.BoundaryValues.Transport
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The path ordered exponential

Gukov (*Three-dimensional quantum gravity, Chern–Simons theory, and the A-polynomial*, (A.12))
writes the holonomy of a connection `A` along a path as `P exp ∫ A`.  This is the series of the
integrals of `A (s₁) A (s₂) ⋯ A (sₙ)` over the times `0 ≤ s₁ ≤ s₂ ≤ ⋯ ≤ sₙ ≤ 1`, the earliest time
on the left.  The library defines the holonomy by the differential equation of this series.

## Main statement

* `Checks.PathOrderedExponential.hasHolonomyAlong_iff_hasSum`
-/

open MeasureTheory Set
open scoped Manifold ContDiff

noncomputable section

namespace Checks.PathOrderedExponential

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The integral of the products `a (s₁) ⋯ a (sₙ)` over the times `0 ≤ s₁ ≤ ⋯ ≤ sₙ ≤ t`. -/
def orderedIntegral (a : ℝ → 𝔸) : ℕ → ℝ → 𝔸
  | 0, _ => 1
  | n + 1, t => ∫ s in (0 : ℝ)..t, orderedIntegral a n s * a s

/-- The integrals up to a time `t` in `[0, 1]` depend on the coefficient on `[0, 1]` only. -/
theorem orderedIntegral_congr {a c : ℝ → 𝔸} (h : EqOn a c (Icc 0 1)) (n : ℕ) :
    EqOn (orderedIntegral a n) (orderedIntegral c n) (Icc 0 1) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro t ht
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
    simp only [ih hs', h hs']

variable [CompleteSpace 𝔸] {a : ℝ → 𝔸} {K : ℝ}

/-- The integrals of a continuous coefficient are differentiable. -/
theorem continuous_and_hasDerivAt (ha : Continuous a) (n : ℕ) :
    Continuous (orderedIntegral a n) ∧ ∀ t, HasDerivAt (orderedIntegral a (n + 1))
      (orderedIntegral a n t * a t) t := by
  have key : ∀ n, Continuous (orderedIntegral a n) → ∀ t, HasDerivAt (orderedIntegral a (n + 1))
      (orderedIntegral a n t * a t) t := fun n hn t =>
    intervalIntegral.integral_hasDerivAt_right ((hn.mul ha).intervalIntegrable _ _)
      ((hn.mul ha).stronglyMeasurableAtFilter _ _) (hn.mul ha).continuousAt
  induction n with
  | zero => exact ⟨continuous_const, key 0 continuous_const⟩
  | succ n ih =>
    have h : Continuous (orderedIntegral a (n + 1)) :=
      continuous_iff_continuousAt.2 fun t => (ih.2 t).continuousAt
    exact ⟨h, key _ h⟩

/-- The integrals decrease like the terms of the exponential series. -/
theorem norm_orderedIntegral_le (ha : Continuous a) (hK : ∀ t, ‖a t‖ ≤ K) (n : ℕ) (t : ℝ) :
    ‖orderedIntegral a n t‖ ≤ ‖(1 : 𝔸)‖ * ((K * |t|) ^ n / n.factorial) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  induction n generalizing t with
  | zero => simp [orderedIntegral]
  | succ n ih =>
    have hc : Continuous fun s => orderedIntegral a n s * a s :=
      (continuous_and_hasDerivAt ha n).1.mul ha
    calc ‖orderedIntegral a (n + 1) t‖
        ≤ ∫ s in uIoc 0 t, ‖orderedIntegral a n s * a s‖ :=
          intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ s in uIoc 0 t, ‖(1 : 𝔸)‖ * (K ^ (n + 1) / n.factorial) * |s - 0| ^ n := by
          refine setIntegral_mono_on (hc.norm.integrableOn_uIoc) (Continuous.integrableOn_uIoc
            (by fun_prop)) measurableSet_uIoc fun s _ => ?_
          refine (norm_mul_le _ _).trans ((mul_le_mul (ih s) (hK s) (norm_nonneg _)
            (by positivity)).trans_eq ?_)
          rw [sub_zero, mul_pow, pow_succ]
          ring
      _ = _ := by
          rw [integral_const_mul, integral_pow_abs_sub_uIoc, sub_zero, mul_pow, Nat.factorial_succ]
          push_cast
          field_simp

/-- The series converges, and its sum solves `k' = k a` near `[0, 1]`. -/
theorem summable_and_hasDerivAt (ha : Continuous a) (hK : ∀ t, ‖a t‖ ≤ K) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (Summable fun n => orderedIntegral a n t) ∧ HasDerivAt
      (fun s => ∑' n, orderedIntegral a n s) ((∑' n, orderedIntegral a n t) * a t) t := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hu : Summable fun n : ℕ => ‖(1 : 𝔸)‖ * ((K * 2) ^ n / n.factorial) :=
    (Real.summable_pow_div_factorial _).mul_left _
  have hb : ∀ n, ∀ s ∈ Ioo (-2 : ℝ) 2,
      ‖orderedIntegral a n s‖ ≤ ‖(1 : 𝔸)‖ * ((K * 2) ^ n / n.factorial) := fun n s hs => by
    refine (norm_orderedIntegral_le ha hK n s).trans ?_
    have : |s| ≤ 2 := (abs_lt.2 hs).le
    gcongr
  have hs : ∀ s ∈ Ioo (-2 : ℝ) 2, Summable fun n => orderedIntegral a n s := fun s hs =>
    .of_norm_bounded hu fun n => hb n s hs
  have ht' : t ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨hs t ht', ?_⟩
  have h := hasDerivAt_tsum_of_isPreconnected (hu.mul_right K) isOpen_Ioo isPreconnected_Ioo
    (fun n s _ => (continuous_and_hasDerivAt ha n).2 s)
    (fun n s hs => (norm_mul_le _ _).trans (mul_le_mul (hb n s hs) (hK s) (norm_nonneg _)
      (by positivity))) ht' ((summable_nat_add_iff 1).2 (hs t ht')) ht'
  rw [(hs t ht').tsum_mul_right] at h
  refine ((h.const_add 1).congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_Ioo.mem_nhds ht'] with s hs'
  exact (hs s hs').tsum_eq_zero_add

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {G : Submonoid 𝔸}

/-- **The holonomy is `P exp ∫ A`.** Along every smooth path the holonomy of a connection is the sum
of the series of the integrals of `A (s₁) ⋯ A (sₙ)` over the times `0 ≤ s₁ ≤ ⋯ ≤ sₙ ≤ 1`. -/
theorem hasHolonomyAlong_iff_hasSum (A : Gauge.Connection I M G) {Γ : ℝ → M}
    (hΓ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ Γ (Icc 0 1)) (g : 𝔸) :
    A.HasHolonomyAlong Γ g ↔ HasSum (fun n => orderedIntegral
      (fun t => A (Γ t) ![mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) t (1 : ℝ)]) n 1) g := by
  set c : ℝ → 𝔸 := fun t => A (Γ t) ![mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) t (1 : ℝ)] with hc
  have hcc : ContinuousOn c (Icc 0 1) :=
    FurtherTheory.BoundaryValues.continuousOn_apply_velocity A.smooth' hΓ
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hcc
  set a : ℝ → 𝔸 := IccExtend zero_le_one ((Icc (0 : ℝ) 1).domRestrict c) with ha
  have hac : Continuous a := hcc.domRestrict.Icc_extend'
  have haK : ∀ t, ‖a t‖ ≤ K := fun t => hK _ (projIcc 0 1 zero_le_one t).2
  have hca : EqOn c a (Icc 0 1) := fun t ht =>
    (IccExtend_of_mem zero_le_one ((Icc (0 : ℝ) 1).domRestrict c) ht).symm
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set k : ℝ → 𝔸 := fun t => ∑' n, orderedIntegral a n t with hk
  have hs : HasSum (fun n => orderedIntegral c n 1) (k 1) := by
    simp only [orderedIntegral_congr hca _ h1]
    exact (summable_and_hasDerivAt hac haK h1).1.hasSum
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt k (k t * c t) (Icc 0 1) t := fun t ht =>
    hca ht ▸ (summable_and_hasDerivAt hac haK ht).2.hasDerivWithinAt
  have hk0 : k 0 = 1 := by
    have h : ∀ n, n ≠ 0 → orderedIntegral a n 0 = 0 := fun n hn => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      exact intervalIntegral.integral_same
    exact tsum_eq_single 0 h
  have hA : A.HasHolonomyAlong Γ (k 1) := ⟨hΓ, k, hk0, hd, fun l hl0 hl =>
    Manifold.eqOn_Icc_of_hasDerivWithinAt_mul_right hK hl hd (hl0.trans hk0.symm), rfl⟩
  exact ⟨fun h => hA.unique h ▸ hs, fun h => h.unique hs ▸ hA⟩

end Checks.PathOrderedExponential
