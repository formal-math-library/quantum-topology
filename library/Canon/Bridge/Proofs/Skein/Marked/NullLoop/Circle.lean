/-
Periodic continuation of smooth curves and discs from free null homotopies of loops.
-/
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Periodic continuations and discs spanned by loops

A curve on an interval longer than `T` which repeats itself after the time `T` continues to a
periodic curve, smooth when the curve is.  A free homotopy of a loop to a constant is a map of
the disc with the loop on the circle, and a map of a square gives such a homotopy for its rim.

## Main results

* `Skein.MarkedBridge.NullLoop.periodicExt`: the periodic continuation.
* `Skein.MarkedBridge.NullLoop.exists_disc_of_homotopy`: the disc of a null homotopy.
-/

noncomputable section

open Set Filter Real
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge.NullLoop

variable {M : Type*}

/-- The periodic continuation of a curve from the interval `[c, c + T)`. -/
def periodicExt (G : ℝ → M) {T : ℝ} (hT : 0 < T) (c : ℝ) (u : ℝ) : M :=
  G (toIcoMod hT c u)

/-- The continuation is periodic. -/
theorem periodic_periodicExt (G : ℝ → M) {T : ℝ} (hT : 0 < T) (c : ℝ) :
    Function.Periodic (periodicExt G hT c) T := fun u => by
  simp [periodicExt]

/-- On `[c, c + T]` the continuation is the curve, when the curve takes the same value at the two
ends. -/
theorem periodicExt_eq (G : ℝ → M) {T : ℝ} (hT : 0 < T) {c : ℝ} (he : G (c + T) = G c) {u : ℝ}
    (hu : u ∈ Icc c (c + T)) : periodicExt G hT c u = G u := by
  unfold periodicExt
  rcases hu.2.eq_or_lt with h | h
  · rw [h, he, toIcoMod_add_right, toIcoMod_apply_left]
  · rw [(toIcoMod_eq_self hT).2 ⟨hu.1, h⟩]

/-- Near every time the continuation is a shift of the curve. -/
theorem exists_periodicExt_eventuallyEq (G : ℝ → M) {T : ℝ} (hT : 0 < T) {c δ : ℝ} (hδ : 0 < δ)
    (hδT : δ < T) (he : ∀ v ∈ Ioo (c - δ) (c + δ), G (v + T) = G v) (u : ℝ) :
    ∃ n : ℤ, u - n * T ∈ Ico c (c + T) ∧
      periodicExt G hT c =ᶠ[𝓝 u] fun v => G (v - n * T) := by
  set n := toIcoDiv hT c u
  have hmem : u - n * T ∈ Ico c (c + T) := by
    rw [show (n : ℝ) * T = n • T from (zsmul_eq_mul T n).symm]
    exact toIcoMod_mem_Ico hT c u
  refine ⟨n, hmem, ?_⟩
  filter_upwards [(isOpen_Ioo.preimage (continuous_id.sub continuous_const)).mem_nhds
    (show u ∈ (fun v : ℝ => v - n * T) ⁻¹' Ioo (c - δ) (c + T + δ) from
      ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)] with v hv
  set x := v - n * T
  have hxv : periodicExt G hT c v = periodicExt G hT c x :=
    ((periodic_periodicExt G hT c).sub_int_mul_eq n).symm
  obtain ⟨hx1, hx2⟩ : c - δ < x ∧ x < c + T + δ := hv
  rw [hxv]
  rcases lt_or_ge x c with h1 | h1
  · rw [← periodic_periodicExt G hT c x, periodicExt,
      (toIcoMod_eq_self hT).2 ⟨by linarith, by linarith⟩, he x ⟨hx1, by linarith⟩]
  rcases lt_or_ge x (c + T) with h2 | h2
  · rw [periodicExt, (toIcoMod_eq_self hT).2 ⟨h1, h2⟩]
  · rw [← (periodic_periodicExt G hT c).sub_eq x, periodicExt,
      (toIcoMod_eq_self hT).2 ⟨by linarith, by linarith⟩,
      ← he (x - T) ⟨by linarith, by linarith⟩, sub_add_cancel]

section Smooth

variable [TopologicalSpace M] {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- The continuation of a smooth curve is smooth. -/
theorem contMDiff_periodicExt {G : ℝ → M} {T : ℝ} (hT : 0 < T) {c δ : ℝ} (hδ : 0 < δ)
    (hδT : δ < T) (he : ∀ v ∈ Ioo (c - δ) (c + δ), G (v + T) = G v)
    (hG : ContMDiffOn 𝓘(ℝ) I ∞ G (Ioo (c - δ) (c + T + δ))) :
    ContMDiff 𝓘(ℝ) I ∞ (periodicExt G hT c) := by
  intro u
  obtain ⟨n, hn, hev⟩ := exists_periodicExt_eventuallyEq G hT hδ hδT he u
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  exact (hG.contMDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [hn.1], by linarith [hn.2]⟩)).comp u
    (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt

/-- The continuation of an immersed curve is immersed. -/
theorem injective_mfderiv_periodicExt {G : ℝ → M} {T : ℝ} (hT : 0 < T) {c δ : ℝ} (hδ : 0 < δ)
    (hδT : δ < T) (he : ∀ v ∈ Ioo (c - δ) (c + δ), G (v + T) = G v)
    (hG : ContMDiffOn 𝓘(ℝ) I ∞ G (Ioo (c - δ) (c + T + δ)))
    (hi : ∀ v ∈ Ico c (c + T), Function.Injective (mfderiv 𝓘(ℝ) I G v)) (u : ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ) I (periodicExt G hT c) u) := by
  obtain ⟨n, hn, hev⟩ := exists_periodicExt_eventuallyEq G hT hδ hδT he u
  have hs : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun v : ℝ => v - n * T) u (ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id u).sub_const (n * T : ℝ)).hasMFDerivAt
  have hd := ((hG.contMDiffAt (x := u - n * T) (isOpen_Ioo.mem_nhds
    ⟨by linarith [hn.1], by linarith [hn.2]⟩)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h := (HasMFDerivAt.comp (f := fun v : ℝ => v - n * T) u hd hs).congr_of_eventuallyEq hev
  rw [h.mfderiv]
  intro x y hxy
  exact hi _ hn hxy

end Smooth

variable [TopologicalSpace M]

/-- The point of the disc at the depth `s` over the time `t`. -/
def discPoint (p : ℝ × ℝ) : ℂ :=
  (1 - p.1 : ℝ) * Complex.exp ((2 * π * p.2 : ℝ) * Complex.I)

/-- A free null homotopy of a loop on `[0, 1]` is a map of the disc that is the loop on the circle
and takes its values among those of the homotopy. -/
theorem exists_disc_of_homotopy {H : ℝ × ℝ → M} (hc : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1))
    (hper : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = H (s, 1))
    (hconst : ∀ t ∈ Icc (0 : ℝ) 1, H (1, t) = H (1, 0)) :
    ∃ G : ℂ → M, ContinuousOn G (Metric.closedBall 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, G (discPoint (s, t)) = H (s, t)) ∧
      ∀ z : ℂ, ∃ t ∈ Icc (0 : ℝ) 1, G z = H (1 - ‖z‖, t) := by
  have h2π : (2 * π) ≠ 0 := by positivity
  have hfr : ∀ r : ℝ, Int.fract r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨Int.fract_nonneg r, (Int.fract_lt_one r).le⟩
  set G : ℂ → M := fun z => H (1 - ‖z‖, Int.fract (z.arg / (2 * π))) with hG
  have hGd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, G (discPoint (s, t)) = H (s, t) := by
    intro s hs t ht
    have hn : ‖discPoint (s, t)‖ = 1 - s := by
      rw [discPoint, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        norm_of_nonneg (by linarith [hs.2])]
    rcases hs.2.eq_or_lt with rfl | hs1
    · simp only [hG, hn]
      rw [show (1 : ℝ) - (1 - 1) = 1 by ring, hconst _ (hfr _), hconst t ht]
    simp only [hG, hn, sub_sub_cancel]
    have ha : (discPoint (s, t)).arg = toIocMod two_pi_pos (-π) (2 * π * t) := by
      rw [discPoint, Complex.arg_real_mul _ (by linarith : (0 : ℝ) < 1 - s),
        Complex.arg_exp_mul_I]
    rw [ha, toIocMod, zsmul_eq_mul, sub_div, mul_div_cancel_left₀ t h2π,
      mul_div_cancel_right₀ _ h2π, Int.fract_sub_intCast]
    rcases ht.2.eq_or_lt with rfl | ht1
    · rw [Int.fract_one, hper s hs]
    · rw [Int.fract_eq_self.2 ⟨ht.1, ht1⟩]
  refine ⟨G, ?_, hGd, fun z => ⟨_, hfr _, rfl⟩⟩
  -- continuity is tested on the square, whose image the disc is
  set Φ : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 → Metric.closedBall (0 : ℂ) 1 := fun p =>
    ⟨discPoint p.1, by
      rw [mem_closedBall_zero_iff, discPoint, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, norm_of_nonneg (by linarith [p.2.1.2])]
      linarith [p.2.1.1]⟩
  have hΦ : Continuous Φ := by
    refine Continuous.subtype_mk ?_ _
    unfold discPoint
    fun_prop
  have : CompactSpace (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have hsurj : Function.Surjective Φ := by
    rintro ⟨z, hz⟩
    rw [mem_closedBall_zero_iff] at hz
    refine ⟨⟨(1 - ‖z‖, Int.fract (z.arg / (2 * π))), ⟨by linarith, by linarith [norm_nonneg z]⟩,
      Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, Subtype.ext ?_⟩
    show discPoint _ = z
    simp only [discPoint, sub_sub_cancel]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    congr 1
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-⌊z.arg / (2 * π)⌋, ?_⟩
    rw [Int.fract, mul_sub, mul_div_cancel₀ _ h2π]
    push_cast
    ring
  rw [continuousOn_iff_continuous_domRestrict,
    (hΦ.isClosedMap.isQuotientMap hΦ hsurj).continuous_iff]
  have heq : (Metric.closedBall (0 : ℂ) 1).domRestrict G ∘ Φ = fun p => H p.1 := by
    funext p
    exact hGd _ p.2.1 _ p.2.2
  rw [heq]
  exact hc.domRestrict

end Skein.MarkedBridge.NullLoop
