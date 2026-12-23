/-
Curves run through with another speed.
-/
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Changes of speed

A curve whose velocity is a positive multiple of a field becomes an integral curve of the field
after a change of the parameter, if the multiple is bounded away from zero.

## Main results

* `FarFloer.Sutured.TautFlow.exists_reparam`
* `FarFloer.Sutured.TautFlow.exists_reparam_Iic`
* `FarFloer.Sutured.TautFlow.exists_reparam_Icc`
-/

noncomputable section

open Set Filter Function
open scoped Manifold Topology

namespace FarFloer.Sutured.TautFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {A : Type*} [TopologicalSpace A] [ChartedSpace H A]
  {X : ∀ x : A, TangentSpace I x} {c : ℝ → A} {ρ : ℝ → ℝ}

/-- A positive speed bounded away from zero is that of a change of the parameter. -/
theorem exists_timeIso (hρ : Continuous ρ) {δ : ℝ} (hδ : 0 < δ) (hle : ∀ t, δ ≤ ρ t) :
    ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧ ∀ s, HasDerivAt τ (ρ (τ s))⁻¹ s := by
  set S : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, ρ u
  have hS : ∀ t, HasDerivAt S (ρ t) t := fun t =>
    (hρ.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hmono : StrictMono S := strictMono_of_hasDerivAt_pos hS fun t => hδ.trans_le (hle t)
  have hlow : Monotone fun t => S t - δ * t :=
    monotone_of_hasDerivAt_nonneg (fun t => (hS t).sub ((hasDerivAt_id t).const_mul δ))
      fun t => by simpa using hle t
  have hS0 : S 0 = 0 := intervalIntegral.integral_same
  have hcont : Continuous S := continuous_iff_continuousAt.2 fun t => (hS t).continuousAt
  have htop : Tendsto S atTop atTop :=
    tendsto_atTop_mono' atTop (by
      filter_upwards [eventually_ge_atTop 0] with t ht
      have := hlow ht
      simp only [hS0, mul_zero, sub_zero, id_eq] at this ⊢
      linarith) (tendsto_id.const_mul_atTop hδ)
  have hbot : Tendsto S atBot atBot :=
    tendsto_atBot_mono' atBot (by
      filter_upwards [eventually_le_atBot 0] with t ht
      have := hlow ht
      simp only [hS0, mul_zero, sub_zero, id_eq] at this ⊢
      linarith) (tendsto_id.const_mul_atBot hδ)
  set e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective S hmono (hcont.surjective htop hbot)
  refine ⟨e.symm, e.injective (by rw [e.apply_symm_apply]; exact hS0.symm), fun s => ?_⟩
  exact (show HasDerivAt e (ρ (e.symm s)) (e.symm s) from hS _).of_local_left_inverse
    e.symm.continuous.continuousAt (hδ.trans_le (hle _)).ne'
    (Eventually.of_forall fun y => e.apply_symm_apply y)

/-- A curve whose velocity is a multiple of a field is an integral curve after a change of the
parameter. -/
theorem exists_reparam (hρ : Continuous ρ) {δ : ℝ} (hδ : 0 < δ) (hle : ∀ t, δ ≤ ρ t) {S : Set ℝ}
    (hc : ∀ t ∈ S, HasMFDerivWithinAt 𝓘(ℝ, ℝ) I c S t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (ρ t • X (c t)))) :
    ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧ IsMIntegralCurveOn (c ∘ τ) X (τ ⁻¹' S) := by
  obtain ⟨τ, hτ0, hτ⟩ := exists_timeIso hρ hδ hle
  refine ⟨τ, hτ0, fun s hs => ?_⟩
  refine ((hc (τ s) hs).comp s (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2
    (hτ s).hasFDerivAt.hasFDerivWithinAt) subset_rfl).congr_mfderiv ?_
  have hne := (hδ.trans_le (hle (τ s))).ne'
  change ((1 : ℝ →L[ℝ] ℝ).smulRight (ρ (τ s) • (show E from X (c (τ s))))).comp
    ((1 : ℝ →L[ℝ] ℝ).smulRight (ρ (τ s))⁻¹) = (1 : ℝ →L[ℝ] ℝ).smulRight (show E from X (c (τ s)))
  ext
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, one_smul]
  exact (inv_smul_smul₀ hne (show E from X (c (τ s)))).trans (one_smul ℝ _).symm

/-- A curve on the past with a positive speed that is one far back. -/
theorem exists_reparam_Iic (hρ : ContinuousOn ρ (Iic 0)) (hpos : ∀ t ≤ 0, 0 < ρ t)
    (h1 : ∀ᶠ t in atBot, ρ t = 1)
    (hc : ∀ t ≤ (0 : ℝ), HasMFDerivWithinAt 𝓘(ℝ, ℝ) I c (Iic 0) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (ρ t • X (c t)))) :
    ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧ IsMIntegralCurveOn (c ∘ τ) X (Iic 0) := by
  obtain ⟨T, hT⟩ := eventually_atBot.1 h1
  set ρ' : ℝ → ℝ := fun t => ρ (min t 0)
  have hρ' : Continuous ρ' :=
    hρ.comp_continuous (continuous_id.min continuous_const) fun t => min_le_right t 0
  obtain ⟨m, hm, hmin⟩ : ∃ m > 0, ∀ t ∈ Icc (min T 0) 0, m ≤ ρ' t := by
    obtain ⟨r, hr, hr'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (min_le_right T 0))
      hρ'.continuousOn
    exact ⟨ρ' r, hpos _ (min_le_right r 0), fun t ht => hr' ht⟩
  have hle : ∀ t, min m 1 ≤ ρ' t := fun t => by
    rcases le_or_gt (min T 0) t with h | h
    · refine (min_le_left m 1).trans ?_
      rcases le_or_gt t 0 with h0 | h0
      · exact hmin t ⟨h, h0⟩
      · exact (hmin 0 ⟨min_le_right T 0, le_rfl⟩).trans_eq (by simp [ρ', min_eq_right h0.le])
    · have h0 : t ≤ 0 := h.le.trans (min_le_right T 0)
      exact (min_le_right m 1).trans_eq
        (by simp [ρ', min_eq_left h0, hT t (h.le.trans (min_le_left T 0))])
  obtain ⟨τ, hτ0, hτ⟩ := exists_reparam (S := Iic (0 : ℝ)) (X := X) (c := c) hρ'
    (lt_min hm one_pos) hle fun t ht => by
      rw [show ρ' t = ρ t from congrArg ρ (min_eq_left (mem_Iic.1 ht))]
      exact hc t ht
  refine ⟨τ, hτ0, ?_⟩
  rwa [τ.preimage_Iic, show τ.symm 0 = 0 from τ.injective (by simp [hτ0])] at hτ

/-- A segment with a positive speed. -/
theorem exists_reparam_Icc {a b : ℝ} (hab : a ≤ b) (hρ : ContinuousOn ρ (Icc a b))
    (hpos : ∀ t ∈ Icc a b, 0 < ρ t)
    (hc : ∀ t ∈ Icc a b, HasMFDerivWithinAt 𝓘(ℝ, ℝ) I c (Icc a b) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (ρ t • X (c t)))) :
    ∃ τ : ℝ ≃o ℝ, IsMIntegralCurveOn (c ∘ τ) X (Icc (τ.symm a) (τ.symm b)) := by
  set ρ' : ℝ → ℝ := IccExtend hab ((Icc a b).domRestrict ρ)
  have hρ' : ∀ t ∈ Icc a b, ρ' t = ρ t := fun t ht => IccExtend_of_mem hab _ ht
  obtain ⟨r, hr, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hρ
  obtain ⟨τ, -, hτ⟩ := exists_reparam (X := X) (c := c) (hρ.domRestrict.Icc_extend' (h := hab))
    (hpos r hr) (fun t => hmin (projIcc a b hab t).2)
    fun t ht => by
      rw [show IccExtend hab ((Icc a b).domRestrict ρ) t = ρ t from hρ' t ht]; exact hc t ht
  refine ⟨τ, hτ.mono fun s hs => ?_⟩
  exact ⟨by simpa using τ.monotone hs.1, by simpa using τ.monotone hs.2⟩

end FarFloer.Sutured.TautFlow

end
