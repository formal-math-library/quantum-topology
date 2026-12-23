/-
The index of a loop of symmetric maps in a turning frame.
-/
import Canon.Lemmas.FloerApplications.Taubes.LineField
import Canon.Lemmas.FloerApplications.Taubes.Surface.LoopIndex

/-!
# Loops in turning frames

In a frame that turns `k` times all vectors make `k` turns less, so the index of a loop becomes
smaller by `2k`.  It does not depend on the point where the loop starts, since the least and the
greatest turns depend continuously on it and are never an integer.

## Main results

* `FarFloer.Taubes.HasLoopIndex.comp_add`: the loop with another starting point.
* `FarFloer.Taubes.hasLoopIndex_turnedLoop`: the loop in a turning frame.
-/

open Complex EmbeddedContact.Ends Manifold3 Set
open scoped ComplexConjugate ContDiff RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes

variable {S : ℝ → ℂ →L[ℝ] ℂ} {n : ℤ}

theorem turnedLoop_apply (k : ℤ) (S : ℝ → ℂ →L[ℝ] ℂ) (t : ℝ) (z : ℂ) : turnedLoop k S t z =
    exp (-(2 * Real.pi * k * t * I)) * S t (exp (2 * Real.pi * k * t * I) * z) -
      (2 * Real.pi * k : ℝ) * z := by
  simp [turnedLoop]

theorem isSymmetricLoop_comp_add (hS : IsSymmetricLoop S) (θ : ℝ) :
    IsSymmetricLoop fun t => S (t + θ) := by
  refine ⟨hS.contDiff.comp (contDiff_id.add contDiff_const), fun t => ?_, fun t =>
    hS.inner_apply _⟩
  rw [add_right_comm, hS.periodic]

/-- Symmetric loops are symmetric in turning frames. -/
theorem isSymmetricLoop_turnedLoop (hS : IsSymmetricLoop S) (k : ℤ) :
    IsSymmetricLoop (turnedLoop k S) := by
  refine ⟨?_, fun t => ?_, fun t v w => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun t : ℝ => (2 * Real.pi * k * t * I : ℂ) :=
      (contDiff_const.mul ofRealCLM.contDiff).mul contDiff_const
    exact (h1.neg.cexp.smul (hS.contDiff.clm_comp (h1.cexp.smul contDiff_const))).sub
      contDiff_const
  · have h1 : 2 * Real.pi * k * (t + 1 : ℝ) * I =
        2 * Real.pi * k * t * I + k * (2 * Real.pi * I) := by
      push_cast
      ring
    have h2 : exp (2 * Real.pi * k * (t + 1 : ℝ) * I) = exp (2 * Real.pi * k * t * I) := by
      rw [h1, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
    ext1 z
    rw [turnedLoop_apply, turnedLoop_apply, exp_neg, h2, hS.periodic, exp_neg]
  · have h1 : conj (exp (2 * Real.pi * k * t * I)) = exp (-(2 * Real.pi * k * t * I)) := by
      rw [← exp_conj]
      simp [map_ofNat]
    have h2 := congrArg (· - ((2 * Real.pi * k : ℝ) * w * conj v).re) (hS.inner_apply t
      (exp (2 * Real.pi * k * t * I) * v) (exp (2 * Real.pi * k * t * I) * w))
    simp only [Complex.inner, map_mul (starRingEnd ℂ), ← sub_re] at h2
    simp only [Complex.inner, turnedLoop_apply, ← h1, map_sub (starRingEnd ℂ),
      map_mul (starRingEnd ℂ), conj_conj, conj_ofReal]
    convert h2 using 2 <;> ring

theorem IsNondegeneratePotential.comp_add (hS : IsNondegeneratePotential S) (θ : ℝ) :
    IsNondegeneratePotential fun t => S (t + θ) := fun ξ hξ hp he => by
  have h := hS (fun t => ξ (t - θ)) (fun t => (hξ _).comp t (by fun_prop)) (fun t => by
    simpa only [add_sub_right_comm] using hp (t - θ)) fun t => by
      rw [deriv_comp_sub_const]
      simpa using he (t - θ)
  funext t
  simpa using congrFun h (t + θ)

/-- The index of a loop does not depend on the point where it starts. -/
theorem HasLoopIndex.comp_add (hS : HasLoopIndex S n) (θ : ℝ) :
    HasLoopIndex (fun t => S (t + θ)) n := by
  have h1 (u : ℝ) : IsSymmetricLoop fun t => S (t + u * θ) := isSymmetricLoop_comp_add hS.1 _
  have h2 (u : ℝ) : IsNondegeneratePotential fun t => S (t + u * θ) := hS.2.1.comp_add _
  choose Φ h0 hΦ using fun u => exists_linearFlow (h1 u).contDiff.continuous
  have hc : Continuous fun q : ℝ × ℝ => S (q.2 + q.1 * θ) :=
    hS.1.contDiff.continuous.comp (by fun_prop)
  have h3 (u : ℝ) := (isNondegeneratePotential_iff_turns (h1 u) (h0 u) (hΦ u)).1 (h2 u)
  have h4 := AxisCrossings.floor_eq_of_forall_ne_intCast zero_le_one
    (continuous_minTurns h1 hc h0 hΦ).continuousOn fun u _ k => (h3 u k).1
  have h5 := AxisCrossings.floor_eq_of_forall_ne_intCast (f := fun u => -maxTurns (Φ u))
    zero_le_one (continuous_maxTurns h1 hc h0 hΦ).neg.continuousOn fun u _ k h =>
      (h3 u (-k)).2 (by rw [Int.cast_neg, ← h, neg_neg])
  rw [Int.floor_neg, Int.floor_neg, neg_inj] at h5
  have h6 := (hasLoopIndex_iff (h1 0) (h0 0) (hΦ 0) (n := n)).1 (by simpa using hS)
  have h7 := (hasLoopIndex_iff (h1 1) (h0 1) (hΦ 1)).2 ⟨h3 1, h4 ▸ h5 ▸ h6.2⟩
  simpa using h7

/-- **The index of a loop in a turning frame.** -/
theorem hasLoopIndex_turnedLoop (hS : HasLoopIndex S n) (k : ℤ) (θ : ℝ) :
    HasLoopIndex (turnedLoop k fun t => S (t + θ)) (n - 2 * k) := by
  replace hS := hS.comp_add θ
  generalize (fun t => S (t + θ)) = S at hS
  have hT := isSymmetricLoop_turnedLoop hS.1 k
  obtain ⟨-, hn, Φ, h0, hΦ, h1⟩ := id hS
  let Ψ (t : ℝ) : ℂ →L[ℝ] ℂ := exp ((2 * Real.pi * (-k : ℝ) * t / 1 : ℝ) * I) • Φ t
  have hΨ0 : Ψ 0 = ContinuousLinearMap.id ℝ ℂ := by simp [Ψ, h0]
  have hΨ (t : ℝ) : HasDerivAt Ψ (I • (turnedLoop k S t).comp (Ψ t)) t := by
    have h2 : HasDerivAt (fun t : ℝ => ((2 * Real.pi * (-k : ℝ) * t / 1 : ℝ) : ℂ) * I)
        (-(2 * Real.pi * k * I)) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi * (-k : ℝ))).ofReal_comp.mul_const I
    refine (h2.cexp.smul (hΦ t)).congr_deriv (ContinuousLinearMap.ext fun z => ?_)
    have h3 : ((2 * Real.pi * (-k : ℝ) * t / 1 : ℝ) : ℂ) * I = -(2 * Real.pi * k * t * I) := by
      push_cast
      ring
    have h4 : exp (2 * Real.pi * k * t * I) * (exp (-(2 * Real.pi * k * t * I)) * Φ t z) =
        Φ t z := by
      rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, turnedLoop_apply, Ψ, h3,
      smul_eq_mul, h4]
    push_cast
    ring
  have hturns {v : ℂ} (hv : v ≠ 0) : turns Ψ 1 v = turns Φ 1 v - k :=
    turns_exp_mul one_pos (fun t _ => (hΦ t).continuousAt.continuousWithinAt) (fun t _ h =>
      hv (injective_flow hS.1 h0 hΦ t (h.trans (map_zero _).symm))) (-k)
  have hmin : minTurns Ψ = minTurns Φ - k := by
    obtain ⟨v, hv, h2⟩ := exists_turns_eq_minTurns hS.1 h0 hΦ
    obtain ⟨w, hw, h3⟩ := exists_turns_eq_minTurns hT hΨ0 hΨ
    refine le_antisymm ?_ ?_
    · exact (turns_mem_Icc hT hΨ0 hΨ hv).1.trans_eq ((hturns hv).trans (by rw [h2]))
    · rw [← h3, hturns hw]
      exact sub_le_sub_right (turns_mem_Icc hS.1 h0 hΦ hw).1 _
  have hmax : maxTurns Ψ = maxTurns Φ - k := by
    obtain ⟨v, hv, h2⟩ := exists_turns_eq_maxTurns hS.1 h0 hΦ
    obtain ⟨w, hw, h3⟩ := exists_turns_eq_maxTurns hT hΨ0 hΨ
    refine le_antisymm ?_ ?_
    · rw [← h3, hturns hw]
      exact sub_le_sub_right (turns_mem_Icc hS.1 h0 hΦ hw).2 _
    · exact (((hturns hv).trans (by rw [h2])).symm.trans_le (turns_mem_Icc hT hΨ0 hΨ hv).2)
  obtain ⟨h2, h3⟩ := (hasLoopIndex_iff hS.1 h0 hΦ).1 hS
  refine (hasLoopIndex_iff hT hΨ0 hΨ).2 ⟨fun j => ?_, ?_⟩
  · rw [hmin, hmax, ne_eq, ne_eq, sub_eq_iff_eq_add, sub_eq_iff_eq_add]
    exact_mod_cast h2 (j + k)
  · rw [hmin, hmax, Int.floor_sub_intCast, Int.ceil_sub_intCast, ← h3]
    ring

end FarFloer.Taubes
