/-
A height with the sign of a function that increases where it is small.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Data
import Canon.Lemmas.Sutured.Profile
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# A height with a prescribed sign

If `u` increases along a field where it is small and `G` does not decrease, then a saturated
multiple of `u` plus a small multiple of `G`, cut off where `u` is small, has the sign of `u` and
increases where `G` does and where `u` is small.

## Main results

* `Canon.Sutured.rateAlong_real_comp`, `Canon.Sutured.rateAlong_const`
* `Canon.Sutured.exists_pos_add_mul`
* `Canon.Sutured.exists_signed_height`
-/

noncomputable section

open Set Filter Topology Real
open scoped Manifold ContDiff
open Sutured

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The rate of a constant. -/
theorem rateAlong_const (X : N → EuclideanSpace ℝ (Fin 3)) (c : ℝ) (x : N) :
    rateAlong X (fun _ => c) x = 0 := by
  rw [rateAlong, mfderiv_const]
  rfl

/-- The rate of a composite with a real function. -/
theorem rateAlong_real_comp (X : N → EuclideanSpace ℝ (Fin 3)) {u : N → ℝ} {f : ℝ → ℝ} {x : N}
    (hf : DifferentiableAt ℝ f (u x)) (hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u x) :
    rateAlong X (fun y => f (u y)) x = deriv f (u x) * rateAlong X u x := by
  rw [rateAlong_comp X hf hu]
  show (fderiv ℝ f (u x) : ℝ →L[ℝ] ℝ) (rateAlong X u x) = _
  rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]

/-- On a compact set, a continuous function positive at the zeros of a non-negative one becomes
positive when a large multiple of that one is added. -/
theorem exists_pos_add_mul {α : Type*} [TopologicalSpace α] {K : Set α} (hK : IsCompact K)
    {p q : α → ℝ} (hp : ContinuousOn p K) (hq : ContinuousOn q K) (hq0 : ∀ x ∈ K, 0 ≤ q x)
    (h : ∀ x ∈ K, q x = 0 → 0 < p x) : ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ K, 0 < p x + L * q x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, by simp⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn (f := fun x => max (q x) (p x)) hne
    (continuous_max.comp_continuousOn (hq.prodMk hp))
  have hm : 0 < max (q x₀) (p x₀) := by
    rcases (hq0 x₀ hx₀).lt_or_eq with h0 | h0
    · exact lt_max_of_lt_left h0
    · exact lt_max_of_lt_right (h x₀ hx₀ h0.symm)
  obtain ⟨M, hM⟩ := hK.bddAbove_image hp.abs
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (mem_image_of_mem _ hx₀))
  refine ⟨(M + 1) / max (q x₀) (p x₀), by positivity, fun x hx => ?_⟩
  have hL : 0 ≤ (M + 1) / max (q x₀) (p x₀) * q x := mul_nonneg (by positivity) (hq0 x hx)
  rcases lt_or_ge 0 (p x) with hpx | hpx
  · linarith
  · have h1 : max (q x₀) (p x₀) ≤ q x := by
      have h2 : max (q x₀) (p x₀) ≤ max (q x) (p x) := isMinOn_iff.1 hmin x hx
      rcases le_max_iff.1 h2 with h3 | h3
      · exact h3
      · linarith
    have h4 : M + 1 ≤ (M + 1) / max (q x₀) (p x₀) * q x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm]
      exact mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith [(abs_le.1 (hM (mem_image_of_mem _ hx))).1]

/-- Zero for `|t| ≤ 1/3`, one for `1/2 ≤ |t|`. -/
private def awayWeight (t : ℝ) : ℝ := smoothTransition (9 * t ^ 2 - 1)

private theorem contDiff_awayWeight : ContDiff ℝ ∞ awayWeight :=
  smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const)

private theorem deriv_awayWeight_eq_zero {t : ℝ} (h : 1 / 2 ≤ |t|) : deriv awayWeight t = 0 := by
  refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => ?_)
  have : awayWeight t = 1 := smoothTransition.one_of_one_le (by nlinarith [sq_abs t])
  rw [this]
  exact smoothTransition.le_one _

/-- From a function `u` that increases along `W` where it is small and one `G` that does not
decrease, a height with the sign of `u` that increases where `u` is small and where `G` does. -/
theorem exists_signed_height [IsManifold (𝓡 3) ∞ N] {K : Set N} (hK : IsCompact K)
    {W : N → EuclideanSpace ℝ (Fin 3)} {u G : N → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G) {w : ℝ} (hw : 0 < w)
    (hinc : ∀ x ∈ K, |u x| ≤ w → 0 < rateAlong W u x) (hmono : ∀ x ∈ K, 0 ≤ rateAlong W G x) :
    ∃ f : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ x ∈ K,
      ((0 < f x ↔ 0 < u x) ∧ (f x = 0 ↔ u x = 0)) ∧ 0 ≤ rateAlong W f x ∧
        (|u x| ≤ w / 2 ∨ 0 < rateAlong W G x → 0 < rateAlong W f x) := by
  have hdc : Continuous (deriv Profile.rise) :=
    Profile.contDiff_rise.continuous_deriv (by simp)
  have hzc : Continuous (deriv awayWeight) := contDiff_awayWeight.continuous_deriv (by simp)
  have hI : (Icc (-(1 / 2)) (1 / 2 : ℝ)).Nonempty := nonempty_Icc.2 (by norm_num)
  obtain ⟨t₁, ht₁, hc₁⟩ := isCompact_Icc.exists_isMinOn hI hdc.continuousOn
  obtain ⟨t₂, -, hc₂⟩ := isCompact_Icc.exists_isMaxOn hI hzc.abs.continuousOn
  have hd1 : 0 < deriv Profile.rise t₁ :=
    Profile.deriv_rise_pos (by linarith [ht₁.1]) (by linarith [ht₁.2])
  obtain ⟨M, hM⟩ := hK.bddAbove_image hG.continuous.abs.continuousOn
  set M' := max M 0 + 1 with hM'
  have hM'0 : 0 < M' := by positivity
  have hrise : ∀ t : ℝ, 0 < t → 0 < Profile.rise t := fun t ht => by
    have h1 : StrictMonoOn Profile.rise (Icc (-1) 1) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
      Profile.contDiff_rise.continuous.continuousOn (fun z hz => by
        rw [interior_Icc] at hz
        exact Profile.deriv_rise_pos hz.1 hz.2)
    rcases le_or_gt t 1 with ht1 | ht1
    · have := h1 (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by simp) ⟨by linarith, ht1⟩ ht
      rwa [Profile.rise_zero] at this
    · rw [Profile.rise_of_ge ht1.le]; exact one_pos
  have hfall : ∀ t : ℝ, t < 0 → Profile.rise t < 0 := fun t ht => by
    have h1 : StrictMonoOn Profile.rise (Icc (-1) 1) := strictMonoOn_of_deriv_pos (convex_Icc _ _)
      Profile.contDiff_rise.continuous.continuousOn (fun z hz => by
        rw [interior_Icc] at hz
        exact Profile.deriv_rise_pos hz.1 hz.2)
    rcases le_or_gt (-1) t with ht1 | ht1
    · have := h1 ⟨ht1, by linarith⟩ (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by simp) ht
      rwa [Profile.rise_zero] at this
    · rw [Profile.rise_of_le ht1.le]; norm_num
  set σ := min (Profile.rise (1 / 3)) (-Profile.rise (-(1 / 3))) with hσ
  have hσ0 : 0 < σ := lt_min (hrise _ (by norm_num)) (neg_pos.2 (hfall _ (by norm_num)))
  set ν := min (σ / (2 * M')) (deriv Profile.rise t₁ / (2 * (|deriv awayWeight t₂| + 1) * M'))
    with hν
  have hν0 : 0 < ν := lt_min (by positivity) (by positivity)
  have hνσ : ν * (2 * M') ≤ σ := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
  have hνd : ν * (2 * (|deriv awayWeight t₂| + 1) * M') ≤ deriv Profile.rise t₁ :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  set f : N → ℝ := fun y => Profile.rise (u y / w) + ν * (G y * awayWeight (u y / w)) with hf
  have ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => u y / w :=
    (contDiff_id.div_const w).contMDiff.comp hu
  have hfs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f :=
    (Profile.contDiff_rise.contMDiff.comp ht).add
      (contMDiff_const.mul (hG.mul (contDiff_awayWeight.contMDiff.comp ht)))
  refine ⟨f, hfs, fun x hx => ?_⟩
  have hGx : |G x| ≤ M' := by
    have := hM (mem_image_of_mem _ hx)
    linarith [le_max_left M 0]
  set t := u x / w with htdef
  have hu1 := hu.mdifferentiable (by simp) x
  have ht1 := ht.mdifferentiable (by simp) x
  have hG1 := hG.mdifferentiable (by simp) x
  have hzt : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => awayWeight (u y / w)) x :=
    (contDiff_awayWeight.contMDiff.comp ht).mdifferentiable (by simp) x
  have hdt : rateAlong W (fun y => u y / w) x = rateAlong W u x / w := by
    rw [rateAlong_real_comp W (f := fun z => z / w) (by fun_prop) hu1]
    simp [div_eq_inv_mul]
  have hrate : rateAlong W f x =
      (deriv Profile.rise t + ν * (G x * deriv awayWeight t)) * (rateAlong W u x / w) +
        ν * (awayWeight t * rateAlong W G x) := by
    rw [hf, rateAlong_add W (u := fun y => Profile.rise (u y / w))
      (v := fun y => ν * (G y * awayWeight (u y / w)))
      ((Profile.contDiff_rise.contMDiff.comp ht).mdifferentiable (by simp) x)
      (mdifferentiableAt_const.mul (hG1.mul hzt)),
      rateAlong_mul W (v := fun y => G y * awayWeight (u y / w)) mdifferentiableAt_const
        (hG1.mul hzt), rateAlong_mul W hG1 hzt, rateAlong_const,
      rateAlong_real_comp W (f := Profile.rise)
        ((Profile.contDiff_rise.differentiable (by simp)) _) ht1,
      rateAlong_real_comp W (f := awayWeight)
        ((contDiff_awayWeight.differentiable (by simp)) _) ht1, hdt]
    ring
  have hZ0 : 0 ≤ awayWeight t := smoothTransition.nonneg _
  have hZ1 : awayWeight t ≤ 1 := smoothTransition.le_one _
  have hZG : 0 ≤ ν * (awayWeight t * rateAlong W G x) :=
    mul_nonneg hν0.le (mul_nonneg hZ0 (hmono x hx))
  have hnoise : |ν * (G x * awayWeight t)| ≤ σ / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hν0, abs_of_nonneg hZ0]
    have : |G x| * awayWeight t ≤ M' :=
      (mul_le_of_le_one_right (abs_nonneg _) hZ1).trans hGx
    nlinarith [mul_le_mul_of_nonneg_left this hν0.le]
  have hsign : (0 < u x → 0 < f x) ∧ (u x < 0 → f x < 0) ∧ (u x = 0 → f x = 0) := by
    have hzero : |t| ≤ 1 / 3 → awayWeight t = 0 := fun h =>
      smoothTransition.zero_of_nonpos (by nlinarith [sq_abs t, abs_nonneg t])
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have ht0 : 0 < t := div_pos h hw
      show 0 < Profile.rise t + ν * (G x * awayWeight t)
      rcases le_or_gt |t| (1 / 3) with h3 | h3
      · rw [hzero h3]; simpa using hrise t ht0
      · rw [abs_of_pos ht0] at h3
        linarith [Profile.monotone_rise h3.le, (abs_le.1 hnoise).1,
          min_le_left (Profile.rise (1 / 3)) (-Profile.rise (-(1 / 3)))]
    · have ht0 : t < 0 := div_neg_of_neg_of_pos h hw
      show Profile.rise t + ν * (G x * awayWeight t) < 0
      rcases le_or_gt |t| (1 / 3) with h3 | h3
      · rw [hzero h3]; simpa using hfall t ht0
      · rw [abs_of_neg ht0] at h3
        linarith [Profile.monotone_rise (show t ≤ -(1 / 3) by linarith), (abs_le.1 hnoise).2,
          min_le_right (Profile.rise (1 / 3)) (-Profile.rise (-(1 / 3)))]
    · have ht0 : t = 0 := by rw [htdef, h, zero_div]
      show Profile.rise t + ν * (G x * awayWeight t) = 0
      rw [hzero (by rw [ht0, abs_zero]; norm_num), ht0, Profile.rise_zero]
      simp
  obtain ⟨hp, hn, hz⟩ := hsign
  have hmain : 0 ≤ rateAlong W f x ∧
      (|u x| ≤ w / 2 ∨ 0 < rateAlong W G x → 0 < rateAlong W f x) := by
    rw [hrate]
    rcases le_or_gt |t| (1 / 2) with h2 | h2
    · have huw : |u x| ≤ w := by
        rw [htdef, abs_div, abs_of_pos hw, div_le_iff₀ hw] at h2
        linarith
      have hd : deriv Profile.rise t₁ ≤ deriv Profile.rise t := hc₁ (abs_le.1 h2)
      have hz2 : |deriv awayWeight t| ≤ |deriv awayWeight t₂| := hc₂ (abs_le.1 h2)
      have hn2 : |ν * (G x * deriv awayWeight t)| ≤ deriv Profile.rise t₁ / 2 := by
        rw [abs_mul, abs_mul, abs_of_pos hν0]
        nlinarith [mul_le_mul hGx (hz2.trans (le_add_of_nonneg_right zero_le_one))
          (abs_nonneg _) hM'0.le]
      have : 0 < (deriv Profile.rise t + ν * (G x * deriv awayWeight t)) *
          (rateAlong W u x / w) :=
        mul_pos (by linarith [(abs_le.1 hn2).1]) (div_pos (hinc x hx huw) hw)
      exact ⟨by linarith, fun _ => by linarith⟩
    · have hZ : awayWeight t = 1 :=
        smoothTransition.one_of_one_le (by nlinarith [sq_abs t])
      rw [deriv_awayWeight_eq_zero h2.le, hZ]
      have h0 : 0 ≤ (deriv Profile.rise t + ν * (G x * 0)) * (rateAlong W u x / w) := by
        rw [mul_zero, mul_zero, add_zero]
        rcases le_or_gt |u x| w with huw | huw
        · exact mul_nonneg (Profile.deriv_rise_nonneg t) (div_pos (hinc x hx huw) hw).le
        · have h1 : 1 < |t| := by rwa [htdef, abs_div, abs_of_pos hw, one_lt_div hw]
          have : deriv Profile.rise t = 0 := by
            rcases lt_abs.1 h1 with h1 | h1
            · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => ?_)
              rw [Profile.rise_of_ge h1.le]
              exact (abs_le.1 (Profile.abs_rise_le y)).2
            · refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => ?_)
              rw [Profile.rise_of_le (by linarith)]
              exact (abs_le.1 (Profile.abs_rise_le y)).1
          rw [this, zero_mul]
      refine ⟨by nlinarith [mul_nonneg hν0.le (hmono x hx)], fun hh => ?_⟩
      rcases hh with hh | hh
      · rw [htdef, abs_div, abs_of_pos hw, lt_div_iff₀ hw] at h2
        linarith
      · nlinarith [mul_pos hν0 hh]
  refine ⟨⟨?_, ?_⟩, hmain⟩
  · refine ⟨fun hf0 => ?_, hp⟩
    rcases lt_trichotomy (u x) 0 with h | h | h
    · linarith [hn h]
    · linarith [hz h]
    · exact h
  · refine ⟨fun hf0 => ?_, hz⟩
    rcases lt_trichotomy (u x) 0 with h | h | h
    · linarith [hn h]
    · exact h
    · linarith [hp h]

end Canon.Sutured
