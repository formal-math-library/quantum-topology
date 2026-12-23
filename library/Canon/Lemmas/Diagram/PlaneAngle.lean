/-
The angle under which the round circle and the figure eight are seen from a point of the plane.
-/
import Canon.Lemmas.Diagram.PlaneExamples
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Angles of plane example curves

A continuous angle of a vector which follows a closed curve returns to its value when some ray
misses the vector.  This applies to the round circle seen from outside and to the figure eight
seen from outside its two lobes.  Seen from a point of its left lobe the angle of the figure
eight grows by `2π`.

## Main results

* `Diagram.Example.angle_sub_eq`: along an interval on which a ray is missed, a continuous angle
  changes as the principal argument does.
* `Diagram.Example.angle_eq_of_slit`: when a ray is always missed, the angle has no total change.
* `Diagram.Example.angle_kinkCurve_left`: the change of the angle about a point of the left lobe.
-/

noncomputable section

open Filter Topology Real

namespace Diagram.Example

variable {q : EuclideanSpace ℝ (Fin 2)}

/-- The vector `v` turned counterclockwise by the angle `γ`, as a complex number. -/
def turn (γ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ⟨v 0 * cos γ - v 1 * sin γ, v 0 * sin γ + v 1 * cos γ⟩

/-- Along an interval on which the turned direction avoids the negative axis the angle changes as
the principal argument does. -/
theorem angle_sub_eq {v : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ} {γ a b : ℝ} {S : Set ℝ}
    (hv : Continuous v) (hθc : Continuous θ)
    (hθ : ∀ t, v t = ‖v t‖ • !₂[cos (θ t), sin (θ t)]) (hS : IsPreconnected S)
    (hsl : ∀ t ∈ S, turn γ (v t) ∈ Complex.slitPlane) (ha : a ∈ S) (hb : b ∈ S) :
    θ b - θ a = (turn γ (v b)).arg - (turn γ (v a)).arg := by
  have hr : ∀ t ∈ S, 0 < ‖v t‖ := fun t ht => norm_pos_iff.2 fun e => by
    have := Complex.slitPlane_ne_zero (hsl t ht)
    exact this (by rw [e]; apply Complex.ext <;> simp [turn])
  have hw : ∀ t, turn γ (v t) =
      (‖v t‖ : ℂ) * (Real.Angle.cos (θ t + γ : ℝ) + Real.Angle.sin (θ t + γ : ℝ) * Complex.I) := by
    intro t
    have e0 : v t 0 = ‖v t‖ * cos (θ t) := congrArg (fun u => u 0) (hθ t)
    have e1 : v t 1 = ‖v t‖ * sin (θ t) := congrArg (fun u => u 1) (hθ t)
    apply Complex.ext <;>
      simp [turn, e0, e1, cos_add, sin_add, Real.Angle.cos_coe, Real.Angle.sin_coe,
        -Real.Angle.coe_add, Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> ring
  have key : ∀ t ∈ S, ∃ m : ℤ, θ t + γ - (turn γ (v t)).arg = 2 * π * m := fun t ht => by
    refine Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 ?_
    rw [hw, Complex.arg_mul_cos_add_sin_mul_I_coe_angle (hr t ht)]
  have hc : ContinuousOn (fun t => (θ t + γ - (turn γ (v t)).arg) / (2 * π)) S := by
    refine ((hθc.add continuous_const).continuousOn.sub ?_).div_const _
    refine fun t ht => (ContinuousAt.comp (g := Complex.arg) (f := fun t => turn γ (v t))
      (Complex.continuousAt_arg (hsl t ht)) ?_).continuousWithinAt
    have : (fun t => turn γ (v t)) = fun t => ((v t 0 * cos γ - v t 1 * sin γ : ℝ) : ℂ) +
        ((v t 0 * sin γ + v t 1 * cos γ : ℝ) : ℂ) * Complex.I :=
      funext fun t => by
        apply Complex.ext <;> simp [turn, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    rw [this]
    fun_prop
  have h := isPreconnected_iff_preconnectedSpace.1 hS
  have hcast : ∀ t : S, ∃ m : ℤ, (θ t + γ - (turn γ (v t)).arg) / (2 * π) = m := fun t => by
    obtain ⟨m, hm⟩ := key t t.2
    exact ⟨m, by rw [hm]; field_simp⟩
  choose m hm using hcast
  have hmc : Continuous m := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2
    ((continuousOn_iff_continuous_domRestrict.1 hc).congr fun t => hm t)
  have e := congrArg (fun k : ℤ => (k : ℝ))
    (PreconnectedSpace.constant h hmc (x := ⟨a, ha⟩) (y := ⟨b, hb⟩))
  simp only [← hm] at e
  have : θ a + γ - (turn γ (v a)).arg = θ b + γ - (turn γ (v b)).arg := by
    have h2 : (2 * π : ℝ) ≠ 0 := by positivity
    exact (div_left_inj' h2).1 e
  linarith

/-- If some ray is missed all along, a continuous angle takes equal values at two parameters at
which the vector does. -/
theorem angle_eq_of_slit {v : ℝ → EuclideanSpace ℝ (Fin 2)} {θ : ℝ → ℝ} {γ a b : ℝ}
    (hv : Continuous v) (hθc : Continuous θ)
    (hθ : ∀ t, v t = ‖v t‖ • !₂[cos (θ t), sin (θ t)])
    (hγ : ∀ t, turn γ (v t) ∈ Complex.slitPlane) (hab : v a = v b) : θ b = θ a := by
  have h := angle_sub_eq hv hθc hθ isPreconnected_univ (fun t _ => hγ t) (Set.mem_univ a)
    (Set.mem_univ b)
  rw [hab, sub_self, sub_eq_zero] at h
  exact h

/-- The ray away from a point outside the round circle misses the circle. -/
theorem turn_roundCurve_mem_slitPlane {t u r : ℝ} (hr : 1 < r) :
    turn (π - t) (roundCurve u - r • roundCurve t) ∈ Complex.slitPlane := by
  refine Or.inl ?_
  have := cos_le_one (u - t)
  rw [cos_sub] at this
  have := sin_sq_add_cos_sq t
  simp [turn, roundCurve, cos_pi_sub, sin_pi_sub]
  nlinarith

/-- The function which vanishes on the figure-eight curve, is negative in its two lobes and
positive outside them. -/
def kinkFun (q : EuclideanSpace ℝ (Fin 2)) : ℝ := q 1 ^ 2 - q 0 ^ 2 + (q 0 ^ 2) ^ 2

theorem kinkFun_kinkCurve (t : ℝ) : kinkFun (kinkCurve t) = 0 := by
  have := sin_sq_add_cos_sq t
  simp only [kinkFun, kinkCurve_apply_zero, kinkCurve_apply_one]
  linear_combination (sin t ^ 2) * this

/-- Just left of the figure-eight curve the kink function has the sign of the abscissa. -/
theorem eventually_kinkFun {t : ℝ} :
    (0 < sin t → ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < kinkFun (kinkCurve t + h • !₂[-(deriv kinkCurve t 1), deriv kinkCurve t 0])) ∧
      (sin t < 0 → ∀ᶠ h in 𝓝[>] (0 : ℝ), kinkFun (kinkCurve t + h • !₂[-(deriv kinkCurve t 1), deriv kinkCurve t 0]) < 0) := by
  set s := sin t
  set c := cos t
  set A := s * s - c * c with hA
  let G : ℝ → ℝ := fun h => 2 * s * (c ^ 2 + A ^ 2) + h * (c ^ 2 - A ^ 2 + 6 * s ^ 2 * A ^ 2 +
    h * (4 * s * A ^ 3) + h ^ 2 * A ^ 4)
  have hG : ∀ h, kinkFun (kinkCurve t + h • !₂[-(deriv kinkCurve t 1), deriv kinkCurve t 0]) = h * G h := fun h => by
    have := sin_sq_add_cos_sq t
    have e : kinkCurve t + h • !₂[-(deriv kinkCurve t 1), deriv kinkCurve t 0] =
        kinkCurve t + h • !₂[A, c] := by
      rw [deriv_kinkCurve, kinkVelocity_apply_zero, kinkVelocity_apply_one, neg_sub]
    rw [e]
    simp only [kinkFun, G, PiLp.add_apply, PiLp.smul_apply, kinkCurve_apply_zero,
      kinkCurve_apply_one, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, hA]
    have e' : s * s + c * c = 1 := by linear_combination this
    linear_combination (s ^ 2 + 2 * s * h * A) * e'
  have hpos : 0 < c ^ 2 + A ^ 2 := by
    by_cases hc : c = 0
    · have : s * s = 1 := by nlinarith [sin_sq_add_cos_sq t]
      rw [hA, this, hc]; norm_num
    · have := pow_two_pos_of_ne_zero hc
      positivity
  have hGc : Continuous G := by fun_prop
  have hG0 : G 0 = 2 * s * (c ^ 2 + A ^ 2) := by simp [G]
  constructor <;> intro hs
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hGc.continuousAt.eventually
      (eventually_gt_nhds (show 0 < G 0 by rw [hG0]; positivity)))] with h hh hh'
    rw [hG]
    exact mul_pos hh hh'
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hGc.continuousAt.eventually
      (eventually_lt_nhds (show G 0 < 0 by
        rw [hG0]; exact mul_neg_of_neg_of_pos (by linarith) hpos)))] with h hh hh'
    rw [hG]
    exact mul_neg_of_pos_of_neg hh hh'

/-- Above or below the two lobes a vertical ray misses the figure eight. -/
theorem exists_turn_kinkCurve_mem_slitPlane (hF : 0 < kinkFun q) (h1 : q 1 ≠ 0) :
    ∃ γ, ∀ s, turn γ (kinkCurve s - q) ∈ Complex.slitPlane := by
  rcases h1.lt_or_gt with h1 | h1
  · refine ⟨-(π / 2), fun s => ?_⟩
    by_cases h0 : kinkCurve s 0 = q 0
    · refine Or.inl ?_
      have := kinkFun_kinkCurve s
      simp [turn, kinkFun, h0] at this hF ⊢
      nlinarith
    · exact Or.inr (by simpa [turn, sub_eq_zero] using Ne.symm h0)
  · refine ⟨π / 2, fun s => ?_⟩
    by_cases h0 : kinkCurve s 0 = q 0
    · refine Or.inl ?_
      have := kinkFun_kinkCurve s
      simp [turn, kinkFun, h0] at this hF ⊢
      nlinarith
    · exact Or.inr (by simpa [turn, sub_eq_zero] using h0)

/-- Seen from a point of the left lobe the angle of the figure eight grows by `2π`. -/
theorem angle_kinkCurve_left {θ : ℝ → ℝ} (hθc : Continuous θ)
    (hθ : ∀ t, kinkCurve t - q = ‖kinkCurve t - q‖ • !₂[cos (θ t), sin (θ t)])
    (hF : kinkFun q < 0) (h0 : q 0 < 0) : θ (2 * π) - θ 0 = 2 * π := by
  have hq : q 0 ^ 2 < 1 := by
    by_contra hc
    simp only [kinkFun] at hF
    nlinarith [sq_nonneg (q 1), not_lt.1 hc, sq_nonneg (q 0)]
  set s := arcsin (-q 0)
  have hb : -q 0 < 1 := by nlinarith
  have hsin : sin s = -q 0 := sin_arcsin (by linarith) hb.le
  have hs0 : 0 < s := arcsin_pos.2 (by linarith)
  have hs1 : s < π / 2 := arcsin_lt_pi_div_two.2 hb
  have hcos : 0 < cos s := cos_pos_of_mem_Ioo ⟨by linarith, hs1⟩
  have hmono : ∀ u ∈ Set.Icc s (π - s), -q 0 ≤ sin u := fun u hu => by
    rw [← hsin]
    rcases le_total u (π / 2) with h | h
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hu.1
    · rw [← sin_pi_sub u]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [hu.2])
  have hmono' : ∀ u ∈ Set.Icc (0 : ℝ) s, sin u ≤ -q 0 := fun u hu => by
    rw [← hsin]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos, hu.1]) hs1.le hu.2
  set v : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => kinkCurve t - q
  have hvc : Continuous v := contDiff_kinkCurve.continuous.sub continuous_const
  have hne : ∀ t, v t 0 = 0 → v t 1 ≠ 0 := fun t e0 e1 => by
    have := kinkFun_kinkCurve t
    simp only [v, PiLp.sub_apply, sub_eq_zero] at e0 e1
    simp only [kinkFun, e0, e1] at this hF
    linarith
  have hr : ∀ t, 0 ≤ v t 0 → turn 0 (v t) ∈ Complex.slitPlane := fun t h => by
    rcases h.eq_or_lt with h | h
    · exact Or.inr (by simpa [turn] using hne t h.symm)
    · exact Or.inl (by simpa [turn] using h)
  have hl : ∀ t, v t 0 ≤ 0 → turn π (v t) ∈ Complex.slitPlane := fun t h => by
    rcases h.eq_or_lt with h | h
    · exact Or.inr (by simpa [turn] using hne t h)
    · exact Or.inl (by simpa [turn] using h)
  have htop : v (π + s) 0 = 0 ∧ 0 < v (π + s) 1 := by
    refine ⟨by simp [v, kinkCurve, sin_add, hsin], ?_⟩
    simp only [kinkFun] at hF
    have := sin_sq_add_cos_sq s
    rw [hsin] at this
    simp [v, kinkCurve, sin_add, cos_add, hsin]
    nlinarith [mul_pos (neg_pos.2 h0) hcos]
  have hbot : v (2 * π - s) 0 = 0 ∧ v (2 * π - s) 1 < 0 := by
    refine ⟨by simp [v, kinkCurve, sin_two_pi_sub, hsin], ?_⟩
    simp only [kinkFun] at hF
    have := sin_sq_add_cos_sq s
    rw [hsin] at this
    simp [v, kinkCurve, sin_two_pi_sub, cos_two_pi_sub, hsin]
    nlinarith [mul_pos (neg_pos.2 h0) hcos]
  have e₁ := angle_sub_eq (γ := 0) (a := 0) (b := π + s) (S := Set.Icc 0 (π + s)) hvc hθc hθ
    isPreconnected_Icc (fun u hu => hr u (by
      show 0 ≤ sin u - q 0
      rcases le_total u π with h | h
      · linarith [sin_nonneg_of_nonneg_of_le_pi hu.1 h]
      · have := hmono' (u - π) ⟨by linarith, by linarith [hu.2]⟩
        rw [sin_sub_pi] at this
        linarith))
    ⟨le_rfl, by linarith [pi_pos]⟩ ⟨by linarith [pi_pos], le_rfl⟩
  have e₂ := angle_sub_eq (γ := π) (a := π + s) (b := 2 * π - s)
    (S := Set.Icc (π + s) (2 * π - s)) hvc hθc hθ isPreconnected_Icc (fun u hu => hl u (by
      show sin u - q 0 ≤ 0
      have := hmono (u - π) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [sin_sub_pi] at this
      linarith))
    ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  have e₃ := angle_sub_eq (γ := 0) (a := 2 * π - s) (b := 2 * π)
    (S := Set.Icc (2 * π - s) (2 * π)) hvc hθc hθ isPreconnected_Icc (fun u hu => hr u (by
      show 0 ≤ sin u - q 0
      have := hmono' (2 * π - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [sin_two_pi_sub] at this
      linarith))
    ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  have hup : ∀ (γ : ℝ) (t : ℝ), v t 0 = 0 → sin γ = 0 → 0 < v t 1 * cos γ →
      (turn γ (v t)).arg = π / 2 := fun γ t h h' h'' =>
    Complex.arg_eq_pi_div_two_iff.2 ⟨by simp [turn, h, h'], by simp [turn, h, h'']⟩
  have hdown : ∀ (γ : ℝ) (t : ℝ), v t 0 = 0 → sin γ = 0 → v t 1 * cos γ < 0 →
      (turn γ (v t)).arg = -(π / 2) := fun γ t h h' h'' =>
    Complex.arg_eq_neg_pi_div_two_iff.2 ⟨by simp [turn, h, h'], by simp [turn, h, h'']⟩
  rw [hup 0 _ htop.1 (by simp) (by simpa using htop.2)] at e₁
  rw [hup π _ hbot.1 (by simp) (by simpa using hbot.2),
    hdown π _ htop.1 (by simp) (by simpa using htop.2)] at e₂
  rw [hdown 0 _ hbot.1 (by simp) (by simpa using hbot.2),
    show v (2 * π) = v 0 by simp [v, periodic_kinkCurve.eq]] at e₃
  linarith

end Diagram.Example

end
