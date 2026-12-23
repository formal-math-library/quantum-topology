import Canon.Lemmas.Braid.GridPosition
import Canon.Lemmas.Analysis.Staircase

/-!
# The rectilinear closed braid of a word: the jogs

During the jog of a strand in a step, the point `(1 / s, tan θ / s)` with `s = scale w NP a θ`
(the inverse scale of the strand) moves from one vertical line to another: its abscissa is
strictly monotone and its ordinate stays between `3 / 4` of the ordinate of the two ends and
this ordinate times the ratio of the two levels.

## Main results

* `Braid.deriv_step_pos`: a smooth step has positive derivative inside its interval.
* `Braid.GridPosition.hasDerivAt_scale_of_mem_jog`: the derivative of the inverse scale of a
  strand during its jog.
* `Braid.GridPosition.jog_inward`, `Braid.GridPosition.jog_outward`: the bounds on the ordinate
  and the strict monotonicity of the inverse scale during a jog.
-/

namespace Braid

/-- A smooth step has a derivative at every point. -/
theorem hasDerivAt_step_deriv (α β θ : ℝ) : HasDerivAt (step α β) (deriv (step α β) θ) θ :=
  ((contDiff_step α β).differentiable (by simp)).differentiableAt.hasDerivAt

/-- The derivative of a smooth step is not negative. -/
theorem deriv_step_nonneg' {α β : ℝ} (hαβ : α < β) (θ : ℝ) : 0 ≤ deriv (step α β) θ :=
  (monotone_step hαβ).deriv_nonneg

/-- A smooth step has positive derivative inside its interval. -/
theorem deriv_step_pos {α β θ : ℝ} (hαβ : α < β) (h1 : α < θ) (h2 : θ < β) :
    0 < deriv (step α β) θ := by
  have hβα : 0 < β - α := sub_pos.2 hαβ
  have hu0 : 0 < (θ - α) / (β - α) := div_pos (sub_pos.2 h1) hβα
  have hu1 : (θ - α) / (β - α) < 1 := (div_lt_one hβα).2 (by linarith)
  have hS : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((θ - α) / (β - α))) ((θ - α) / (β - α)) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have hin : HasDerivAt (fun t : ℝ => (t - α) / (β - α)) (1 / (β - α)) θ :=
    ((hasDerivAt_id θ).sub_const α).div_const (β - α)
  have h : HasDerivAt (step α β)
      (deriv Real.smoothTransition ((θ - α) / (β - α)) * (1 / (β - α))) θ := hS.comp θ hin
  rw [h.deriv]
  exact mul_pos (Real.deriv_smoothTransition_pos hu0 hu1) (one_div_pos.2 hβα)

namespace GridPosition

/-- The tangent of an angle of the first quadrant above `arctan x` is at least `x`. -/
theorem le_tan_of_arctan_le {x φ : ℝ} (h : Real.arctan x ≤ φ) (h2 : φ < Real.pi / 2) :
    x ≤ Real.tan φ := by
  have := Real.strictMonoOn_tan.monotoneOn
    ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩
    ⟨(Real.neg_pi_div_two_lt_arctan x).trans_le h, h2⟩ h
  rwa [Real.tan_arctan] at this

/-- The tangent of an angle below `arctan x` is at most `x`. -/
theorem tan_le_of_le_arctan {x φ : ℝ} (h : φ ≤ Real.arctan x) (h1 : -(Real.pi / 2) < φ) :
    Real.tan φ ≤ x := by
  have := Real.strictMonoOn_tan.monotoneOn
    ⟨h1, h.trans_lt (Real.arctan_lt_pi_div_two x)⟩
    ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩ h
  rwa [Real.tan_arctan] at this

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) {NP : ℕ}

/-- The inverse scale of a strand at the angles of its jog in the step `k`. -/
theorem scale_eq_of_mem_jog (hNP : NP ≤ w.length) {k : ℕ} (hk : k ≤ w.length) (a : Fin n)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (jlo w NP k a) (jhi w NP k a)) :
    scale w NP a θ = invLev w NP k a + (midLev w NP k a - invLev w NP k a) * stepA w NP k a θ +
      (invLev w NP (k + 1) a - midLev w NP k a) * stepB w NP k a θ := by
  refine scale_eq w hNP hk a (fun k' hk' => ?_) (fun k' hkk' hk'' => ?_)
  · have := jhi_lt_jlo_of_lt w hNP hk' hk a a
    linarith [hθ.1]
  · have := jhi_lt_jlo_of_lt w hNP hkk' hk'' a a
    linarith [hθ.2]

/-- The derivative of the inverse scale of a strand during its jog in the step `k`. -/
theorem hasDerivAt_scale_of_mem_jog (hNP : NP ≤ w.length) {k : ℕ} (hk : k ≤ w.length)
    (a : Fin n) {θ : ℝ} (hθ : θ ∈ Set.Ioo (jlo w NP k a) (jhi w NP k a)) :
    HasDerivAt (scale w NP a)
      ((midLev w NP k a - invLev w NP k a) * deriv (stepA w NP k a) θ +
        (invLev w NP (k + 1) a - midLev w NP k a) * deriv (stepB w NP k a) θ) θ := by
  have hA : HasDerivAt (stepA w NP k a) (deriv (stepA w NP k a) θ) θ :=
    hasDerivAt_step_deriv _ _ θ
  have hB : HasDerivAt (stepB w NP k a) (deriv (stepB w NP k a) θ) θ :=
    hasDerivAt_step_deriv _ _ θ
  have h := ((hA.const_mul (midLev w NP k a - invLev w NP k a)).const_add
    (invLev w NP k a)).add (hB.const_mul (invLev w NP (k + 1) a - midLev w NP k a))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
  exact scale_eq_of_mem_jog w hNP hk a ⟨ht.1.le, ht.2.le⟩

/-- The jog of an inward step: the ordinate `tan θ / scale` stays above `3 / 4` of the ordinate
`2 ^ rowExp` of the ends and below it times the ratio of the levels, and the inverse scale
increases strictly. -/
theorem jog_inward (hNP : NP ≤ w.length) {k : ℕ} (hk : k < NP) (a : Fin n) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (jlo w NP k a) (jhi w NP k a)) :
    3 / 4 * (2 : ℝ) ^ rowExp w NP k a ≤ Real.tan θ / scale w NP a θ ∧
      Real.tan θ / scale w NP a θ ≤
        (2 : ℝ) ^ (levExp w NP (k + 1) a - levExp w NP k a) * (2 : ℝ) ^ rowExp w NP k a ∧
      0 < deriv (scale w NP a) θ := by
  have hkw : k ≤ w.length := by omega
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  obtain ⟨m1, m2⟩ := midLev_mem_P w hk a
  have hA0 := invLev_pos w NP k a
  have hsA0 := stepA_nonneg (NP := NP) (k := k) w a θ
  have hsA1 := stepA_le_one (NP := NP) (k := k) w a θ
  have hsB0 := stepB_nonneg (NP := NP) (k := k) w a θ
  have hsB1 := stepB_le_one (NP := NP) (k := k) w a θ
  have hs := scale_eq_of_mem_jog w hNP hkw a ⟨hθ.1.le, hθ.2.le⟩
  have hlo := jlo_of_lt w hk a
  have hhi := jhi_of_lt w hk a
  have hθ2 : θ < Real.pi / 2 := hθ.2.trans (by rw [hhi]; exact Real.arctan_lt_pi_div_two _)
  have hθ1 : -(Real.pi / 2) < θ :=
    (Real.neg_pi_div_two_lt_arctan _).trans (by rw [← hlo]; exact hθ.1)
  have htlo : (2 : ℝ) ^ loExp w NP k a ≤ Real.tan θ :=
    le_tan_of_arctan_le (by rw [← hlo]; exact hθ.1.le) hθ2
  have hthi : Real.tan θ ≤ (2 : ℝ) ^ hiExp w NP k a :=
    tan_le_of_le_arctan (by rw [← hhi]; exact hθ.2.le) hθ1
  have hmid : midLev w NP k a = 4 / 3 * invLev w NP k a := by
    unfold midLev
    rw [if_pos hk]
  have elo : (2 : ℝ) ^ loExp w NP k a = invLev w NP k a * (2 : ℝ) ^ rowExp w NP k a := by
    unfold loExp invLev
    rw [zpow_add₀ h2]
  have ehi : (2 : ℝ) ^ hiExp w NP k a = invLev w NP (k + 1) a * (2 : ℝ) ^ rowExp w NP k a := by
    unfold hiExp invLev
    rw [zpow_add₀ h2]
  have hrow : (0 : ℝ) < (2 : ℝ) ^ rowExp w NP k a := by positivity
  have hsc0 : invLev w NP k a ≤ scale w NP a θ := by
    rw [hs]
    nlinarith
  have hscpos : 0 < scale w NP a θ := hA0.trans_le hsc0
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hscpos]
    rcases le_total θ (jmid w NP k a) with hm | hm
    · have hB : stepB w NP k a θ = 0 := by
        unfold stepB
        rw [if_pos hk]
        exact step_of_le (jmid_lt_jhi w hNP hkw a) hm
      have hsc : scale w NP a θ ≤ 4 / 3 * invLev w NP k a := by
        rw [hs, hB, hmid]
        nlinarith
      calc 3 / 4 * (2 : ℝ) ^ rowExp w NP k a * scale w NP a θ
          ≤ 3 / 4 * (2 : ℝ) ^ rowExp w NP k a * (4 / 3 * invLev w NP k a) :=
            mul_le_mul_of_nonneg_left hsc (by positivity)
        _ = (2 : ℝ) ^ loExp w NP k a := by rw [elo]; ring
        _ ≤ Real.tan θ := htlo
    · have hjm : jmid w NP k a = Real.arctan (3 / 4 * (2 : ℝ) ^ hiExp w NP k a) := by
        unfold jmid
        rw [if_pos hk]
      have htm : 3 / 4 * (2 : ℝ) ^ hiExp w NP k a ≤ Real.tan θ :=
        le_tan_of_arctan_le (by rw [← hjm]; exact hm) hθ2
      have hsc : scale w NP a θ ≤ invLev w NP (k + 1) a := by
        rw [hs]
        nlinarith
      calc 3 / 4 * (2 : ℝ) ^ rowExp w NP k a * scale w NP a θ
          ≤ 3 / 4 * (2 : ℝ) ^ rowExp w NP k a * invLev w NP (k + 1) a :=
            mul_le_mul_of_nonneg_left hsc (by positivity)
        _ = 3 / 4 * (2 : ℝ) ^ hiExp w NP k a := by rw [ehi]; ring
        _ ≤ Real.tan θ := htm
  · rw [div_le_iff₀ hscpos]
    have e : (2 : ℝ) ^ (levExp w NP (k + 1) a - levExp w NP k a) * invLev w NP k a =
        invLev w NP (k + 1) a := by
      unfold invLev
      rw [← zpow_add₀ h2]
      congr 1
      ring
    calc Real.tan θ ≤ (2 : ℝ) ^ hiExp w NP k a := hthi
      _ = (2 : ℝ) ^ (levExp w NP (k + 1) a - levExp w NP k a) * (2 : ℝ) ^ rowExp w NP k a *
          invLev w NP k a := by rw [ehi, ← e]; ring
      _ ≤ (2 : ℝ) ^ (levExp w NP (k + 1) a - levExp w NP k a) * (2 : ℝ) ^ rowExp w NP k a *
          scale w NP a θ := mul_le_mul_of_nonneg_left hsc0 (by positivity)
  · rw [(hasDerivAt_scale_of_mem_jog w hNP hkw a hθ).deriv]
    have hdA : 0 < deriv (stepA w NP k a) θ := by
      unfold stepA
      rw [if_pos hk]
      exact deriv_step_pos (jlo_lt_jhi w hNP hkw a) hθ.1 hθ.2
    have hdB : 0 ≤ deriv (stepB w NP k a) θ := deriv_step_nonneg' (stepB_lt w hNP hkw a) θ
    have h1 : 0 < (midLev w NP k a - invLev w NP k a) * deriv (stepA w NP k a) θ :=
      mul_pos (sub_pos.2 m1) hdA
    have h3 : 0 ≤ (invLev w NP (k + 1) a - midLev w NP k a) * deriv (stepB w NP k a) θ :=
      mul_nonneg (sub_pos.2 m2).le hdB
    linarith

/-- The jog of an outward step: the ordinate `-tan θ / scale` (in the unit of the outward
steps, with the sign changed) stays above `3 / 4` of the ordinate `2 ^ rowExp` of the ends and
below it times the ratio of the levels, and the inverse scale decreases strictly. -/
theorem jog_outward (hNP : NP ≤ w.length) {k : ℕ} (hk : NP ≤ k) (hk' : k ≤ w.length) (a : Fin n)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (jlo w NP k a) (jhi w NP k a)) :
    3 / 4 * (2 : ℝ) ^ rowExp w NP k a ≤ -Real.tan θ / scale w NP a θ ∧
      -Real.tan θ / scale w NP a θ ≤
        (2 : ℝ) ^ (levExp w NP k a - levExp w NP (k + 1) a) * (2 : ℝ) ^ rowExp w NP k a ∧
      deriv (scale w NP a) θ < 0 := by
  have hkN : ¬k < NP := by omega
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  obtain ⟨m1, m2⟩ := midLev_mem_M w hNP hk hk' a
  have hA1 := invLev_pos w NP (k + 1) a
  have hsA0 := stepA_nonneg (NP := NP) (k := k) w a θ
  have hsA1 := stepA_le_one (NP := NP) (k := k) w a θ
  have hsB0 := stepB_nonneg (NP := NP) (k := k) w a θ
  have hsB1 := stepB_le_one (NP := NP) (k := k) w a θ
  have hs := scale_eq_of_mem_jog w hNP hk' a ⟨hθ.1.le, hθ.2.le⟩
  have hlo := jlo_of_le w hk a
  have hhi := jhi_of_le w hk a
  have htan : -Real.tan θ = Real.tan (2 * Real.pi - θ) := by
    have := Real.tan_nat_mul_pi_sub θ 2
    push_cast at this
    rw [this]
  have hφ2 : 2 * Real.pi - θ < Real.pi / 2 := by
    have := Real.arctan_lt_pi_div_two ((2 : ℝ) ^ loExp w NP k a)
    have := hθ.1
    rw [hlo] at this
    linarith
  have hφ1 : -(Real.pi / 2) < 2 * Real.pi - θ := by
    have := Real.neg_pi_div_two_lt_arctan ((2 : ℝ) ^ hiExp w NP k a)
    have := hθ.2
    rw [hhi] at this
    linarith
  have htlo : -Real.tan θ ≤ (2 : ℝ) ^ loExp w NP k a := by
    rw [htan]
    refine tan_le_of_le_arctan ?_ hφ1
    have := hθ.1
    rw [hlo] at this
    linarith
  have hthi : (2 : ℝ) ^ hiExp w NP k a ≤ -Real.tan θ := by
    rw [htan]
    refine le_tan_of_arctan_le ?_ hφ2
    have := hθ.2
    rw [hhi] at this
    linarith
  have hmid : midLev w NP k a = 4 / 3 * invLev w NP (k + 1) a := by
    unfold midLev
    rw [if_neg hkN]
  have elo : (2 : ℝ) ^ loExp w NP k a = invLev w NP k a * (2 : ℝ) ^ rowExp w NP k a := by
    unfold loExp invLev
    rw [zpow_add₀ h2]
  have ehi : (2 : ℝ) ^ hiExp w NP k a = invLev w NP (k + 1) a * (2 : ℝ) ^ rowExp w NP k a := by
    unfold hiExp invLev
    rw [zpow_add₀ h2]
  have hrow : (0 : ℝ) < (2 : ℝ) ^ rowExp w NP k a := by positivity
  have hsc0 : invLev w NP (k + 1) a ≤ scale w NP a θ := by
    rw [hs]
    nlinarith
  have hscpos : 0 < scale w NP a θ := hA1.trans_le hsc0
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hscpos]
    rcases le_total θ (jmid w NP k a) with hm | hm
    · have hjm : jmid w NP k a = 2 * Real.pi - Real.arctan (3 / 4 * (2 : ℝ) ^ loExp w NP k a) := by
        unfold jmid
        rw [if_neg hkN]
      have htm : 3 / 4 * (2 : ℝ) ^ loExp w NP k a ≤ -Real.tan θ := by
        rw [htan]
        refine le_tan_of_arctan_le ?_ hφ2
        rw [hjm] at hm
        linarith
      have hsc : scale w NP a θ ≤ invLev w NP k a := by
        rw [hs]
        nlinarith
      calc 3 / 4 * (2 : ℝ) ^ rowExp w NP k a * scale w NP a θ
          ≤ 3 / 4 * (2 : ℝ) ^ rowExp w NP k a * invLev w NP k a :=
            mul_le_mul_of_nonneg_left hsc (by positivity)
        _ = 3 / 4 * (2 : ℝ) ^ loExp w NP k a := by rw [elo]; ring
        _ ≤ -Real.tan θ := htm
    · have hA : stepA w NP k a θ = 1 := by
        unfold stepA
        rw [if_neg hkN]
        exact step_of_ge (jlo_lt_jmid w NP k a) hm
      have hsc : scale w NP a θ ≤ 4 / 3 * invLev w NP (k + 1) a := by
        rw [hs, hA, hmid]
        nlinarith
      calc 3 / 4 * (2 : ℝ) ^ rowExp w NP k a * scale w NP a θ
          ≤ 3 / 4 * (2 : ℝ) ^ rowExp w NP k a * (4 / 3 * invLev w NP (k + 1) a) :=
            mul_le_mul_of_nonneg_left hsc (by positivity)
        _ = (2 : ℝ) ^ hiExp w NP k a := by rw [ehi]; ring
        _ ≤ -Real.tan θ := hthi
  · rw [div_le_iff₀ hscpos]
    have e : (2 : ℝ) ^ (levExp w NP k a - levExp w NP (k + 1) a) * invLev w NP (k + 1) a =
        invLev w NP k a := by
      unfold invLev
      rw [← zpow_add₀ h2]
      congr 1
      ring
    calc -Real.tan θ ≤ (2 : ℝ) ^ loExp w NP k a := htlo
      _ = (2 : ℝ) ^ (levExp w NP k a - levExp w NP (k + 1) a) * (2 : ℝ) ^ rowExp w NP k a *
          invLev w NP (k + 1) a := by rw [elo, ← e]; ring
      _ ≤ (2 : ℝ) ^ (levExp w NP k a - levExp w NP (k + 1) a) * (2 : ℝ) ^ rowExp w NP k a *
          scale w NP a θ := mul_le_mul_of_nonneg_left hsc0 (by positivity)
  · rw [(hasDerivAt_scale_of_mem_jog w hNP hk' a hθ).deriv]
    have hdA : 0 ≤ deriv (stepA w NP k a) θ := deriv_step_nonneg' (stepA_lt w hNP hk' a) θ
    have hdB : 0 < deriv (stepB w NP k a) θ := by
      unfold stepB
      rw [if_neg hkN]
      exact deriv_step_pos (jlo_lt_jhi w hNP hk' a) hθ.1 hθ.2
    have h1 : (midLev w NP k a - invLev w NP k a) * deriv (stepA w NP k a) θ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_neg.2 m2).le hdA
    have h3 : (invLev w NP (k + 1) a - midLev w NP k a) * deriv (stepB w NP k a) θ < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.2 m1) hdB
    linarith

end GridPosition

end Braid
