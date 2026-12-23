import Canon.Bridge.Proofs.Knot.TwoBridgeRibbon.Arc
import Canon.Lemmas.Knot.AmbientEquivalence
import Canon.Lemmas.Knot.RibbonDisc.Turned

/-!
# The ribbon knot of a symmetric union

The arc of a braid word and an order of its strands is the profile of a symmetric knot.  Its time
is the parameter of the knot times a constant, and near its ends it is a half of a sine.  Turned
in its two minima and seen with the height upwards it is a ribbon knot, whose two halves are given
at each time by the height, the place and the angle.

## Main definitions

* `Canon.TwoBridgeRibbon.halfPoint`: the point of one half of the turned knot at a time.

## Main results

* `Canon.TwoBridgeRibbon.exists_ribbonKnot`: the turned knot is ribbon.
-/

noncomputable section

open Real Set Filter
open scoped Topology ContDiff Manifold

namespace Canon.TwoBridgeRibbon

open BraidWord SurgeryDiagram
open _root_.Knot (IsRibbonKnot exists_isRibbonKnot_turned)
open _root_.Knot.RibbonSpun (turnedCurve offPlane IsArcInjective IsWindowed IsSeparated)

variable {w : BraidWord 6} {j : Fin 6 → Fin 6} {b₁ b₃ : Bool} {t a : ℝ}

/-- The point of the half `ε = ± 1` of the turned knot at a time: the place, then the height, then
the depth. -/
def halfPoint (w : BraidWord 6) (j : Fin 6 → Fin 6) (b₁ b₃ : Bool) (ε t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[(place w j t).1, ε * (cos (turning w b₁ b₃ t) * height (depthLength w) t),
    (place w j t).2 - ε * (sin (turning w b₁ b₃ t) * height (depthLength w) t)]

/-- The time of the cosine of a parameter. -/
def arcTime (w : BraidWord 6) (a : ℝ) : ℝ := timeRate (depthLength w) * arccos a

/-- The profile of the arc. -/
def profile (w : BraidWord 6) (j : Fin 6 → Fin 6) (a : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[if |a| < 1 then height (depthLength w) (arcTime w a) / √(1 - a ^ 2) else
      timeRate (depthLength w),
    (place w j (arcTime w a)).1, -(place w j (arcTime w a)).2]

/-- The time of the arc is on it. -/
theorem arcTime_mem (w : BraidWord 6) (a : ℝ) :
    arcTime w a ∈ Icc 0 (totalTime (depthLength w)) := by
  have hc := timeRate_pos (depthLength_nonneg w)
  refine ⟨mul_nonneg hc.le (arccos_nonneg a), ?_⟩
  calc arcTime w a ≤ timeRate (depthLength w) * π := mul_le_mul_of_nonneg_left (arccos_le_pi a) hc.le
    _ = totalTime (depthLength w) := by rw [timeRate, div_mul_cancel₀ _ pi_ne_zero]

/-- The time is inside the arc for a cosine inside the interval. -/
theorem arcTime_mem_Ioo (ha : a ∈ Ioo (-1 : ℝ) 1) :
    arcTime w a ∈ Ioo 0 (totalTime (depthLength w)) := by
  have hc := timeRate_pos (depthLength_nonneg w)
  refine ⟨mul_pos hc (arccos_pos.2 ha.2), ?_⟩
  calc arcTime w a < timeRate (depthLength w) * π :=
        mul_lt_mul_of_pos_left (arccos_lt_pi.2 ha.1) hc
    _ = totalTime (depthLength w) := by rw [timeRate, div_mul_cancel₀ _ pi_ne_zero]

/-- Near a cosine of absolute value at least one the time is within a half of an end. -/
theorem eventually_arcTime_ends (w : BraidWord 6) :
    (∀ a, 1 ≤ a → ∀ᶠ b in 𝓝 a, arcTime w b < 1 / 2) ∧
      ∀ a, a ≤ -1 → ∀ᶠ b in 𝓝 a, totalTime (depthLength w) - 1 / 2 < arcTime w b := by
  have hcont : Continuous (arcTime w) := continuous_const.mul continuous_arccos
  refine ⟨fun a ha => hcont.continuousAt.eventually (Iio_mem_nhds ?_), fun a ha =>
    hcont.continuousAt.eventually (Ioi_mem_nhds ?_)⟩
  · rw [arcTime, arccos_eq_zero.2 ha]
    norm_num
  · rw [arcTime, arccos_of_le_neg_one ha, timeRate, div_mul_cancel₀ _ pi_ne_zero]
    linarith

/-- The profile near a cosine of absolute value at least one: a constant. -/
theorem profile_eventually_const (ho : IsPathOrder w j) (ha : 1 ≤ |a|) :
    ∃ x : ℝ, ∀ᶠ b in 𝓝 a, profile w j b = !₂[timeRate (depthLength w), x, 0] ∧
      turning w b₁ b₃ (arcTime w b) = turning w b₁ b₃ (arcTime w a) := by
  have hD := depthLength_nonneg w
  have hc := timeRate_pos hD
  obtain ⟨e₀, e₁⟩ := eventually_arcTime_ends w
  obtain ⟨p₀, p₁⟩ := place_near_ends ho
  have hθ : ∀ s, s < turnTime (depthLength w) 1 → turning w b₁ b₃ s = 0 := fun s hs => by
    simp only [turning]
    rw [smoothTransition.zero_of_nonpos (by linarith), smoothTransition.zero_of_nonpos (by
      simp [turnTime] at hs ⊢; linarith)]
    simp
  have hθ' : ∀ s, turnTime (depthLength w) 3 + 1 < s →
      turning w b₁ b₃ s = π * (handed b₁ + handed b₃) := fun s hs => by
    simp only [turning]
    rw [smoothTransition.one_of_one_le (by simp [turnTime] at hs ⊢; linarith),
      smoothTransition.one_of_one_le (by linarith)]
    ring
  have hval : ∀ b, |b| < 1 → height (depthLength w) (arcTime w b) =
      timeRate (depthLength w) * sin (arcTime w b / timeRate (depthLength w)) →
      height (depthLength w) (arcTime w b) / √(1 - b ^ 2) = timeRate (depthLength w) := by
    intro b hb he
    rw [he, arcTime, mul_div_cancel_left₀ _ hc.ne', sin_arccos, mul_div_assoc, div_self, mul_one]
    rw [Real.sqrt_ne_zero']
    nlinarith [abs_lt.1 hb]
  rcases le_abs.1 ha with h | h
  · refine ⟨1, ?_⟩
    filter_upwards [e₀ a h] with b hb
    have hm := arcTime_mem w b
    have hpl := p₀ _ ⟨hm.1, by linarith⟩
    have ha0 : arcTime w a = 0 := by simp [arcTime, arccos_eq_zero.2 h]
    refine ⟨?_, by rw [hθ _ (by simp [turnTime]; linarith), ha0, hθ _ (by simp [turnTime]; linarith)]⟩
    ext i
    fin_cases i <;> simp [profile, hpl]
    intro hb1
    exact hval b hb1 (height_near_zero hm.1 hb.le)
  · refine ⟨2, ?_⟩
    filter_upwards [e₁ a (by linarith)] with b hb
    have hm := arcTime_mem w b
    have hpl := p₁ _ ⟨by linarith, hm.2⟩
    have ha0 : arcTime w a = totalTime (depthLength w) := by
      rw [arcTime, arccos_of_le_neg_one (by linarith), timeRate, div_mul_cancel₀ _ pi_ne_zero]
    refine ⟨?_, ?_⟩
    · ext i
      fin_cases i <;> simp [profile, hpl]
      intro hb1
      exact hval b hb1 (height_near_totalTime hm.2 hb.le)
    · rw [hθ' _ (by simp [turnTime, totalTime] at hb ⊢; linarith), ha0,
        hθ' _ (by simp [turnTime, totalTime]; linarith)]

/-- The derivative of the time. -/
theorem hasDerivAt_arcTime (ha : a ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (arcTime w) (timeRate (depthLength w) * -(1 / √(1 - a ^ 2))) a :=
  (hasDerivAt_arccos ha.1.ne' ha.2.ne).const_mul _

/-- The derivative of the time does not vanish. -/
theorem arcTime_deriv_ne_zero (ha : a ∈ Ioo (-1 : ℝ) 1) :
    timeRate (depthLength w) * -(1 / √(1 - a ^ 2)) ≠ 0 := by
  refine mul_ne_zero (timeRate_pos (depthLength_nonneg w)).ne' (neg_ne_zero.2 (one_div_ne_zero ?_))
  rw [Real.sqrt_ne_zero']
  nlinarith [ha.1, ha.2]

/-- The profile is smooth. -/
theorem contDiff_profile (ho : IsPathOrder w j) :
    ContDiff ℝ ∞ (profile w j) ∧ ContDiff ℝ ∞ fun a => turning w b₁ b₃ (arcTime w a) := by
  have key : ∀ a, ContDiffAt ℝ ∞ (profile w j) a ∧
      ContDiffAt ℝ ∞ (fun a => turning w b₁ b₃ (arcTime w a)) a := by
    intro a
    rcases lt_or_ge |a| 1 with ha | ha
    · have ha' := abs_lt.1 ha
      have ht : ContDiffAt ℝ ∞ (arcTime w) a :=
        contDiffAt_const.mul (contDiffAt_arccos ha'.1.ne' ha'.2.ne)
      refine ⟨?_, (contDiff_turning b₁ b₃).contDiffAt.comp a ht⟩
      have hp := (contDiff_place (w := w) (j := j)).contDiffAt.comp a ht
      have hz : ContDiffAt ℝ ∞
          (fun b => height (depthLength w) (arcTime w b) / √(1 - b ^ 2)) a :=
        (contDiff_height.contDiffAt.comp a ht).div
          ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt
            (by simp only [id]; nlinarith [ha'.1, ha'.2]))
          (by rw [Real.sqrt_ne_zero']; nlinarith [ha'.1, ha'.2])
      refine contDiffAt_euclidean.2 fun i => ?_
      fin_cases i
      · refine hz.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ha] with b hb
        have hb : |b| < 1 := hb
        simp [profile, hb]
      · exact hp.fst
      · exact hp.snd.neg
    · obtain ⟨x, hx⟩ := profile_eventually_const (b₁ := b₁) (b₃ := b₃) ho ha
      exact ⟨contDiffAt_const.congr_of_eventuallyEq (hx.mono fun b hb => hb.1),
        contDiffAt_const.congr_of_eventuallyEq (hx.mono fun b hb => hb.2)⟩
  exact ⟨contDiff_iff_contDiffAt.2 fun a => (key a).1,
    contDiff_iff_contDiffAt.2 fun a => (key a).2⟩

/-- The squared distance of the arc from the plane. -/
theorem offPlane_profile (ha : a ∈ Icc (-1 : ℝ) 1) :
    offPlane (profile w j) a = height (depthLength w) (arcTime w a) ^ 2 := by
  have hD := depthLength_nonneg w
  rcases (abs_le.2 ha).lt_or_eq with h | h
  · have hpos : 0 < 1 - a ^ 2 := by nlinarith [abs_lt.1 h]
    simp [offPlane, profile, h, div_pow, Real.sq_sqrt hpos.le, hpos.ne']
  · rcases (abs_eq zero_le_one).1 h with rfl | rfl
    · simp [offPlane, arcTime, height_zero hD]
    · simp [offPlane, arcTime, timeRate, div_mul_cancel₀ _ pi_ne_zero, height_totalTime hD]

/-- Two cosines with the same time are equal. -/
theorem eq_of_arcTime_eq {a' : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (ha' : a' ∈ Icc (-1 : ℝ) 1)
    (h : arcTime w a = arcTime w a') : a = a' :=
  arccos_injOn ha ha' (mul_left_cancel₀ (timeRate_pos (depthLength_nonneg w)).ne' h)

/-- In a minimum the place moves. -/
theorem deriv_place_turn_ne_zero (ho : IsPathOrder w j) (ha : a ∈ Ioo (-1 : ℝ) 1) {i : Fin 5}
    (hi : arcTime w a - turnTime (depthLength w) i ∈ Ioo 0 1) :
    deriv (fun b => profile w j b 1) a ≠ 0 := by
  obtain ⟨σ, hσ⟩ := exists_place_turn ho i
  have hd := hasDerivAt_arcTime (w := w) ha
  have hstep : HasDerivAt (fun b => turnStep w i (arcTime w b))
      (deriv smoothTransition (arcTime w a - turnTime (depthLength w) i) *
        (timeRate (depthLength w) * -(1 / √(1 - a ^ 2)))) a :=
    (hasDerivAt_smoothTransition _).comp a (hd.sub_const _)
  have hev : ∀ᶠ b in 𝓝 a, profile w j b 1 = (2 * turnPair w j i + 1 : ℝ) +
      if σ then turnStep w i (arcTime w b) else 1 - turnStep w i (arcTime w b) := by
    filter_upwards [(hd.continuousAt.sub continuousAt_const).eventually
      (Ioo_mem_nhds hi.1 hi.2)] with b hb
    simp [profile, hσ _ (Ioo_subset_Icc_self hb)]
  have hne := mul_ne_zero (deriv_smoothTransition_pos hi.1 hi.2).ne'
    (arcTime_deriv_ne_zero (w := w) ha)
  cases σ
  · have h := (((hstep.const_sub 1).const_add (2 * turnPair w j i + 1 : ℝ)).congr_of_eventuallyEq
      (hev.mono fun b hb => by simpa using hb)).deriv
    rw [h]
    exact neg_ne_zero.2 hne
  · have h := ((hstep.const_add (2 * turnPair w j i + 1 : ℝ)).congr_of_eventuallyEq
      (hev.mono fun b hb => by simpa using hb)).deriv
    rw [h]
    exact hne

/-- The height is Morse along the profile. -/
theorem morse_profile (ho : IsPathOrder w j) (ha : a ∈ Icc (-1 : ℝ) 1) :
    (deriv (offPlane (profile w j)) a ≠ 0 ∨ deriv (deriv (offPlane (profile w j))) a ≠ 0) ∧
      (a ∈ Ioo (-1 : ℝ) 1 → deriv (fun b => profile w j b 1) a ≠ 0 ∨
        deriv (offPlane (profile w j)) a ≠ 0) := by
  have hD := depthLength_nonneg w
  set c := timeRate (depthLength w) with hc
  rcases (abs_le.2 ha).lt_or_eq with h | h
  · have ha' : a ∈ Ioo (-1 : ℝ) 1 := ⟨(abs_lt.1 h).1, (abs_lt.1 h).2⟩
    have hev : offPlane (profile w j) =ᶠ[𝓝 a] fun b => height (depthLength w) (arcTime w b) ^ 2 := by
      filter_upwards [Ioo_mem_nhds ha'.1 ha'.2] with b hb using
        offPlane_profile (Ioo_subset_Icc_self hb)
    set k := fun b : ℝ => 2 * height (depthLength w) (arcTime w b) *
      (c * -(1 / √(1 - b ^ 2))) with hk
    have hd : ∀ b ∈ Ioo (-1 : ℝ) 1,
        HasDerivAt (fun b => height (depthLength w) (arcTime w b) ^ 2)
          (k b * height' (depthLength w) (arcTime w b)) b := fun b hb =>
      (((hasDerivAt_height hD _).comp b (hasDerivAt_arcTime hb)).fun_pow 2).congr_deriv (by
        simp [hk, hc]; ring)
    have hd' : deriv (offPlane (profile w j)) a = k a * height' (depthLength w) (arcTime w a) :=
      hev.deriv_eq.trans (hd a ha').deriv
    have hka : k a ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
      (height_pos hD (arcTime_mem_Ioo ha')).ne') (arcTime_deriv_ne_zero ha')
    by_cases hz : height' (depthLength w) (arcTime w a) = 0
    · obtain ⟨i, hi, hti⟩ := exists_turn_of_height'_eq_zero hD (arcTime_mem w a) hz
      refine ⟨.inr ?_, fun _ => .inl (deriv_place_turn_ne_zero ho ha' (i := ⟨i, by omega⟩) ?_)⟩
      swap
      · rw [hti]; constructor <;> norm_num
      have hk' : DifferentiableAt ℝ k a := by
        refine ((differentiableAt_const _).mul (((hasDerivAt_height hD _).comp a
          (hasDerivAt_arcTime ha')).differentiableAt)).mul ?_
        refine (differentiableAt_const _).mul (DifferentiableAt.neg ?_)
        exact (differentiableAt_const _).div ((((differentiableAt_const _).sub
          (differentiableAt_id.pow 2))).sqrt (by simp [Pi.sub_apply]; nlinarith [ha'.1, ha'.2]))
          (by rw [Real.sqrt_ne_zero']; nlinarith [ha'.1, ha'.2])
      have h2 : HasDerivAt (fun b => k b * height' (depthLength w) (arcTime w b))
          (k a * (runSign i * -8 * (c * -(1 / √(1 - a ^ 2))))) a := by
        refine (hk'.hasDerivAt.fun_mul
          ((hti ▸ hasDerivAt_height'_turn hD hi).comp a (hasDerivAt_arcTime ha'))).congr_deriv ?_
        simp [hz, hc]
      have hev' : deriv (offPlane (profile w j)) =ᶠ[𝓝 a]
          fun b => k b * height' (depthLength w) (arcTime w b) := by
        filter_upwards [hev.eventuallyEq_nhds, Ioo_mem_nhds ha'.1 ha'.2] with b hb hb'
        exact hb.deriv_eq.trans (hd b hb').deriv
      rw [hev'.deriv_eq, h2.deriv]
      exact mul_ne_zero hka (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by norm_num))
        (arcTime_deriv_ne_zero ha'))
    · exact ⟨.inl (hd' ▸ mul_ne_zero hka hz), fun _ => .inr (hd' ▸ mul_ne_zero hka hz)⟩
  · obtain ⟨x, hx⟩ := profile_eventually_const (b₁ := true) (b₃ := true) ho h.ge
    have hev : offPlane (profile w j) =ᶠ[𝓝 a] fun b => c ^ 2 * (1 - b ^ 2) :=
      hx.mono fun b hb => by simp [offPlane, hb.1, hc]
    refine ⟨.inl ?_, fun ha' => absurd h (abs_lt.2 ⟨ha'.1, ha'.2⟩).ne⟩
    have hd : HasDerivAt (fun b : ℝ => c ^ 2 * (1 - b ^ 2)) (c ^ 2 * -(2 * a)) a := by
      simpa using (((hasDerivAt_id a).fun_pow 2).const_sub 1).const_mul (c ^ 2)
    rw [hev.deriv_eq, hd.deriv]
    have hcp : 0 < c := timeRate_pos hD
    rcases (abs_eq zero_le_one).1 h with rfl | rfl <;> simp [hcp.ne']

/-- A time in the middle half of a minimum belongs to a cosine inside the interval. -/
theorem mem_Ioo_of_turn (ha : a ∈ Icc (-1 : ℝ) 1) {i : Fin 5}
    (hi : arcTime w a - turnTime (depthLength w) i ∈ Ioo 0 1) : a ∈ Ioo (-1 : ℝ) 1 := by
  have hD := depthLength_nonneg w
  have h1 : 2 ≤ turnTime (depthLength w) i := by
    unfold turnTime; nlinarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ _)]
  have h4 : turnTime (depthLength w) i + 1 < totalTime (depthLength w) := by
    have : ((i : ℕ) : ℝ) ≤ 4 := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    unfold turnTime totalTime; nlinarith
  refine ⟨ha.1.lt_of_ne fun e => ?_, ha.2.lt_of_ne fun e => ?_⟩ <;> subst e
  · rw [arcTime, arccos_neg_one, timeRate, div_mul_cancel₀ _ pi_ne_zero] at hi
    linarith [hi.2]
  · rw [arcTime, arccos_one, mul_zero] at hi
    linarith [hi.1]

/-- The turned pieces lie without depth and move along the line. -/
theorem isWindowed_profile (ho : IsPathOrder w j) :
    IsWindowed (profile w j) fun a => turning w b₁ b₃ (arcTime w a) := by
  intro a ha
  by_cases hopen : ∃ i : Fin 5, ¬ Even (i : ℕ) ∧ arcTime w a - turnTime (depthLength w) i ∈ Ioo 0 1
  · obtain ⟨i, -, hi⟩ := hopen
    refine .inr ⟨?_, deriv_place_turn_ne_zero ho (mem_Ioo_of_turn ha hi) hi⟩
    have hc : Continuous fun b => arcTime w b - turnTime (depthLength w) i :=
      (continuous_const.mul continuous_arccos).sub continuous_const
    filter_upwards [hc.continuousAt.eventually (Ioo_mem_nhds hi.1 hi.2)] with b hb
    simp [profile, (place_turn_mem ho hb).1]
  · push Not at hopen
    left
    have hc : ∀ i : Fin 5, ¬ Even (i : ℕ) → ∀ᶠ b in 𝓝 a,
        arcTime w b - turnTime (depthLength w) i ∉ Ioo (1 / 4 : ℝ) (3 / 4) := fun i hi => by
      have hcont : Continuous fun b => arcTime w b - turnTime (depthLength w) i :=
        (continuous_const.mul continuous_arccos).sub continuous_const
      have hopen' := hopen i hi
      simp only [mem_Ioo, not_and, not_lt] at hopen'
      rcases le_or_gt (arcTime w a - turnTime (depthLength w) i) 0 with h | h
      · filter_upwards [hcont.continuousAt.eventually
          (Iio_mem_nhds (h.trans_lt (by norm_num : (0 : ℝ) < 1 / 4)))] with b hb hb'
        exact lt_irrefl _ (hb'.1.trans hb)
      · filter_upwards [hcont.continuousAt.eventually
          (Ioi_mem_nhds ((by norm_num : (3 / 4 : ℝ) < 1).trans_le (hopen' h)))] with b hb hb'
        exact lt_irrefl _ (hb'.2.trans hb)
    filter_upwards [hc 1 (by decide), hc 3 (by decide)] with b h₁ h₃
    by_contra hne
    obtain ⟨i, hi, hw⟩ := exists_window hne
    fin_cases i <;> simp [parity_simps] at hi <;> [exact h₁ hw; exact h₃ hw]

/-- The turned pieces meet nothing else. -/
theorem isSeparated_profile (ho : IsPathOrder w j) :
    IsSeparated (profile w j) fun a => turning w b₁ b₃ (arcTime w a) := by
  intro a ha a' ha' hs h1 hm
  obtain ⟨i, hi, hw⟩ := exists_window hs
  have hw' : arcTime w a - turnTime (depthLength w) i ∈ Ioo 0 1 :=
    ⟨by linarith [hw.1], by linarith [hw.2]⟩
  refine eq_of_arcTime_eq ha ha' (window_separated ho hi hw' (arcTime_mem w a')
    (by simpa [profile] using h1) ?_)
  rw [offPlane_profile ha, offPlane_profile ha'] at hm
  have h0 : ∀ b, 0 ≤ height (depthLength w) (arcTime w b) := fun b => by
    rcases (arcTime_mem w b).1.eq_or_lt with h | h
    · rw [← h, height_zero (depthLength_nonneg w)]
    rcases (arcTime_mem w b).2.eq_or_lt with h' | h'
    · rw [h', height_totalTime (depthLength_nonneg w)]
    · exact (height_pos (depthLength_nonneg w) ⟨h, h'⟩).le
  exact (pow_le_pow_iff_left₀ (h0 a') (h0 a) two_ne_zero).1 (by
    linarith [sq_nonneg (profile w j a' 2)])

/-- The arc of the profile does not meet itself. -/
theorem isArcInjective_profile (ho : IsPathOrder w j) : IsArcInjective (profile w j) := by
  intro a ha a' ha' h1 h2 hm
  refine eq_of_arcTime_eq ha ha' (arc_injective ho (arcTime_mem w a) (arcTime_mem w a') ?_
    (Prod.ext (by simpa [profile] using h1) (by simpa [profile] using h2)))
  rw [offPlane_profile ha, offPlane_profile ha'] at hm
  have h0 : ∀ b, 0 ≤ height (depthLength w) (arcTime w b) := fun b => by
    rcases (arcTime_mem w b).1.eq_or_lt with h | h
    · rw [← h, height_zero (depthLength_nonneg w)]
    rcases (arcTime_mem w b).2.eq_or_lt with h' | h'
    · rw [h', height_totalTime (depthLength_nonneg w)]
    · exact (height_pos (depthLength_nonneg w) ⟨h, h'⟩).le
  exact (pow_left_inj₀ (h0 a) (h0 a') two_ne_zero).1 hm

/-- The rotation by half a turn that carries the plane of symmetry to that of height zero. -/
def heightUp : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u => !₂[u 1, u 0, -u 2]
      invFun := fun u => !₂[u 1, u 0, -u 2]
      map_add' := fun u v => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c u => by ext i; fin_cases i <;> simp
      left_inv := fun u => by ext i; fin_cases i <;> simp
      right_inv := fun u => by ext i; fin_cases i <;> simp }

/-- The rotation keeps the orientation. -/
theorem det_heightUp_pos :
    0 < (heightUp : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det := by
  have h := LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (heightUp : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).toLinearMap
  rw [ContinuousLinearMap.det, ← h, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, heightUp, EuclideanSpace.basisFun_apply]

/-- **The turned arc gives a ribbon knot.**  At the parameters `± s`, for `s` between `0` and `π`,
the knot is at the points of the two halves at the time of `s`. -/
theorem exists_ribbonKnot (ho : IsPathOrder w j) (b₁ b₃ : Bool) :
    ∃ K : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, IsRibbonKnot K.toSphere ∧
      ∀ s ∈ Icc 0 π, K 0 s = halfPoint w j b₁ b₃ 1 (timeRate (depthLength w) * s) ∧
        K 0 (-s) = halfPoint w j b₁ b₃ (-1) (timeRate (depthLength w) * s) := by
  have hD := depthLength_nonneg w
  have hc := timeRate_pos hD
  obtain ⟨hP, hφ⟩ := contDiff_profile (b₁ := b₁) (b₃ := b₃) ho
  have hpos : ∀ a ∈ Icc (-1 : ℝ) 1, 0 < profile w j a 0 := fun a ha => by
    by_cases h : |a| < 1
    · simp only [profile, h, if_true, Matrix.cons_val_zero, PiLp.toLp_apply]
      have h' := abs_lt.1 h
      exact div_pos (height_pos hD (arcTime_mem_Ioo ⟨h'.1, h'.2⟩))
        (Real.sqrt_pos.2 (by nlinarith))
    · simpa [profile, h] using hc
  obtain ⟨K, hK, hR⟩ := exists_isRibbonKnot_turned (r := 2) one_lt_two hP.contDiffOn hφ.contDiffOn
    hpos (fun a ha => (morse_profile ho ha).1)
    (fun a ha => ((morse_profile ho (Ioo_subset_Icc_self ha)).2 ha).imp id Or.inr)
    (isArcInjective_profile ho) (isWindowed_profile ho) (isSeparated_profile ho)
  refine ⟨K.mapEquiv heightUp, hR.of_isotopicB (_root_.Knot.Link.isotopic_toSphere_iff.2
    (K.isotopic_mapEquiv_of_det_pos heightUp det_heightUp_pos).symm), fun s hs => ?_⟩
  have ht : arcTime w (cos s) = timeRate (depthLength w) * s := by
    rw [arcTime, arccos_cos hs.1 hs.2]
  have hh : profile w j (cos s) 0 * sin s =
      height (depthLength w) (timeRate (depthLength w) * s) := by
    rcases hs.1.eq_or_lt with rfl | h0
    · simp [height_zero hD]
    rcases hs.2.eq_or_lt with rfl | hπ
    · simp [timeRate, div_mul_cancel₀ _ pi_ne_zero, height_totalTime hD]
    have hsin := sin_pos_of_pos_of_lt_pi h0 hπ
    have hlt : |cos s| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [sin_sq_add_cos_sq s, neg_one_le_cos s, cos_le_one s]
    have hsq : √(1 - cos s ^ 2) = sin s := by
      rw [← sin_sq, Real.sqrt_sq hsin.le]
    simp [profile, hlt, ht, hsq, hsin.ne']
  constructor <;> rw [_root_.Knot.Link.mapEquiv_apply, hK] <;> ext i <;>
    fin_cases i <;> simp [turnedCurve, halfPoint, heightUp, hh, ← ht] <;>
    simp [profile] <;> ring

end Canon.TwoBridgeRibbon

end
