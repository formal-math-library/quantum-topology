/-
Half-turns of angles, and directions in which plane curves are in general position.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Half-turns of angles

The number of half-turns of an angle is the integer part of its quotient by `π`; the rest
decides the direction among the upward ones. For all but a null set of directions no curve of a
finite family has a degenerate critical point of the height in that direction or a critical point
at one of countably many given parameters.

## Main results

* `Real.floor_div_pi_add_ite`: the half-turns of a difference of two angles.
* `Real.cot_lt_cot_iff`: the order of the slopes of two upward directions.
* `Real.exists_angle_regular`: a direction in general position.
-/

noncomputable section

open MeasureTheory Set

namespace Real

/-- An angle is its half-turns and the rest. -/
theorem eq_floor_mul_pi_add (x : ℝ) : x = ⌊x / π⌋ * π + π * Int.fract (x / π) := by
  rw [Int.fract, mul_sub, mul_div_cancel₀ x pi_ne_zero]
  ring

/-- The sine of an angle from its half-turns. -/
theorem sin_eq_half_turns (x : ℝ) :
    sin x = (-1) ^ ⌊x / π⌋ * sin (π * Int.fract (x / π)) := by
  conv_lhs => rw [eq_floor_mul_pi_add x, add_comm]
  exact sin_add_int_mul_pi _ _

/-- The cosine of an angle from its half-turns. -/
theorem cos_eq_half_turns (x : ℝ) :
    cos x = (-1) ^ ⌊x / π⌋ * cos (π * Int.fract (x / π)) := by
  conv_lhs => rw [eq_floor_mul_pi_add x, add_comm]
  exact cos_add_int_mul_pi _ _

/-- An angle of non-zero sine is not a whole number of half-turns. -/
theorem fract_div_pi_pos {x : ℝ} (h : sin x ≠ 0) : 0 < Int.fract (x / π) := by
  refine lt_of_le_of_ne (Int.fract_nonneg _) fun h0 => h ?_
  rw [sin_eq_half_turns, ← h0, mul_zero, sin_zero, mul_zero]

/-- The sine of the rest of an angle of non-zero sine is positive. -/
theorem sin_fract_pos {x : ℝ} (h : sin x ≠ 0) : 0 < sin (π * Int.fract (x / π)) :=
  sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (fract_div_pi_pos h))
    (mul_lt_of_lt_one_right pi_pos (Int.fract_lt_one _))

/-- The sine is positive exactly if the number of half-turns is even. -/
theorem sin_pos_iff_even {x : ℝ} (h : sin x ≠ 0) : 0 < sin x ↔ Even ⌊x / π⌋ := by
  have hp := sin_fract_pos h
  rw [sin_eq_half_turns x]
  rcases Int.even_or_odd ⌊x / π⌋ with he | ho
  · simp [he, he.neg_one_zpow, hp]
  · simp [ho.neg_one_zpow, Int.not_even_iff_odd.2 ho, hp.le]

/-- The sine of a difference from the two rests. -/
theorem sin_sub_eq_half_turns (a b : ℝ) :
    sin (a - b) = (-1) ^ (⌊a / π⌋ + ⌊b / π⌋) *
      sin (π * (Int.fract (a / π) - Int.fract (b / π))) := by
  have e : a - b =
      π * (Int.fract (a / π) - Int.fract (b / π)) + ((⌊a / π⌋ - ⌊b / π⌋ : ℤ) : ℝ) * π := by
    conv_lhs => rw [eq_floor_mul_pi_add a, eq_floor_mul_pi_add b]
    push_cast
    ring
  rw [e, sin_add_int_mul_pi, sub_eq_add_neg ⌊a / π⌋, zpow_add₀ (by norm_num), zpow_neg,
    ← inv_zpow, inv_neg, inv_one, ← zpow_add₀ (by norm_num)]

/-- The sine of the difference of two rests has the sign of that difference. -/
theorem sin_fract_sub_pos_iff {a b : ℝ} (h : sin (a - b) ≠ 0) :
    0 < sin (π * (Int.fract (a / π) - Int.fract (b / π))) ↔
      Int.fract (b / π) < Int.fract (a / π) := by
  have ha := Int.fract_nonneg (a / π)
  have ha' := Int.fract_lt_one (a / π)
  have hb := Int.fract_nonneg (b / π)
  have hb' := Int.fract_lt_one (b / π)
  rcases lt_trichotomy (Int.fract (b / π)) (Int.fract (a / π)) with hlt | heq | hlt
  · exact iff_of_true (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (sub_pos.2 hlt))
      (mul_lt_of_lt_one_right pi_pos (by linarith))) hlt
  · exact absurd (by rw [sin_sub_eq_half_turns, heq, sub_self, mul_zero, sin_zero, mul_zero]) h
  · refine iff_of_false (not_lt.2 (sin_neg_of_neg_of_neg_pi_lt ?_ ?_).le) hlt.asymm
    · exact mul_neg_of_pos_of_neg pi_pos (sub_neg.2 hlt)
    · nlinarith [pi_pos]

/-- The sign of the sine of a difference of two angles. -/
theorem sin_sub_pos_iff {a b : ℝ} (h : sin (a - b) ≠ 0) :
    0 < sin (a - b) ↔
      (Int.fract (b / π) < Int.fract (a / π) ↔ Even (⌊a / π⌋ + ⌊b / π⌋)) := by
  have key := sin_fract_sub_pos_iff h
  have hne : sin (π * (Int.fract (a / π) - Int.fract (b / π))) ≠ 0 := fun h0 =>
    h (by rw [sin_sub_eq_half_turns, h0, mul_zero])
  rw [sin_sub_eq_half_turns]
  rcases Int.even_or_odd (⌊a / π⌋ + ⌊b / π⌋) with he | ho
  · simp [he, he.neg_one_zpow, key]
  · simp only [ho.neg_one_zpow, Int.not_even_iff_odd.2 ho, iff_false, ← key, neg_one_mul, neg_pos]
    exact ⟨fun h1 => not_lt.2 h1.le, fun h1 => lt_of_le_of_ne (not_lt.1 h1) hne⟩

/-- The half-turns of a difference of two angles. -/
theorem floor_div_pi_add_ite {a b : ℝ} (h : sin (a - b) ≠ 0) {p : Bool}
    (hp : p = true ↔ Int.fract (b / π) < Int.fract (a / π)) :
    ⌊a / π⌋ + (if p then 1 else 0) - ⌊b / π⌋ = ⌊(a - b) / π⌋ + 1 := by
  have ha := Int.fract_nonneg (a / π)
  have ha' := Int.fract_lt_one (a / π)
  have hb := Int.fract_nonneg (b / π)
  have hb' := Int.fract_lt_one (b / π)
  have e : (a - b) / π = ((⌊a / π⌋ - ⌊b / π⌋ : ℤ) : ℝ) +
      (Int.fract (a / π) - Int.fract (b / π)) := by
    rw [sub_div]
    push_cast
    linarith [Int.floor_add_fract (a / π), Int.floor_add_fract (b / π)]
  rw [e, Int.floor_intCast_add]
  cases p
  · simp only [Bool.false_eq_true, false_iff, not_lt] at hp
    have hne : Int.fract (a / π) ≠ Int.fract (b / π) := fun he =>
      h (by rw [sin_sub_eq_half_turns, he, sub_self, mul_zero, sin_zero, mul_zero])
    rw [show ⌊Int.fract (a / π) - Int.fract (b / π)⌋ = -1 from Int.floor_eq_iff.2
      ⟨by push_cast; linarith, by push_cast; linarith [lt_of_le_of_ne hp hne]⟩]
    simp
  · simp only [true_iff] at hp
    rw [show ⌊Int.fract (a / π) - Int.fract (b / π)⌋ = 0 from Int.floor_eq_iff.2
      ⟨by push_cast; linarith, by push_cast; linarith⟩]
    simp
    ring

/-- Of two upward directions the one with the smaller rest has the greater cotangent. -/
theorem cot_lt_cot_iff {a b : ℝ} (ha : sin a ≠ 0) (hb : sin b ≠ 0) (h : sin (a - b) ≠ 0) :
    cos a / sin a < cos b / sin b ↔ Int.fract (b / π) < Int.fract (a / π) := by
  rw [← sin_fract_sub_pos_iff h, sin_eq_half_turns a, sin_eq_half_turns b, cos_eq_half_turns a,
    cos_eq_half_turns b, mul_div_mul_left _ _ (zpow_ne_zero _ (by norm_num)),
    mul_div_mul_left _ _ (zpow_ne_zero _ (by norm_num)),
    div_lt_div_iff₀ (sin_fract_pos ha) (sin_fract_pos hb), mul_sub, sin_sub, sub_pos]
  exact ⟨fun h' => by linarith, fun h' => by linarith⟩

/-- A continuous function without whole values inside an interval keeps between two neighbouring
whole numbers there. -/
theorem mem_Icc_floor_of_forall_ne_int {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (h : ∀ u ∈ Ioo a b, ∀ z : ℤ, f u ≠ z) {w : ℝ} (hw : w ∈ Ioo a b) {t : ℝ}
    (ht : t ∈ Icc a b) : f t ∈ Icc (⌊f w⌋ : ℝ) (⌊f w⌋ + 1) := by
  have h1 := Int.floor_le (f w)
  have h2 := Int.lt_floor_add_one (f w)
  have key : ∀ z : ℤ, (z : ℝ) ∈ uIcc (f w) (f t) → f t = z ∨ f w = z := by
    intro z hz
    obtain ⟨u, hu, hu'⟩ := intermediate_value_uIcc
      (hf.mono (uIcc_subset_Icc (Ioo_subset_Icc_self hw) ht)) hz
    have hum : u ∈ Icc a b := uIcc_subset_Icc (Ioo_subset_Icc_self hw) ht hu
    by_cases hut : u = t
    · exact .inl (hut ▸ hu')
    refine absurd hu' (h u ⟨lt_of_le_of_ne hum.1 fun e => hut ?_,
      lt_of_le_of_ne hum.2 fun e => hut ?_⟩ z)
    · rcases le_total w t with hle | hle
      · rw [uIcc_of_le hle] at hu
        linarith [hu.1, hw.1]
      · rw [uIcc_of_ge hle] at hu
        linarith [hu.1, ht.1]
    · rcases le_total w t with hle | hle
      · rw [uIcc_of_le hle] at hu
        linarith [hu.2, ht.2]
      · rw [uIcc_of_ge hle] at hu
        linarith [hu.2, hw.2]
  constructor
  · by_contra hc
    rcases key ⌊f w⌋ (Icc_subset_uIcc' ⟨(not_le.1 hc).le, h1⟩) with e | e
    · linarith
    · exact h w hw _ e
  · by_contra hc
    rcases key (⌊f w⌋ + 1) (Icc_subset_uIcc
      ⟨by push_cast; linarith, by push_cast; linarith⟩) with e | e <;> push_cast at e <;> linarith

/-- For some angle `α` with `cos α > 0` the height `sin α x + cos α y` of finitely many immersed
plane curves has only non-degenerate critical points and none at given countably many
parameters. -/
theorem exists_angle_regular {ι : Type*} [Countable ι] (p q p' q' : ι → ℝ → ℝ)
    (hp : ∀ i u, HasDerivAt (p i) (p' i u) u) (hq : ∀ i u, HasDerivAt (q i) (q' i u) u)
    (h0 : ∀ i u, p i u ≠ 0 ∨ q i u ≠ 0) (C : ι → Set ℝ) (hC : ∀ i, (C i).Countable) :
    ∃ α, 0 < cos α ∧ ∀ i u, sin α * p i u + cos α * q i u = 0 →
      sin α * p' i u + cos α * q' i u ≠ 0 ∧ u ∉ C i := by
  let f : ι → ℝ → ℝ := fun i u => q i u / p i u
  let f' : ι → ℝ → ℝ := fun i u => (q' i u * p i u - q i u * p' i u) / p i u ^ 2
  let S : ι → Set ℝ := fun i => {u | p i u ≠ 0 ∧ f' i u = 0}
  have hd : ∀ i u, p i u ≠ 0 → HasDerivAt (f i) (f' i u) u := fun i u h =>
    (hq i u).div (hp i u) h
  have hnull : volume ((⋃ i, f i '' S i) ∪ ⋃ i, f i '' C i) = 0 := by
    refine measure_union_null (measure_iUnion_null fun i => ?_)
      ((countable_iUnion fun i => (hC i).image (f i)).measure_zero _)
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (μ := volume)
      (f' := fun _ => (0 : ℝ →L[ℝ] ℝ)) (fun u hu => ?_) fun u _ => ?_
    · have h := (hd i u hu.1).hasFDerivAt.hasFDerivWithinAt (s := S i)
      rwa [hu.2, show ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ) = 0 by ext; simp] at h
    · simp
  obtain ⟨k, hk⟩ : ∃ k, k ∉ (⋃ i, f i '' S i) ∪ ⋃ i, f i '' C i := by
    by_contra! h
    rw [eq_univ_of_forall h] at hnull
    simp at hnull
  have hc : 0 < cos (arctan (-k)) := cos_arctan_pos _
  refine ⟨arctan (-k), hc, fun i u hu => ?_⟩
  have hs : sin (arctan (-k)) = -k * cos (arctan (-k)) := by
    have := tan_arctan (-k)
    rw [tan_eq_sin_div_cos, div_eq_iff hc.ne'] at this
    exact this
  rw [hs] at hu ⊢
  have hq' : q i u = k * p i u := by
    have : cos (arctan (-k)) * (q i u - k * p i u) = 0 := by linear_combination hu
    linarith [(mul_eq_zero.1 this).resolve_left hc.ne']
  have hp0 : p i u ≠ 0 := fun h => (h0 i u).elim (fun hh => hh h) fun hh =>
    hh (by rw [hq', h, mul_zero])
  have hfk : f i u = k := by
    show q i u / p i u = k
    rw [hq', mul_div_assoc, div_self hp0, mul_one]
  refine ⟨fun h => hk (.inl (mem_iUnion.2 ⟨i, u, ⟨hp0, ?_⟩, hfk⟩)),
    fun h => hk (.inr (mem_iUnion.2 ⟨i, u, h, hfk⟩))⟩
  show (q' i u * p i u - q i u * p' i u) / p i u ^ 2 = 0
  have : q' i u - k * p' i u = 0 :=
    (mul_eq_zero.1 (show cos (arctan (-k)) * (q' i u - k * p' i u) = 0 by
      linear_combination h)).resolve_left hc.ne'
  rw [hq', show q' i u * p i u - k * p i u * p' i u = p i u * (q' i u - k * p' i u) by ring,
    this, mul_zero, zero_div]

end Real

end
