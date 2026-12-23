/-
Shrinking the unit ball of a normed space to one of its points.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Shrinking a ball

The deformation `shrinkBall a R` of a normed space is fixed outside the ball of radius `R > 1` and
shrinks the unit ball to its point `a`; until then it is bijective, and in the end it is injective
off the unit ball.

## Main definitions

* `DefectTQFT.FRS.shrinkBall a R s`: the deformation at the time `s`.

## Main results

* `DefectTQFT.FRS.shrinkBall_eq_iff`: its fibres.
* `DefectTQFT.FRS.surjective_shrinkBall`: it is surjective.
-/

open Set Metric

noncomputable section

namespace DefectTQFT.FRS

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E} {R s : ℝ}

/-- The weight with which the points at distance `r` from the centre are moved. -/
def shrinkWeight (R r : ℝ) : ℝ := max 0 (min 1 ((R - r) / (R - 1)))

theorem shrinkWeight_nonneg (R r : ℝ) : 0 ≤ shrinkWeight R r := le_max_left _ _

theorem shrinkWeight_le_one (R r : ℝ) : shrinkWeight R r ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem continuous_shrinkWeight (R : ℝ) : Continuous (shrinkWeight R) := by
  unfold shrinkWeight; fun_prop

theorem shrinkWeight_of_le_one (hR : 1 < R) {r : ℝ} (hr : r ≤ 1) : shrinkWeight R r = 1 := by
  have h : 1 ≤ (R - r) / (R - 1) := by rw [one_le_div (by linarith)]; linarith
  rw [shrinkWeight, min_eq_left h, max_eq_right zero_le_one]

theorem shrinkWeight_lt_one (hR : 1 < R) {r : ℝ} (hr : 1 < r) : shrinkWeight R r < 1 :=
  max_lt zero_lt_one ((min_le_right _ _).trans_lt ((div_lt_one (by linarith)).2 (by linarith)))

theorem shrinkWeight_of_le (hR : 1 < R) {r : ℝ} (hr : R ≤ r) : shrinkWeight R r = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith)))

theorem antitone_shrinkWeight (hR : 1 < R) : Antitone (shrinkWeight R) := fun r r' h =>
  max_le_max le_rfl (min_le_min le_rfl
    (div_le_div_of_nonneg_right (by linarith) (by linarith)))

/-- The deformation which shrinks the unit ball to its point `a`, within the ball of radius `R`. -/
def shrinkBall (a : E) (R s : ℝ) (q : E) : E := q + (s * shrinkWeight R ‖q‖) • (a - q)

theorem continuous_shrinkBall (a : E) (R : ℝ) :
    Continuous fun p : ℝ × E => shrinkBall a R p.1 p.2 := by
  have := continuous_shrinkWeight R
  unfold shrinkBall
  fun_prop

theorem shrinkBall_zero (q : E) : shrinkBall a R 0 q = q := by simp [shrinkBall]

theorem shrinkBall_self (s : ℝ) : shrinkBall a R s a = a := by simp [shrinkBall]

theorem shrinkBall_of_le (hR : 1 < R) {q : E} (hq : R ≤ ‖q‖) : shrinkBall a R s q = q := by
  simp [shrinkBall, shrinkWeight_of_le hR hq]

theorem shrinkBall_one (hR : 1 < R) {q : E} (hq : ‖q‖ ≤ 1) : shrinkBall a R 1 q = a := by
  simp [shrinkBall, shrinkWeight_of_le_one hR hq]

/-- The deformation keeps balls around the unit ball. -/
theorem norm_shrinkBall_le (ha : ‖a‖ ≤ 1) (hs : s ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 1 ≤ t) {q : E}
    (hq : ‖q‖ ≤ t) : ‖shrinkBall a R s q‖ ≤ t := by
  set m := s * shrinkWeight R ‖q‖ with hm
  have hm0 : 0 ≤ m := mul_nonneg hs.1 (shrinkWeight_nonneg _ _)
  have hm1 : m ≤ 1 := mul_le_one₀ hs.2 (shrinkWeight_nonneg _ _) (shrinkWeight_le_one _ _)
  have h : shrinkBall a R s q = (1 - m) • q + m • a := by rw [shrinkBall]; module
  rw [h]
  calc ‖(1 - m) • q + m • a‖ ≤ (1 - m) * ‖q‖ + m * ‖a‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hm0, Real.norm_of_nonneg (by linarith)]
    _ ≤ (1 - m) * t + m * t := by
        gcongr
        exact ha.trans ht
    _ = t := by ring

/-- **Fibres.**  The deformation is injective before the end, and in the end off the unit ball. -/
theorem shrinkBall_eq_iff (hR : 1 < R) (ha : ‖a‖ ≤ 1) (hs : s ∈ Icc (0 : ℝ) 1) {q q' : E} :
    shrinkBall a R s q = shrinkBall a R s q' ↔ q = q' ∨ s = 1 ∧ ‖q‖ ≤ 1 ∧ ‖q'‖ ≤ 1 := by
  wlog hle : ‖q‖ ≤ ‖q'‖ generalizing q q'
  · rw [eq_comm, this (le_of_not_ge hle), eq_comm (a := q'), and_comm (a := ‖q'‖ ≤ 1)]
  constructor
  swap
  · rintro (rfl | ⟨rfl, h, h'⟩)
    · rfl
    · rw [shrinkBall_one hR h, shrinkBall_one hR h']
  intro heq
  set m := s * shrinkWeight R ‖q‖ with hm
  set m' := s * shrinkWeight R ‖q'‖ with hm'
  have hm'0 : 0 ≤ m' := mul_nonneg hs.1 (shrinkWeight_nonneg _ _)
  have hmm : m' ≤ m := mul_le_mul_of_nonneg_left (antitone_shrinkWeight hR hle) hs.1
  have hm1 : m ≤ 1 := mul_le_one₀ hs.2 (shrinkWeight_nonneg _ _) (shrinkWeight_le_one _ _)
  have hvec : (1 - m') • q' = (1 - m) • q + (m - m') • a := by
    have h : q + m • (a - q) = q' + m' • (a - q') := heq
    have h' : (1 - m') • q' - ((1 - m) • q + (m - m') • a) =
        q' + m' • (a - q') - (q + m • (a - q)) := by module
    rw [← h, sub_self] at h'
    exact sub_eq_zero.1 h'
  have hnorm : (1 - m') * ‖q'‖ ≤ (1 - m) * ‖q‖ + (m - m') := by
    have h := congrArg norm hvec
    rw [norm_smul, Real.norm_of_nonneg (by linarith)] at h
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
    nlinarith
  by_cases h1 : ‖q'‖ ≤ 1
  · by_cases hs1 : s = 1
    · exact .inr ⟨hs1, hle.trans h1, h1⟩
    have e : m = s := by rw [hm, shrinkWeight_of_le_one hR (hle.trans h1), mul_one]
    have e' : m' = s := by rw [hm', shrinkWeight_of_le_one hR h1, mul_one]
    rw [e, e', sub_self, zero_smul, add_zero] at hvec
    exact .inl (smul_right_injective E (sub_ne_zero.2 (Ne.symm hs1)) hvec).symm
  · have h1' : 1 < ‖q'‖ := not_le.1 h1
    have hm'1 : m' < 1 := by
      rcases hs.1.eq_or_lt with h | h
      · rw [hm', ← h, zero_mul]; exact one_pos
      · exact (mul_lt_of_lt_one_right h (shrinkWeight_lt_one hR h1')).trans_le hs.2
    have hqq : ‖q‖ = ‖q'‖ := by
      refine hle.antisymm (not_lt.1 fun hlt => ?_)
      have h2 : (‖q'‖ - 1) * (1 - m') ≤ (‖q‖ - 1) * (1 - m) := by linarith
      rcases le_or_gt ‖q‖ 1 with h3 | h3
      · nlinarith [mul_pos (sub_pos.2 h1') (sub_pos.2 hm'1)]
      · nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 hm'1)]
    have e : m = m' := by rw [hm, hm', hqq]
    rw [e, sub_self, zero_smul, add_zero] at hvec
    exact .inl (smul_right_injective E (sub_pos.2 hm'1).ne' hvec).symm

/-- The deformation is surjective. -/
theorem surjective_shrinkBall (hR : 1 < R) (hs : s ∈ Icc (0 : ℝ) 1) :
    Function.Surjective (shrinkBall a R s) := fun p => by
  by_cases hp : p = a
  · exact ⟨a, by rw [hp, shrinkBall_self]⟩
  have hpa : 0 < ‖p - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
  set g : ℝ → ℝ := fun t => s * shrinkWeight R ‖a + t • (p - a)‖ - 1 + t⁻¹ with hg
  set t₁ := max 1 ((R + ‖a‖) / ‖p - a‖) with ht₁
  have hc : ContinuousOn g (Icc 1 t₁) := by
    have := continuous_shrinkWeight R
    refine ContinuousOn.add (by fun_prop) (continuousOn_inv₀.mono fun t ht => ?_)
    exact (zero_lt_one.trans_le ht.1).ne'
  have h1 : 0 ≤ g 1 := by
    simp only [hg, inv_one, sub_add_cancel]
    exact mul_nonneg hs.1 (shrinkWeight_nonneg _ _)
  have h2 : g t₁ ≤ 0 := by
    have ht : R ≤ ‖a + t₁ • (p - a)‖ := by
      have h3 : R + ‖a‖ ≤ t₁ * ‖p - a‖ := by
        rw [← div_le_iff₀ hpa]
        exact le_max_right _ _
      have h4 : ‖t₁ • (p - a)‖ = t₁ * ‖p - a‖ := by
        rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))]
      have h5 := norm_sub_le (a + t₁ • (p - a)) a
      rw [add_sub_cancel_left, h4] at h5
      linarith
    simp only [hg, shrinkWeight_of_le hR ht, mul_zero, zero_sub]
    have := inv_le_one_of_one_le₀ (le_max_left 1 ((R + ‖a‖) / ‖p - a‖))
    linarith
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' (le_max_left _ _) hc ⟨h2, h1⟩
  have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht.1).ne'
  refine ⟨a + t • (p - a), ?_⟩
  have h3 : s * shrinkWeight R ‖a + t • (p - a)‖ = 1 - t⁻¹ := by
    simp only [hg] at hgt
    linarith
  rw [shrinkBall, h3]
  have h4 : a + t • (p - a) + (1 - t⁻¹) • (a - (a + t • (p - a))) =
      a + (t⁻¹ * t) • (p - a) := by module
  rw [h4, inv_mul_cancel₀ ht0, one_smul, add_sub_cancel]

/-- In the end only the unit ball goes to the point. -/
theorem shrinkBall_eq_self_iff (hR : 1 < R) (ha : ‖a‖ ≤ 1) {q : E} :
    shrinkBall a R 1 q = a ↔ ‖q‖ ≤ 1 := by
  have h := shrinkBall_eq_iff hR ha (s := 1) ⟨zero_le_one, le_rfl⟩ (q := q) (q' := a)
  rw [shrinkBall_self] at h
  rw [h]
  exact ⟨fun h => h.elim (fun e => e ▸ ha) fun h => h.2.1, fun h => .inr ⟨rfl, h, ha⟩⟩

/-- Linear forms vanishing at the point are multiplied by positive numbers before the end and off
the unit ball. -/
theorem exists_apply_shrinkBall (hR : 1 < R) (hs : s ∈ Icc (0 : ℝ) 1) {ℓ : E →ₗ[ℝ] ℝ}
    (hℓ : ℓ a = 0) (q : E) : ∃ t : ℝ, 0 ≤ t ∧ ℓ (shrinkBall a R s q) = t * ℓ q ∧
      (s < 1 ∨ 1 < ‖q‖ → 0 < t) := by
  refine ⟨1 - s * shrinkWeight R ‖q‖, ?_, ?_, fun h => ?_⟩
  · have := mul_le_one₀ hs.2 (shrinkWeight_nonneg R ‖q‖) (shrinkWeight_le_one _ _)
    linarith
  · simp only [shrinkBall, map_add, map_smul, map_sub, hℓ, smul_eq_mul]
    ring
  · rcases h with h | h
    · have := mul_le_of_le_one_right hs.1 (shrinkWeight_le_one R ‖q‖)
      linarith
    · have h1 := shrinkWeight_lt_one hR h
      have := mul_le_of_le_one_left (shrinkWeight_nonneg R ‖q‖) hs.2
      linarith

end DefectTQFT.FRS

end
