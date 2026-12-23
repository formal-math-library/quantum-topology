/-
Relations between the half twist of the pair of pants and the turns of its holes.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.Motion.Elementary

/-!
# The half twist and the turns of the holes

The half twist of the standard pair of pants carries the turns of one hole to those of the other
one, and turns of different holes commute.  So every word in these homeomorphisms of the plane has a
normal form.

## Main results

* `AdditionalLemmas.Lego.halfTwistHomeo_mul_holeTurn`: the half twist exchanges the turns.
* `AdditionalLemmas.Lego.exists_pantsNormalForm`: the normal form.
-/

open Metric Set Complex Surface.Planar BordismPresentation.GenusZero

noncomputable section

namespace AdditionalLemmas.Lego

/-- The turn by the angle `θ` of the collar of the hole about `a`. -/
def holeTurn (a : ℂ) (θ : ℝ) : ℂ ≃ₜ ℂ :=
  turnHomeo a θ (1 / 2) (3 / 5)

variable {a b : ℂ}

/-- Turns of one hole commute. -/
theorem holeTurn_mul (a : ℂ) (θ φ : ℝ) : holeTurn a θ * holeTurn a φ = holeTurn a (θ + φ) :=
  turnHomeo_mul a θ φ _ _

/-- A turn is the identity off the collar. -/
theorem holeTurn_of_ge {θ : ℝ} {z : ℂ} (hz : 3 / 5 ≤ ‖z - a‖) : holeTurn a θ z = z :=
  turn_of_ge (by norm_num) hz

/-- A turn keeps the distance from the centre. -/
theorem norm_holeTurn_sub (a : ℂ) (θ : ℝ) (z : ℂ) : ‖holeTurn a θ z - a‖ = ‖z - a‖ :=
  norm_turn_sub a θ _ _ z

/-- Turns of different holes commute. -/
theorem commute_holeTurn (hab : 6 / 5 ≤ ‖a - b‖) (θ φ : ℝ) :
    Commute (holeTurn a θ) (holeTurn b φ) := by
  refine Homeomorph.ext fun z => ?_
  change holeTurn a θ (holeTurn b φ z) = holeTurn b φ (holeTurn a θ z)
  have key : ∀ {w : ℂ}, ‖w - a‖ < 3 / 5 → 3 / 5 ≤ ‖w - b‖ := fun {w} h => by
    have := norm_sub_le_norm_sub_add_norm_sub a w b
    rw [norm_sub_rev a w] at this
    linarith
  rcases lt_or_ge ‖z - a‖ (3 / 5) with h | h
  · rw [holeTurn_of_ge (key h), holeTurn_of_ge (a := b) (key (by rwa [norm_holeTurn_sub]))]
  · rw [holeTurn_of_ge h]
    refine holeTurn_of_ge (not_lt.1 fun h' => h.not_gt ?_)
    have := key h'
    rw [norm_holeTurn_sub] at this
    rwa [holeTurn_of_ge this] at h'

/-- The half turn of the disc exchanges the turns of the holes. -/
theorem turnHomeo_mul_holeTurn (ha : ‖a‖ = 1) (θ : ℝ) :
    turnHomeo 0 Real.pi (8 / 5) 2 * holeTurn a θ =
      holeTurn (-a) θ * turnHomeo 0 Real.pi (8 / 5) 2 := by
  refine Homeomorph.ext fun z => ?_
  change turn 0 Real.pi (8 / 5) 2 (turn a θ _ _ z) = turn (-a) θ _ _ (turn 0 Real.pi (8 / 5) 2 z)
  have hnear : ∀ {w : ℂ}, ‖w - a‖ < 3 / 5 → ‖w‖ ≤ 8 / 5 := fun {w} h => by
    have := norm_add_le (w - a) a
    rw [sub_add_cancel] at this
    linarith
  rcases lt_or_ge ‖z - a‖ (3 / 5) with h | h
  · rw [turn_pi_of_le (hnear (by rwa [norm_turn_sub])), turn_pi_of_le (hnear h), turn, turn,
      show -z - -a = -(z - a) by ring, norm_neg]
    ring
  · have e1 : turn a θ (1 / 2) (3 / 5) z = z := turn_of_ge (by norm_num) h
    rw [e1]
    refine (turn_of_ge (by norm_num) ?_).symm
    rcases le_total ‖z‖ (8 / 5) with h' | h'
    · rwa [turn_pi_of_le h', show -z - -a = -(z - a) by ring, norm_neg]
    · have h1 := norm_turn_sub 0 Real.pi (8 / 5) 2 z
      rw [sub_zero, sub_zero] at h1
      have h2 := norm_sub_norm_le (turn 0 Real.pi (8 / 5) 2 z) (-a)
      rw [norm_neg, ha, h1] at h2
      linarith

/-- **The half twist exchanges the turns of the holes.** -/
theorem halfTwistHomeo_mul_holeTurn (ha : a = 1 ∨ a = -1) (θ : ℝ) :
    halfTwistHomeo * holeTurn a θ = holeTurn (-a) θ * halfTwistHomeo := by
  have h1 : ‖(1 : ℂ) - -1‖ = 2 := by norm_num
  have h2 : ‖(-1 : ℂ) - 1‖ = 2 := by norm_num
  have e : halfTwistHomeo = turnHomeo 0 Real.pi (8 / 5) 2 *
      (holeTurn (-1) (-Real.pi) * holeTurn 1 (-Real.pi)) := rfl
  have hc : Commute (holeTurn (-1) (-Real.pi) * holeTurn 1 (-Real.pi)) (holeTurn a θ) := by
    have hself : ∀ c φ, Commute (holeTurn c φ) (holeTurn c θ) := fun c φ => by
      rw [commute_iff_eq, holeTurn_mul, holeTurn_mul, add_comm]
    rcases ha with rfl | rfl
    · exact (commute_holeTurn (by rw [h2]; norm_num) _ _).mul_left (hself _ _)
    · exact (hself _ _).mul_left (commute_holeTurn (by rw [h1]; norm_num) _ _)
  rw [e, mul_assoc, hc.eq, ← mul_assoc,
    turnHomeo_mul_holeTurn (by rcases ha with rfl | rfl <;> simp), mul_assoc]

/-- **Normal form.**  A word in the half twist and the full turns of the holes is a power of the
half twist after powers of the turns. -/
theorem exists_pantsNormalForm {w : ℂ ≃ₜ ℂ} (hw : w ∈ Subgroup.closure
    {halfTwistHomeo, holeTurn (-1) (2 * Real.pi), holeTurn 1 (2 * Real.pi)}) :
    ∃ n i j : ℤ, w = halfTwistHomeo ^ n * holeTurn (-1) (2 * Real.pi) ^ i *
      holeTurn 1 (2 * Real.pi) ^ j := by
  set σ := halfTwistHomeo
  set s := holeTurn (-1) (2 * Real.pi)
  set t := holeTurn 1 (2 * Real.pi)
  have hst : Commute s t := commute_holeTurn (by norm_num) _ _
  have h1 : SemiconjBy σ s t := by
    simpa [SemiconjBy] using halfTwistHomeo_mul_holeTurn (a := -1) (.inr rfl) (2 * Real.pi)
  have h2 : SemiconjBy σ t s := halfTwistHomeo_mul_holeTurn (.inl rfl) (2 * Real.pi)
  induction hw using Subgroup.closure_induction_right with
  | one => exact ⟨0, 0, 0, by simp⟩
  | mul_right x hx y hy ih =>
    obtain ⟨n, i, j, rfl⟩ := ih
    rcases hy with rfl | rfl | rfl
    · refine ⟨n + 1, j, i, ?_⟩
      rw [mul_assoc, ← (h1.zpow_right j).eq, ← mul_assoc, mul_assoc _ (s ^ i),
        ← (h2.zpow_right i).eq, ← mul_assoc, ← zpow_add_one, mul_assoc, mul_assoc,
        (hst.zpow_zpow j i).eq]
    · exact ⟨n, i + 1, j, by rw [mul_assoc, ← (hst.zpow_right j).eq, ← mul_assoc,
        mul_assoc _ (s ^ i), ← zpow_add_one]⟩
    · exact ⟨n, i, j + 1, by rw [zpow_add_one, mul_assoc]⟩
  | mul_inv_cancel x hx y hy ih =>
    obtain ⟨n, i, j, rfl⟩ := ih
    rcases hy with rfl | rfl | rfl
    · refine ⟨n - 1, j, i, ?_⟩
      rw [mul_assoc, ← (h2.zpow_right j).inv_symm_left.eq, ← mul_assoc, mul_assoc _ (s ^ i),
        ← (h1.zpow_right i).inv_symm_left.eq, ← mul_assoc, ← zpow_sub_one, mul_assoc, mul_assoc,
        (hst.zpow_zpow j i).eq]
    · exact ⟨n, i - 1, j, by rw [mul_assoc, ← (hst.inv_left.zpow_right j).eq, ← mul_assoc,
        mul_assoc _ (s ^ i), ← zpow_sub_one]⟩
    · exact ⟨n, i, j - 1, by rw [zpow_sub_one, mul_assoc]⟩

end AdditionalLemmas.Lego
