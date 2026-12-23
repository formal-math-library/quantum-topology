import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Configuration

/-!
# Turning the corner of a cancelling pair round

The standard cubic near its minimum and the cubic read backwards near its minimum are the ends of
the cubics with minimum `-1` at `c`, `c` running from one to minus one.  The intervals of the
corner, moved linearly from those of the pair to those of the pair read backwards, stay good:
over the outer two the profile is above the middle level, over the cut below it, and between the
outer two it has no other critical point.

## Main definitions

* `CobordismGeneral.Generation.turnedProfile c`, `turnedLo c`, `turnedHi c`.

## Main results

* `turnedProfile_end`, `turnedProfile_cut`, `eq_of_turnedProfile_critical`.
-/

open CobordismLow CobordismLow.Sites
open scoped ContDiff

noncomputable section

namespace CobordismGeneral.Generation

/-- The cubic with minimum `-1` at `c` and third derivative `3 * c`. -/
def turnedProfile (c X : ℝ) : ℝ := -1 + 3 * (X - c) ^ 2 / 2 + c * (X - c) ^ 3 / 2

/-- At one it is the standard cubic. -/
theorem turnedProfile_one (X : ℝ) : turnedProfile 1 X = pairProfile 0 X := by
  simp only [turnedProfile, pairProfile]
  ring

/-- At minus one it is the standard cubic read backwards. -/
theorem turnedProfile_neg_one (X : ℝ) : turnedProfile (-1) X = pairProfile 0 (-X) := by
  simp only [turnedProfile, pairProfile]
  ring

/-- The profiles are smooth in the time and the parameter. -/
theorem contDiff_turnedProfile : ContDiff ℝ ∞ fun z : ℝ × ℝ ↦ turnedProfile z.2 z.1 := by
  unfold turnedProfile
  fun_prop

/-- The derivative of the profiles. -/
theorem hasDerivAt_turnedProfile (c X : ℝ) :
    HasDerivAt (turnedProfile c) (3 * (X - c) * (1 + c * (X - c) / 2)) X := by
  have h := (hasDerivAt_id' X).sub_const c
  exact ((((h.pow 2).const_mul 3).div_const 2).const_add (-1)).add
    (((h.pow 3).const_mul c).div_const 2) |>.congr_deriv (by norm_num; ring)

/-- The lower ends of the intervals of the turned corner. -/
def turnedLo (c : ℝ) : Fin 4 → ℝ :=
  ![-9 / 2 + c / 2, -37 / 16 + 27 / 16 * c, -1 / 128 - 3 / 128 * c, 27 / 16 + 21 / 16 * c]

/-- The upper ends of the intervals of the turned corner. -/
def turnedHi (c : ℝ) : Fin 4 → ℝ :=
  ![-7 / 2 + c / 2, -27 / 16 + 21 / 16 * c, 1 / 128 - 3 / 128 * c, 37 / 16 + 27 / 16 * c]

variable {c X : ℝ}

/-- The intervals do not degenerate. -/
theorem turnedLo_lt_turnedHi (h₁ : -1 ≤ c) (h₂ : c ≤ 1) (v : Fin 4) :
    turnedLo c v < turnedHi c v := by
  fin_cases v <;> simp [turnedLo, turnedHi] <;> linarith

/-- Their lower ends increase. -/
theorem monotone_turnedLo (h₁ : -1 ≤ c) (h₂ : c ≤ 1) : Monotone (turnedLo c) :=
  monotone_quad (by linarith) (by linarith) (by linarith)

/-- Their upper ends increase. -/
theorem monotone_turnedHi (h₁ : -1 ≤ c) (h₂ : c ≤ 1) : Monotone (turnedHi c) :=
  monotone_quad (by linarith) (by linarith) (by linarith)

/-- At one the intervals are those of the pair: the lower ends. -/
theorem turnedLo_one : turnedLo 1 = ![-4, -5 / 8, -1 / 32, 3] := by
  funext v
  fin_cases v <;> norm_num [turnedLo]

/-- At one the intervals are those of the pair: the upper ends. -/
theorem turnedHi_one : turnedHi 1 = ![-3, -3 / 8, -1 / 64, 4] := by
  funext v
  fin_cases v <;> norm_num [turnedHi]

/-- Over the outer intervals of the corner the profile is above the middle level. -/
theorem turnedProfile_end (h₁ : -1 ≤ c) (h₂ : c ≤ 1) {v : Fin 4} (hv : v = 1 ∨ v = 3)
    (hX : X ∈ Set.Icc (turnedLo c v) (turnedHi c v)) : 1 / 8 ≤ turnedProfile c X := by
  have key : ∀ Y : ℝ, 11 / 8 ≤ |Y| → -13 / 8 ≤ c * Y →
      1 / 8 ≤ -1 + 3 * Y ^ 2 / 2 + c * Y ^ 3 / 2 := fun Y hY hc ↦ by
    have hsq : 121 / 64 ≤ Y ^ 2 := by
      nlinarith [sq_abs Y]
    nlinarith
  refine key (X - c) ?_ ?_
  · rcases hv with rfl | rfl <;> obtain ⟨hl, hh⟩ := hX <;>
      simp [turnedLo, turnedHi] at hl hh
    · exact le_trans (by linarith) (neg_le_abs _)
    · exact le_trans (by linarith) (le_abs_self _)
  · rcases hv with rfl | rfl <;> obtain ⟨hl, hh⟩ := hX <;>
      simp [turnedLo, turnedHi] at hl hh <;> nlinarith

/-- Over the cut the profile is below the middle level. -/
theorem turnedProfile_cut (h₁ : -1 ≤ c) (h₂ : c ≤ 1)
    (hX : X ∈ Set.Icc (turnedLo c 2) (turnedHi c 2)) : turnedProfile c X ≤ 1 / 16 := by
  obtain ⟨hl, hh⟩ := hX
  simp [turnedLo, turnedHi] at hl hh
  -- in `u = |c|`: the distance to the minimum and its product with `c` are at most linear
  have key : ∀ u Y : ℝ, 0 ≤ u → u ≤ 1 → |Y| ≤ (131 * u + 1) / 128 →
      ∀ g, g ≤ (u - 131 * u ^ 2) / 128 →
      -1 + Y ^ 2 * (3 / 2 + g / 2) ≤ 1 / 16 := fun u Y h0 h1 hY g hg ↦ by
    have hsq : Y ^ 2 ≤ ((131 * u + 1) / 128) ^ 2 := sq_le_sq' (abs_le.1 hY).1 (abs_le.1 hY).2
    have hpos : 0 ≤ 3 / 2 + (u - 131 * u ^ 2) / 256 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hsq hpos, sq_nonneg Y, mul_nonneg h0 (sub_nonneg.2 h1),
      mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h1)]
  have := key |c| (X - c) (abs_nonneg c) (abs_le.2 ⟨h₁, h₂⟩) ?_ (c * (X - c)) ?_
  · unfold turnedProfile
    linarith [show (X - c) ^ 2 * (3 / 2 + c * (X - c) / 2) =
      3 * (X - c) ^ 2 / 2 + c * (X - c) ^ 3 / 2 by ring]
  · rcases le_total 0 c with h | h
    · rw [abs_of_nonneg h, abs_le]; constructor <;> linarith
    · rw [abs_of_nonpos h, abs_le]; constructor <;> linarith
  · rcases le_total 0 c with h | h
    · rw [abs_of_nonneg h]; nlinarith
    · rw [abs_of_nonpos h]; nlinarith

/-- Between the outer intervals the minimum is the only critical point. -/
theorem eq_of_turnedProfile_critical (h₁ : -1 ≤ c) (h₂ : c ≤ 1)
    (hX : X ∈ Set.Ioo (turnedLo c 1) (turnedHi c 3)) (hd : deriv (turnedProfile c) X = 0) :
    X = c ∧ turnedProfile c X = -1 := by
  obtain ⟨hl, hh⟩ := hX
  simp [turnedLo, turnedHi] at hl hh
  rw [(hasDerivAt_turnedProfile c X).deriv] at hd
  have hpos : 0 < 1 + c * (X - c) / 2 := by
    rcases le_total 0 c with h | h
    · nlinarith [mul_nonneg h (sub_nonneg.2 hl.le),
        mul_nonneg (sub_nonneg.2 h₂) (show 0 ≤ 26 - 11 * c by linarith)]
    · nlinarith [mul_nonneg (neg_nonneg.2 h) (sub_nonneg.2 hh.le),
        mul_nonneg (neg_le_iff_add_nonneg'.1 h₁) (show 0 ≤ 26 + 11 * c by linarith)]
  obtain rfl : X = c := by
    rcases mul_eq_zero.1 hd with h | h
    · linarith
    · linarith
  simp [turnedProfile]

end CobordismGeneral.Generation
