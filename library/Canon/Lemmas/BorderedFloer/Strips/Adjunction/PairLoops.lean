/-
The defects of squares and of diagonals for pairs of ray paths.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.RayPairs

/-!
# Loops of pairs of paths

For the difference of two paths at two times, the change round a square containing the two times
of arrival at the origin, and the change along the diagonal less that along the sides below it,
are signs of differences of the four directions.

## Main results

* `BorderedFloer.Strips.Adjunction.IsRayPath.square`: the loop round a square.
* `BorderedFloer.Strips.Adjunction.IsRayPath.diagonal`,
  `BorderedFloer.Strips.Adjunction.IsRayPath.diagonal_of_lt`: the defect of a diagonal.
-/

open Set Complex ContinuousLog
open scoped Real

noncomputable section

namespace BorderedFloer.Strips.Adjunction

variable {P Q : ℝ → ℂ} {a c b a' c' b' A B C D : ℝ}

/-- The first end of a ray path in polar form. -/
theorem IsRayPath.apply_left (h : IsRayPath P a c b A C) :
    P a = ‖P a‖ * exp ((A : ℂ) * I) :=
  h.before a (left_mem_Icc.2 h.inside.1.le)

/-- The last end of a ray path in polar form. -/
theorem IsRayPath.apply_right (h : IsRayPath P a c b A C) :
    P b = ‖P b‖ * exp ((C : ℂ) * I) :=
  h.after b (right_mem_Icc.2 h.inside.2.le)

/-- **The square of two arrivals.**  The argument of `P t - Q t'` changes round the square by a
count of signs of the differences of the directions. -/
theorem IsRayPath.square (hP : IsRayPath P a c b A C) (hQ : IsRayPath Q a' c' b' B D)
    (hAB : Apart A B) (hAD : Apart A D) (hCB : Apart C B) (hCD : Apart C D) :
    ∃ h₀ h₁ v₀ v₁ : ℝ,
      HasArgChange (fun t => P t - Q a') a b h₀ ∧ HasArgChange (fun t => P t - Q b') a b h₁ ∧
      HasArgChange (fun t => P a - Q t) a' b' v₀ ∧ HasArgChange (fun t => P b - Q t) a' b' v₁ ∧
      h₀ + v₁ - v₀ - h₁ =
        π * (side (B - C) - side (B - A) - side (D - C) + side (D - A)) := by
  have e1 := hP.edge_fst hQ.norm_left hAB hCB
  have e2 := hP.edge_fst hQ.norm_right hAD hCD
  have e3 := hQ.edge_snd hP.norm_left hAB hAD
  have e4 := hQ.edge_snd hP.norm_right hCB hCD
  rw [← hQ.apply_left] at e1
  rw [← hQ.apply_right] at e2
  rw [← hP.apply_left] at e3
  rw [← hP.apply_right] at e4
  exact ⟨_, _, _, _, e1, e2, e3, e4, by ring⟩

variable {Y : Type*} [TopologicalSpace Y] {K : Set Y} {p q : Y → ℂ} {y₀ y₁ : Y}

/-- **A diagonal on which the first path dominates.**  A logarithm of the difference on a set
joining the two ends changes by the sides below the diagonal and a count of signs. -/
theorem IsRayPath.diagonal (hP : IsRayPath P a c b A C) (hQ : IsRayPath Q a c b B D)
    (hAB : Apart A B) (hCB : Apart C B) (hCD : Apart C D)
    (hp : ContinuousOn p K) (hq : ContinuousOn q K)
    (hslit : ∀ y ∈ K, 1 - exp (q y - p y) ∈ slitPlane)
    (hPa : exp (p y₀) = P a ∧ (p y₀).im = A) (hPb : exp (p y₁) = P b ∧ (p y₁).im = C)
    (hQa : exp (q y₀) = Q a ∧ (q y₀).im = B) (hQb : exp (q y₁) = Q b ∧ (q y₁).im = D) :
    ∃ (L : Y → ℂ) (h₀ v₁ : ℝ), ContinuousOn L K ∧
      (∀ y ∈ K, exp (p y) - exp (q y) = exp (L y)) ∧
      HasArgChange (fun t => P t - Q a) a b h₀ ∧ HasArgChange (fun t => P b - Q t) a b v₁ ∧
      (L y₁).im - (L y₀).im = h₀ + v₁ + π * (side (B - A) - side (B - C)) := by
  have e1 := hP.edge_fst hQ.norm_left hAB hCB
  have e4 := hQ.edge_snd hP.norm_right hCB hCD
  rw [← hQ.apply_left] at e1
  rw [← hP.apply_right] at e4
  refine ⟨fun y => p y + log (1 - exp (q y - p y)), _, _,
    hp.add ((continuousOn_const.sub (continuous_exp.comp_continuousOn (hq.sub hp))).clog hslit),
    fun y hy => (exp_log_sub (hslit y hy)).symm, e1, e4, ?_⟩
  simp only [im_log_sub, hPa.2, hPb.2, hQa.2, hQb.2, ← norm_exp, hPa.1, hPb.1, hQa.1, hQb.1]
  ring

/-- **A diagonal on which the second path dominates.** -/
theorem IsRayPath.diagonal_of_lt (hP : IsRayPath P a c b A C) (hQ : IsRayPath Q a c b B D)
    (hAB : Apart A B) (hCB : Apart C B) (hCD : Apart C D)
    (hp : ContinuousOn p K) (hq : ContinuousOn q K)
    (hlt : ∀ y ∈ K, (p y).re < (q y).re) (hy₀ : y₀ ∈ K) (hy₁ : y₁ ∈ K)
    (hPa : exp (p y₀) = P a ∧ (p y₀).im = A) (hPb : exp (p y₁) = P b ∧ (p y₁).im = C)
    (hQa : exp (q y₀) = Q a ∧ (q y₀).im = B) (hQb : exp (q y₁) = Q b ∧ (q y₁).im = D) :
    ∃ (L : Y → ℂ) (h₀ v₁ : ℝ), ContinuousOn L K ∧
      (∀ y ∈ K, exp (p y) - exp (q y) = exp (L y)) ∧
      HasArgChange (fun t => P t - Q a) a b h₀ ∧ HasArgChange (fun t => P b - Q t) a b v₁ ∧
      (L y₁).im - (L y₀).im = h₀ + v₁ + π * (side (D - C) - side (B - C)) := by
  have e1 := hP.edge_fst hQ.norm_left hAB hCB
  have e4 := hQ.edge_snd hP.norm_right hCB hCD
  rw [← hQ.apply_left] at e1
  rw [← hP.apply_right] at e4
  have hsmall : ∀ y ∈ K, ‖exp (p y - q y)‖ < 1 := fun y hy => by
    rw [norm_exp, Real.exp_lt_one_iff, sub_re]
    linarith [hlt y hy]
  have hsl : ∀ y ∈ K, 1 - exp (p y - q y) ∈ slitPlane := fun y hy =>
    one_sub_mem_slitPlane (hsmall y hy)
  refine ⟨fun y => q y + π * I + log (1 - exp (p y - q y)), _, _,
    (hq.add continuousOn_const).add
      ((continuousOn_const.sub (continuous_exp.comp_continuousOn (hp.sub hq))).clog hsl),
    fun y hy => ?_, e1, e4, ?_⟩
  · rw [exp_add, exp_log (slitPlane_ne_zero (hsl y hy)), exp_add, exp_pi_mul_I]
    have : exp (q y) * exp (p y - q y) = exp (p y) := by rw [← exp_add, add_sub_cancel]
    linear_combination -this
  · have k0 := im_log_sub_of_lt (hlt y₀ hy₀) (by rwa [hPa.2, hQa.2])
    have k1 := im_log_sub_of_lt (hlt y₁ hy₁) (by rwa [hPb.2, hQb.2])
    rw [k0, k1]
    simp only [hPa.2, hPb.2, hQa.2, hQb.2, ← norm_exp, hPa.1, hPb.1, hQa.1, hQb.1]
    ring

end BorderedFloer.Strips.Adjunction
