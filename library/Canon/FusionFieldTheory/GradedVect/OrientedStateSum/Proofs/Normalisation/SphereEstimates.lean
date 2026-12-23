/-
Estimates for spheres that move along moving intervals.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.BirthHeight

/-!
# Estimates for moving spheres

The sphere round the centre of the birth moves to the unit sphere, and so does that round the
opposite point; all the while their points stay off the intervals of the first two directions,
which move along straight segments.

## Main results

* `FusionFieldTheory.Normalisation.small_sphere_avoid`: the small sphere beyond the slice.
* `FusionFieldTheory.Normalisation.large_sphere_avoid`: the large sphere.
-/

open scoped ContDiff

noncomputable section

namespace FusionFieldTheory.Normalisation

/-- The coordinates round a point of the first axis are at most the distance from it. -/
theorem sq_coord_le (p : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    (p 0 - c) ^ 2 ≤ ‖p - c • birthCentre‖ ^ 2 ∧ p 1 ^ 2 ≤ ‖p - c • birthCentre‖ ^ 2 := by
  have h := fun i => pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (p - c • birthCentre) i) 2
  constructor
  · simpa [birthCentre] using h 0
  · simpa [birthCentre] using h 1

/-- The small sphere, growing to the unit sphere, stays beyond the slice and inside. -/
theorem small_sphere_avoid {μ ε : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hε4 : ε ≤ 1 / 4)
    {p : EuclideanSpace ℝ (Fin 3)}
    (h : ‖p - (1 - μ) • birthCentre‖ ^ 2 < (1 - μ) * (1 / 36 + 1 / 100) + μ * (1 + ε)) :
    ‖p‖ ≤ 3 ∧
    ((1 - μ) * (-7 + 1 / 100) + μ * (-4 + ε) < p 1 ∧
      p 1 < (1 - μ) * (7 - 1 / 100) + μ * (4 - ε)) ∧
    ((1 - μ) * (1 / 4 + 1 / 100) + μ * (-4 + ε) < p 0 ∧
      p 0 < (1 - μ) * (7 - 1 / 100) + μ * (4 - ε)) := by
  obtain ⟨hμ0, hμ1⟩ := hμ
  obtain ⟨h0, h1⟩ := sq_coord_le p (1 - μ)
  have hμε : μ * ε ≤ μ / 4 := by nlinarith
  have hn : ‖p - (1 - μ) • birthCentre‖ < 3 / 2 := by
    nlinarith [norm_nonneg (p - (1 - μ) • birthCentre)]
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · have hu : ‖(1 - μ) • birthCentre‖ ≤ 1 := by
      simp [birthCentre, norm_smul, abs_of_nonneg (sub_nonneg.2 hμ1)]
      linarith
    have := norm_add_le (p - (1 - μ) • birthCentre) ((1 - μ) • birthCentre)
    rw [sub_add_cancel] at this
    linarith
  · nlinarith
  · nlinarith
  · by_contra hc
    push Not at hc
    have h2 : (37 / 50 : ℝ) + 301 / 100 * μ ≤ (1 - μ) - p 0 := by nlinarith
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    nlinarith
  · nlinarith

/-- The large sphere, shrinking to the unit sphere, stays inside. -/
theorem large_sphere_avoid {μ ε : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hε4 : ε ≤ 1 / 4)
    {p : EuclideanSpace ℝ (Fin 3)}
    (h : ‖p + (1 - μ) • birthCentre‖ ^ 2 < (1 - μ) * (9 + 1 / 100) + μ * (1 + ε)) :
    ‖p‖ ≤ 5 ∧ ∀ i : Fin 3,
      (1 - μ) * (-7 + 1 / 100) + μ * (-4 + ε) < p i ∧
        p i < (1 - μ) * (7 - 1 / 100) + μ * (4 - ε) := by
  obtain ⟨hμ0, hμ1⟩ := hμ
  have hμε : μ * ε ≤ μ / 4 := by nlinarith
  have hn : ‖p + (1 - μ) • birthCentre‖ < 31 / 10 - μ / 10 := by
    by_contra hc
    have h3 := pow_le_pow_left₀ (by linarith) (not_lt.1 hc) 2
    nlinarith
  have hu : ‖(1 - μ) • birthCentre‖ = 1 - μ := by
    simp [birthCentre, norm_smul, abs_of_nonneg (sub_nonneg.2 hμ1)]
  have hp : ‖p‖ < 31 / 10 - μ / 10 + (1 - μ) := by
    have := norm_sub_le (p + (1 - μ) • birthCentre) ((1 - μ) • birthCentre)
    rw [add_sub_cancel_right, hu] at this
    linarith
  refine ⟨by linarith, fun i => ?_⟩
  obtain ⟨h1, h2⟩ := abs_le.1 ((PiLp.norm_apply_le p i).trans hp.le)
  constructor <;> nlinarith

end FusionFieldTheory.Normalisation
