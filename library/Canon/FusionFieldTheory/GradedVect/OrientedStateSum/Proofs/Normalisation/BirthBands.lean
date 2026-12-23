/-
The bands of the birth of a sphere.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.BirthCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.BirthHeight
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SphereEstimates

/-!
# The bands of the birth

The part of the birth beyond the slice fits a band to the ball below the unit sphere, the height
of the birth one to the unbent height, and this one, shrinking, to the unit sphere alone.

## Main definitions

* `FusionFieldTheory.Normalisation.shortFamily`, `FusionFieldTheory.Normalisation.shrinkFamily`:
  the two moving spheres.

## Main results

* `FusionFieldTheory.Normalisation.isBand_short`, `FusionFieldTheory.Normalisation.isBand_birth`,
  `FusionFieldTheory.Normalisation.isBand_shrink`: the three bands.
* `FusionFieldTheory.Normalisation.shortFamily_zero_eventuallyEq`: the start of the first band is
  the birth.
-/

open Set Filter HigherBord
open scoped ContDiff Topology

noncomputable section

namespace FusionFieldTheory.Normalisation

open Handles.Tower (levelIntervals chainIntervals)

/-- The height with a round well whose centre moves from `birthCentre` to the origin as `μ` runs
from `0` to `1`, while its bottom sinks from `1` to `-1`. It ends as `‖p‖ ^ 2 - 1`. -/
def shortFamily (μ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖p - (1 - μ) • birthCentre‖ ^ 2 + (1 - 2 * μ)

/-- The height with a round well whose centre moves from `-birthCentre` to the origin as `μ` runs
from `0` to `1`, while its bottom sinks from `0` to `-1`. It ends as `‖p‖ ^ 2 - 1`. -/
def shrinkFamily (μ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖p + (1 - μ) • birthCentre‖ ^ 2 - μ

/-- The first moving sphere is smooth. -/
theorem contDiff_shortFamily :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => shortFamily p.1 p.2 :=
  ((contDiff_snd.sub (((contDiff_const (c := (1 : ℝ))).sub contDiff_fst).smul
    contDiff_const)).norm_sq ℝ).add
      ((contDiff_const (c := (1 : ℝ))).sub (contDiff_const.mul contDiff_fst))

/-- The second moving sphere is smooth. -/
theorem contDiff_shrinkFamily :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => shrinkFamily p.1 p.2 :=
  ((contDiff_snd.add (((contDiff_const (c := (1 : ℝ))).sub contDiff_fst).smul
    contDiff_const)).norm_sq ℝ).sub contDiff_fst

/-- The first moving sphere at its start is the birth near the points beyond the slice. -/
theorem shortFamily_zero_eventuallyEq {z : EuclideanSpace ℝ (Fin 3)}
    (h : shortFamily 0 z < 37 / 36 + birthRadius ∨
      birthHeight 1 z < 37 / 36 + birthRadius ∧ 1 / 4 - birthRadius < z 0) :
    shortFamily 0 =ᶠ[𝓝 z] birthHeight 1 := by
  have hT : ∀ p, shortFamily 0 p = ‖p - birthCentre‖ ^ 2 + 1 := fun p => by
    simp [shortFamily]
  rw [show shortFamily 0 = _ from funext hT]
  norm_num [birthRadius] at h
  rcases h with h | ⟨h, hx⟩
  · rw [hT] at h
    have hin : ‖z - birthCentre‖ < 1 / 4 := by nlinarith [norm_nonneg (z - birthCentre)]
    have hb : birthHeight 1 z < 17 / 16 := by
      rw [birthHeight, birthBump.one_of_mem_closedBall
        (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hin.le), norm_add_centre_sq]
      linarith
    rcases birthHeight_one_cases hb with ⟨-, hl⟩ | ⟨he, -, -⟩
    · obtain ⟨hc, -⟩ := sq_coord_le z 1
      rw [one_smul] at hc
      nlinarith
    · exact he.symm
  · rcases birthHeight_one_cases (q := z) (by linarith) with ⟨-, hl⟩ | ⟨he, -, -⟩
    · linarith
    · exact he.symm

/-- **From the short face to the ball.** -/
theorem isBand_short {s ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (hs : s + ε < -1)
    {hts : Monotone ![s, 0]} {hts₂ : Monotone ![(1 / 4 : ℝ), 37 / 36]} :
    IsBand shortFamily (upperIntervals ![1 / 4, 37 / 36] hts₂)
      (chainIntervals ![s, 0] hts hε) := by
  refine ⟨3, fun μ hμ p h1 h2 => ?_⟩
  change (1 - μ) * (1 / 4 - 1 / 100) + μ * (s - ε) < _ at h1
  change _ < (1 - μ) * (37 / 36 + 1 / 100) + μ * (0 + ε) at h2
  rw [shortFamily] at h1 h2
  obtain ⟨hp, hp1, hp0⟩ := small_sphere_avoid hμ hε4 (p := p) (by nlinarith [hμ.1, hμ.2])
  refine ⟨hp, fun i hi j => ?_, fun j ha hb => ?_⟩
  · fin_cases i
    · fin_cases j
      · exact Or.inr (show (1 - μ) * (-7 + 1 / 100) + μ * (-4 + ε) < p 1 from hp1.1)
      · exact Or.inl (show p 1 < (1 - μ) * (7 - 1 / 100) + μ * (4 - ε) from hp1.2)
    · fin_cases j
      · exact Or.inr (show (1 - μ) * (1 / 4 + 1 / 100) + μ * (-4 + ε) < p 0 from hp0.1)
      · exact Or.inl (show p 0 < (1 - μ) * (7 - 1 / 100) + μ * (4 - ε) from hp0.2)
    · exact absurd rfl hi
  · have hn := sq_nonneg ‖p - (1 - μ) • birthCentre‖
    rw [show shortFamily μ = fun z => ‖z + -((1 - μ) • birthCentre)‖ ^ 2 + (1 - 2 * μ) from
      funext fun z => by rw [shortFamily, sub_eq_add_neg]]
    refine fderiv_norm_sq_add_ne_zero _ (fun h0 => ?_) _
    rw [← sub_eq_add_neg] at h0
    rw [shortFamily, h0, norm_zero, zero_pow two_ne_zero, zero_add] at ha hb
    fin_cases j
    · change _ ≤ (1 - μ) * (1 / 4 + 1 / 100) + μ * (s + ε) at hb
      linarith [lerp_lt_lerp (φ := μ) hμ.1 hμ.2
        (show (1 / 4 + 1 / 100 : ℝ) < 1 by norm_num) hs]
    · change (1 - μ) * (37 / 36 - 1 / 100) + μ * (0 - ε) ≤ _ at ha
      linarith [lerp_lt_lerp (φ := μ) hμ.1 hμ.2
        (show (1 : ℝ) < 37 / 36 - 1 / 100 by norm_num) (show (-1 : ℝ) < 0 - ε by linarith)]

/-- **From the height of the birth to the unbent height.** -/
theorem isBand_birth {hts : Monotone ![(1 / 4 : ℝ), 9]} :
    IsBand (fun μ => birthHeight (1 - μ)) (birthIntervals ![1 / 4, 9] hts)
      (birthIntervals ![1 / 4, 9] hts) := by
  refine ⟨5, fun μ hμ p h1 h2 => ?_⟩
  change _ < (1 - μ) * (9 + 1 / 100) + μ * (9 + 1 / 100) at h2
  have hp := norm_le_of_birthHeight_le (s := 1 - μ) (q := p) (by linarith)
  refine ⟨hp, fun i hi j => ?_, fun j ha hb => ?_⟩
  · simp only [movingLow, movingHigh, ← add_mul, sub_add_cancel, one_mul]
    fin_cases i
    · exact (outer_avoid hp 1).2 j
    · exact (outer_avoid hp 0).2 j
    · exact absurd rfl hi
  · simp only [movingLow, movingHigh, ← add_mul, sub_add_cancel, one_mul] at ha hb
    have hst : 1 - μ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 hμ.2, sub_le_self _ hμ.1⟩
    fin_cases j
    · change 1 / 4 - 1 / 100 ≤ _ at ha
      change _ ≤ 1 / 4 + (1 / 100 : ℝ) at hb
      exact fderiv_birthHeight_ne_zero hst (by linarith) (Or.inl (by linarith))
    · change 9 - 1 / 100 ≤ _ at ha
      change _ ≤ 9 + (1 / 100 : ℝ) at hb
      exact fderiv_birthHeight_ne_zero hst (by linarith) (Or.inr (by linarith))

/-- **From the unbent height to the unit sphere alone.** -/
theorem isBand_shrink {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) {hts : Monotone ![(1 / 4 : ℝ), 9]}
    {h0 : Monotone ![(0 : ℝ), 0]} :
    IsBand shrinkFamily (birthIntervals ![1 / 4, 9] hts) (chainIntervals ![0, 0] h0 hε) := by
  refine ⟨5, fun μ hμ p h1 h2 => ?_⟩
  change (1 - μ) * (1 / 4 - 1 / 100) + μ * (0 - ε) < _ at h1
  change _ < (1 - μ) * (9 + 1 / 100) + μ * (0 + ε) at h2
  rw [shrinkFamily] at h1 h2
  obtain ⟨hp, hpi⟩ := large_sphere_avoid hμ hε4 (p := p) (by nlinarith [hμ.1, hμ.2])
  refine ⟨hp, fun i hi j => ?_, fun j _ _ => ?_⟩
  · fin_cases i
    · fin_cases j
      · exact Or.inr (show (1 - μ) * (-7 + 1 / 100) + μ * (-4 + ε) < p 1 from (hpi 1).1)
      · exact Or.inl (show p 1 < (1 - μ) * (7 - 1 / 100) + μ * (4 - ε) from (hpi 1).2)
    · fin_cases j
      · exact Or.inr (show (1 - μ) * (-7 + 1 / 100) + μ * (-4 + ε) < p 0 from (hpi 0).1)
      · exact Or.inl (show p 0 < (1 - μ) * (7 - 1 / 100) + μ * (4 - ε) from (hpi 0).2)
    · exact absurd rfl hi
  · refine fun h => fderiv_norm_sq_add_ne_zero ((1 - μ) • birthCentre) (q := p) (fun h0 => ?_)
      (-μ) ?_
    · rw [h0] at h1
      simp at h1
      nlinarith [hμ.1, hμ.2]
    · simp only [← sub_eq_add_neg]
      exact h

end FusionFieldTheory.Normalisation
