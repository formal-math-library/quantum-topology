/-
The model of an arc parallel to a surface: a circle of space cut by a chord.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.RoundDisc

/-!
# A circle cut by a chord

An arc parallel to a surface is modelled by the part of the unit circle of the horizontal plane
below the height `s` of the second coordinate, the surface by that height.  A chart of the
manifold is given on a tube about the circle together with a box about its upper half.

## Main definitions and results

* `FloerAnalysis.MOV.chordDomain`: the domain of the charts.
* `FloerAnalysis.MOV.saturate`, `FloerAnalysis.MOV.chordHeight`: the height under the chord.
* `FloerAnalysis.MOV.innerRadius`: a loop in the domain under the chord and inside the circle.
-/

noncomputable section

open Set Function Filter Topology
open scoped ContDiff

namespace FloerAnalysis.MOV

/-- The tube of width `τ` about the circle with the box of thickness `τ` about its upper half. -/
def chordDomain (τ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ‖tubeVec p‖ < τ} ∪ {p | |p 0| < 2 ∧ p 1 ∈ Ioo (0 : ℝ) 2 ∧ |p 2| < τ}

/-- A smooth monotone function which is the identity up to one half and one from three quarters
on. -/
def saturate (t : ℝ) : ℝ :=
  t * Real.smoothTransition (3 - 4 * t) + (1 - Real.smoothTransition (3 - 4 * t))

/-- The height under the chord at height `s`, full up to half the height. -/
def chordHeight (s w : ℝ) : ℝ :=
  saturate (4 * (s - w) / s)

/-- The radius over the direction `z` of a loop inside the circle and under the chord. -/
def innerRadius (τ s : ℝ) (z : ℂ) : ℝ :=
  min (1 - τ / 2) (s / (2 * max z.im (s / 4)))

theorem contDiff_saturate : ContDiff ℝ ∞ saturate := by
  have h : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (3 - 4 * t) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  exact (contDiff_id.mul h).add (contDiff_const.sub h)

theorem saturate_of_le {t : ℝ} (ht : t ≤ 1 / 2) : saturate t = t := by
  simp [saturate, Real.smoothTransition.one_of_one_le (show 1 ≤ 3 - 4 * t by linarith)]

theorem saturate_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : saturate t = 1 := by
  simp [saturate, Real.smoothTransition.zero_of_nonpos (show 3 - 4 * t ≤ 0 by linarith)]

theorem saturate_le_one (t : ℝ) : saturate t ≤ 1 := by
  rcases le_total (3 / 4) t with h | h
  · rw [saturate_of_ge h]
  · simp only [saturate]
    nlinarith [Real.smoothTransition.nonneg (3 - 4 * t), Real.smoothTransition.le_one (3 - 4 * t)]

theorem saturate_monotone : Monotone saturate := fun a b hab => by
  rcases le_total (3 / 4) b with h | h
  · rw [saturate_of_ge h]
    exact saturate_le_one a
  · have hβ : Real.smoothTransition (3 - 4 * b) ≤ Real.smoothTransition (3 - 4 * a) :=
      Real.smoothTransition.monotone (by linarith)
    simp only [saturate]
    nlinarith [Real.smoothTransition.nonneg (3 - 4 * b), mul_le_mul_of_nonneg_left hab
      (Real.smoothTransition.nonneg (3 - 4 * b))]

theorem saturate_pos {t : ℝ} (ht : 0 < t) : 0 < saturate t := by
  rcases le_total t (1 / 2) with h | h
  · rwa [saturate_of_le h]
  · exact lt_of_lt_of_le (by norm_num) ((saturate_of_le le_rfl).symm.le.trans (saturate_monotone h))

theorem chordHeight_pos_iff {s w : ℝ} (hs : 0 < s) : 0 < chordHeight s w ↔ w < s := by
  refine ⟨fun h => not_le.1 fun hle => ?_, fun h => saturate_pos ?_⟩
  · have ht : 4 * (s - w) / s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le
    rw [chordHeight, saturate_of_le (by linarith)] at h
    linarith
  · exact div_pos (by linarith) hs

theorem chordHeight_eq_one {s w : ℝ} (hs : 0 < s) (hw : w ≤ s / 2) : chordHeight s w = 1 :=
  saturate_of_ge (by rw [le_div_iff₀ hs]; linarith)

end FloerAnalysis.MOV

end
