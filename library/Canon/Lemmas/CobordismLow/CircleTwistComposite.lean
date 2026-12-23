import Canon.CobordismLow.Framed.VerticalComposite
import Canon.Lemmas.CobordismLow.CircleTwist

/-!
# Composites of twisted cells on the framed circle

The cell without turns is the cylinder, a cell that turns is not equivalent to it, and cells
compose vertically by adding their numbers of turns.
-/

open Set Topology Filter
open scoped ContDiff Real

noncomputable section

namespace CobordismLow.TwistedCylinder

open FramedSurface

variable {n : ℤ}

/-- Without turns the cell is the cylinder. -/
theorem fullTwist_zero : fullTwist 0 = FramedTwoBordism.id circle := by
  refine FramedTwoBordism.ext ?_
  change turned (turns 0) (contDiff_turns 0) = turned 0 contDiff_const
  congr 1
  funext s
  simp [turns]

/-- A cell that turns is not isomorphic-isotopic to the cylinder. -/
theorem not_isEquivalent_fullTwist (hn : n ≠ 0) :
    ¬ (fullTwist n).IsEquivalent (FramedTwoBordism.id circle) :=
  fun h ↦ hn (eq_zero_of_twist _ _ _ h)

/-- Cells of the circle compose by adding their numbers of turns. -/
theorem exists_isVertComp_fullTwist (m n : ℤ) : ∃ U : FramedTwoBordism circle circle,
    (fullTwist m).IsVertComp (fullTwist n) U ∧ U.IsEquivalent (fullTwist (m + n)) := by
  set θ : ℝ → ℝ := fun s ↦ turns m s + turns n (s - 3)
  have hθ : ContDiff ℝ ∞ θ :=
    (contDiff_turns m).add ((contDiff_turns n).comp (contDiff_id.sub contDiff_const))
  have hlow : ∀ s < (0 : ℝ), θ s = 0 := fun s hs ↦ by
    simp [θ, turns_of_le_zero hs.le, turns_of_le_zero (show s - 3 ≤ 0 by linarith)]
  have hhigh : ∀ s, (4 : ℝ) < s → θ s = (m + n : ℤ) * (2 * π) := fun s hs ↦ by
    simp only [θ, turns_of_one_le (show 1 ≤ s by linarith),
      turns_of_one_le (show 1 ≤ s - 3 by linarith)]
    push_cast
    ring
  refine ⟨twist θ hθ hlow hhigh, ⟨3, 1, 2, one_lt_two, ?_, ?_, ?_, ?_⟩,
    isEquivalent_twist _ _ _ _ _ _⟩
  · exact agreeOn_turned_straight (contDiff_turns m) (n := m) fun q hq ↦
        turns_of_one_le (le_of_lt hq)
  · change AgreeOn _ ((turned (turns n) (contDiff_turns n)).translate 3 0) straight
    rw [turned_translate]
    exact agreeOn_turned_straight _ (n := 0) fun q hq ↦ by
      simp [turns_of_le_zero (show q.1 - 3 ≤ 0 by linarith [show q.1 < 2 from hq])]
  · exact fun q hq ↦ turned_congr hθ (contDiff_turns m) (by
      simp [θ, turns_of_le_zero (show q.1 - 3 ≤ 0 by linarith [show q.1 < 2 from hq])])
  · change AgreeOn _ (turned θ hθ) ((turned (turns n) (contDiff_turns n)).translate 3 0)
    rw [turned_translate]
    intro q hq
    refine ⟨Iff.rfl, ?_⟩
    by_cases hc : q ∈ cylinderSet
    · simp only [turned, indicator_of_mem hc, turnedFrame, θ,
        turns_of_one_le (show 1 ≤ q.1 from le_of_lt hq)]
      simp [add_comm (m * (2 * π) : ℝ), Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    · simp [turned, hc]

end CobordismLow.TwistedCylinder
