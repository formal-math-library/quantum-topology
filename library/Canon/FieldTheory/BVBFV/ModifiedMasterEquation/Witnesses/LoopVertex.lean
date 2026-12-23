/-
The monomial `A⁰ A¹ B₀` on the interval.
-/
import Canon.FieldTheory.BVBFV.FeynmanData.Sanity
import Canon.FieldTheory.BVBFV.Interaction.Sanity

/-!
# A vertex with a short loop on the interval

The interval with both ends in the `B`-representation has one residual coordinate, of Euler
characteristic one, and the monomial `A⁰ A¹ B₀` has a short loop that does not cancel.

This file contains examples and lemmas only.
-/

noncomputable section

namespace BVBFV.InteractingTheorySanity

open scoped Manifold ContDiff
open IntervalModel FeynmanDataSanity

set_option maxSynthPendingDepth 3

/-- On every piece of dimension one the monomial `A⁰ A¹ B₀`, a BF vertex with a short loop. -/
abbrev loopFamily (P : PolarisedManifold 0) : Interaction 0 P.M (Fin 2) :=
  lineInteraction P.M loopWords loopWords_degree

/-- The gauge data of the interval. -/
abbrev data : GaugeData 0 free.M free.N := intervalBases.gaugeData

/-- The residual coordinate of the interval. -/
def coordinate : data.Res := ⟨(0 : Fin 2), (0 : Fin 1)⟩

/-- The interval has one residual coordinate. -/
theorem eq_coordinate (r : data.Res) : r = coordinate := by
  have h : Fintype.card data.Res = 1 := interval_coordinates.1
  obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.1 h
  rw [ha r, ha coordinate]

/-- The sums over the residual coordinates have one term. -/
theorem univ_res : (Finset.univ : Finset data.Res) = {coordinate} :=
  Finset.ext fun r => by simp [eq_coordinate r]

/-- On the interval too a short loop on `A⁰ A¹ B₀` leaves `A¹`. -/
theorem loopCoefficient_loopFamily_ne_zero (x : free.M) :
    (loopFamily free).loopCoefficient [Sum.inl 1] x
      (![] : Fin 0 → EuclideanSpace ℝ (Fin (0 + 1))) ≠ 0 := by
  intro hv
  have hh : ∀ (c : Prop) [Decidable c] (z : ℤ) (W : ℝ),
      (if c then (z : ℝ) * W else 0) = ((if c then z else 0 : ℤ) : ℝ) * W := by
    intro c _ z W; split_ifs <;> simp
  unfold Interaction.loopCoefficient at hv
  dsimp only [lineInteraction, Interaction.coeffAt] at hv
  simp only [hh, ← Finset.sum_mul, ← Int.cast_sum] at hv
  refine (mul_ne_zero (Int.cast_ne_zero.2 ?_) ?_) hv
  · decide +kernel
  · rw [wedgeValue_constantForm]; norm_num

end BVBFV.InteractingTheorySanity

end
