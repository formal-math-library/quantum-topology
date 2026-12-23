/-
Homeomorphisms of the unit interval that fix its ends.
-/
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Real.Sqrt

/-!
# Homeomorphisms of the interval

Two families of homeomorphisms of the interval fixing both ends, which do not commute.

## Main definitions

* `ChainFactorization.IntervalHomeo.bend s`: `t ↦ t + s t (1 - t) / 2`.
* `ChainFactorization.IntervalHomeo.square`: `t ↦ t²`.
-/

noncomputable section

open Set

namespace ChainFactorization.IntervalHomeo

/-- The deformation `t ↦ t + s t (1 - t) / 2` of the interval. -/
def bendFun (s t : unitInterval) : unitInterval :=
  ⟨(t : ℝ) + (s : ℝ) / 2 * t * (1 - t), by
    have hs := s.2; have ht := t.2
    constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2,
      mul_nonneg ht.1 (sub_nonneg.2 ht.2),
      mul_nonneg (mul_nonneg hs.1 ht.1) (sub_nonneg.2 ht.2),
      mul_nonneg (sub_nonneg.2 hs.2) (mul_nonneg ht.1 (sub_nonneg.2 ht.2))]⟩

/-- The deformation is jointly continuous. -/
theorem continuous_bendFun : Continuous fun q : unitInterval × unitInterval => bendFun q.1 q.2 :=
  Continuous.subtype_mk (by fun_prop) _

/-- The bend of parameter `s`, as a homeomorphism. -/
def bend (s : unitInterval) : unitInterval ≃ₜ unitInterval :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (bendFun s) (by
      refine ⟨fun t t' h => Subtype.ext ?_, fun w => ?_⟩
      · have h' : (t : ℝ) + (s : ℝ) / 2 * t * (1 - t) = t' + (s : ℝ) / 2 * t' * (1 - t') :=
          congrArg Subtype.val h
        have hs := s.2; have ht := t.2; have ht' := t'.2
        by_contra hne
        have : (1 : ℝ) + (s : ℝ) / 2 * (1 - t - t') = 0 := by
          apply mul_left_cancel₀ (sub_ne_zero.2 hne)
          linear_combination h'
        nlinarith [hs.1, hs.2, ht.1, ht.2, ht'.1, ht'.2]
      · have h0 : bendFun s 0 = 0 := Subtype.ext (by simp [bendFun])
        have h1 : bendFun s 1 = 1 := Subtype.ext (by simp [bendFun])
        have := intermediate_value_univ (0 : unitInterval) 1
          (continuous_bendFun.comp (Continuous.prodMk_right s))
        exact this ⟨h0.le.trans w.2.1, le_trans w.2.2 h1.ge⟩))
    (continuous_bendFun.comp (Continuous.prodMk_right s))

/-- The squaring map, as a homeomorphism. -/
def square : unitInterval ≃ₜ unitInterval :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun t => t * t) (by
      refine ⟨fun t t' h => Subtype.ext ?_, fun w => ?_⟩
      · have h' : (t : ℝ) * t = t' * t' := congrArg Subtype.val h
        exact (mul_self_inj t.2.1 t'.2.1).1 h'
      · exact ⟨⟨Real.sqrt w, Real.sqrt_nonneg _, Real.sqrt_le_one.2 w.2.2⟩,
          Subtype.ext (Real.mul_self_sqrt w.2.1)⟩))
    (show Continuous fun t : unitInterval => t * t from
      ((continuous_subtype_val.mul continuous_subtype_val).subtype_mk _))

/-- Bends fix the ends. -/
theorem bend_end (s t : unitInterval) (h : t = 0 ∨ t = 1) : bend s t = t := by
  rcases h with rfl | rfl <;>
    exact Subtype.ext (show ((bendFun s _ : unitInterval) : ℝ) = _ by simp [bendFun])

/-- Squaring fixes the ends. -/
theorem square_end (t : unitInterval) (h : t = 0 ∨ t = 1) : square t = t := by
  rcases h with rfl | rfl <;>
    exact Subtype.ext (show ((_ * _ : unitInterval) : ℝ) = _ by simp)

/-- The midpoint. -/
def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The full bend moves the midpoint. -/
theorem bend_one_half : bend 1 half ≠ half := fun h => by
  have h' : (1 / 2 : ℝ) + (1 : ℝ) / 2 * (1 / 2) * (1 - 1 / 2) = 1 / 2 := congrArg Subtype.val h
  norm_num at h'

/-- The bends are different. -/
theorem bend_zero_half : bend 0 half ≠ bend 1 half := fun h => by
  have h' : (1 / 2 : ℝ) + (0 : ℝ) / 2 * (1 / 2) * (1 - 1 / 2) =
      1 / 2 + (1 : ℝ) / 2 * (1 / 2) * (1 - 1 / 2) := congrArg Subtype.val h
  norm_num at h'

/-- Squaring and bending do not commute. -/
theorem square_bend_ne : square (bend 1 half) ≠ bend 1 (square half) := fun h => by
  have h' : ((1 / 2 : ℝ) + (1 : ℝ) / 2 * (1 / 2) * (1 - 1 / 2)) *
      ((1 / 2 : ℝ) + (1 : ℝ) / 2 * (1 / 2) * (1 - 1 / 2)) =
      (1 / 2 * (1 / 2) : ℝ) + (1 : ℝ) / 2 * (1 / 2 * (1 / 2)) * (1 - 1 / 2 * (1 / 2)) :=
    congrArg Subtype.val h
  norm_num at h'

end ChainFactorization.IntervalHomeo
