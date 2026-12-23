import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.StdSimplex

/-!
# The boundary of a simplex

The points of a simplex with some coordinate zero form a closed set, and the space of tuples
retracts onto the simplex.

## Main results

* `CobordismLow.isClosed_setOf_exists_eq_zero`.
* `CobordismLow.exists_retraction_stdSimplex`: the retraction.
-/

open Set

namespace CobordismLow

/-- The points of a simplex with some coordinate zero form a closed set. -/
theorem isClosed_setOf_exists_eq_zero {ι : Type*} [Fintype ι] :
    IsClosed {s : stdSimplex ℝ ι | ∃ i, s i = 0} := by
  simp only [ofPred_exists]
  exact isClosed_iUnion_of_finite fun i ↦
    isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const

/-- A retraction of the space of tuples onto the standard simplex. -/
theorem exists_retraction_stdSimplex (l : ℕ) :
    ∃ π : C(Fin (l + 1) → ℝ, stdSimplex ℝ (Fin (l + 1))), ∀ s, π s.1 = s := by
  let p : (Fin (l + 1) → ℝ) → Fin (l + 1) → ℝ := fun y i ↦ max (y i) 0
  let e : Fin (l + 1) → ℝ := Pi.single 0 1
  let r : (Fin (l + 1) → ℝ) → Fin (l + 1) → ℝ := fun y i ↦
    (p y i + max (1 - ∑ j, p y j) 0 * e i) / max (∑ j, p y j) 1
  have hpos : ∀ y, 0 < max (∑ j, p y j) 1 := fun y ↦ lt_max_of_lt_right one_pos
  have hc : Continuous r := by
    have hp : ∀ i, Continuous fun y ↦ p y i := fun i ↦ (continuous_apply i).max continuous_const
    have hs : Continuous fun y ↦ ∑ j, p y j := continuous_finsetSum _ fun j _ ↦ hp j
    exact continuous_pi fun i ↦ ((hp i).add
      (((continuous_const.sub hs).max continuous_const).mul continuous_const)).div
        (hs.max continuous_const) fun y ↦ (hpos y).ne'
  have hmem : ∀ y, r y ∈ stdSimplex ℝ (Fin (l + 1)) := fun y ↦ by
    refine ⟨fun i ↦ div_nonneg (add_nonneg (le_max_right _ _) (mul_nonneg (le_max_right _ _) ?_))
      (hpos y).le, ?_⟩
    · simp only [e, Pi.single_apply]
      split <;> norm_num
    · simp only [r, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, e,
        Finset.sum_pi_single', Finset.mem_univ, if_true, mul_one]
      rw [div_eq_one_iff_eq (hpos y).ne']
      rcases le_total (∑ j, p y j) 1 with h | h
      · rw [max_eq_left (sub_nonneg.2 h), max_eq_right h]
        ring
      · rw [max_eq_right (sub_nonpos.2 h), max_eq_left h, add_zero]
  refine ⟨⟨fun y ↦ ⟨r y, hmem y⟩, hc.subtype_mk _⟩, fun s ↦ Subtype.ext (funext fun i ↦ ?_)⟩
  have hp : ∀ j, p s.1 j = s.1 j := fun j ↦ max_eq_left (s.2.1 j)
  show r s.1 i = s.1 i
  simp [r, hp, s.2.2]

end CobordismLow
