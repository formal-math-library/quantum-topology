/-
Piecewise linear maps of the plane between two fans.
-/
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Fans

A fan is a cyclic sequence of vectors of the plane, turning clockwise, no three consecutive of
them spanning more than a half plane.  The map which sends the vectors of one fan to those of
another and is linear on every sector is a sum of tent functions, hence continuous, and the map
the other way is its inverse.

## Main definitions and results

* `FiniteTypeFoundations.IsFan v`, `FiniteTypeFoundations.fanMap v w`.
* `FiniteTypeFoundations.IsFan.fanMap_fanMap`: the two maps are inverse to each other.
* `FiniteTypeFoundations.fanPolygon_iff`: a polygon read on the sectors.
-/

noncomputable section

namespace FiniteTypeFoundations

/-- The cross product of two vectors of the plane. -/
def planeCross (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - p.2 * q.1

variable {n : ℕ} [NeZero n]

/-- The sequence `v` turns clockwise once round the origin, three consecutive vectors never
spanning more than a half plane: the tent at `v i` is not positive off its two sectors. -/
structure IsFan (v : Fin n → ℝ × ℝ) : Prop where
  /-- Each step turns clockwise by less than a half turn. -/
  cross_neg : ∀ j, planeCross (v j) (v (j + 1)) < 0
  /-- Two steps turn clockwise by at most a half turn. -/
  turn : ∀ i, planeCross (v (i - 1)) (v (i + 1)) ≤ 0
  /-- A sector away from `v i` is beyond a side of its tent, or beyond their sum. -/
  apart : ∀ i j, i ≠ j → i ≠ j + 1 →
    (0 ≤ planeCross (v j) (v (i + 1)) ∧ 0 ≤ planeCross (v (j + 1)) (v (i + 1))) ∨
      (0 ≤ planeCross (v (i - 1)) (v j) ∧ 0 ≤ planeCross (v (i - 1)) (v (j + 1))) ∨
      0 ≤ planeCross (v j) (v (i + 1)) + planeCross (v (i - 1)) (v j) ∧
        0 ≤ planeCross (v (j + 1)) (v (i + 1)) + planeCross (v (i - 1)) (v (j + 1))
  /-- The sequence goes all the way round. -/
  covers : ∀ p, ∃ j, 0 ≤ planeCross (v j) p

/-- The tent at `v i`: one at `v i`, linear on the two sectors beside it, zero on the others. -/
def fanTent (v : Fin n → ℝ × ℝ) (i : Fin n) (p : ℝ × ℝ) : ℝ :=
  max 0 (min (planeCross p (v (i + 1)) / planeCross (v i) (v (i + 1)))
    (planeCross (v (i - 1)) p / planeCross (v (i - 1)) (v i)))

/-- The map which sends `v i` to `w i` and is linear on each sector. -/
def fanMap (v w : Fin n → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ∑ i, fanTent v i p • w i

theorem continuous_fanMap (v w : Fin n → ℝ × ℝ) : Continuous (fanMap v w) := by
  unfold fanMap fanTent planeCross
  fun_prop

variable {v w : Fin n → ℝ × ℝ}

/-- Consecutive vectors of a fan differ. -/
theorem IsFan.ne_succ (hv : IsFan v) (j : Fin n) : j ≠ j + 1 := fun e => by
  have := hv.cross_neg j
  rw [← e, planeCross] at this
  linarith

/-- On a sector only the two tents beside it are positive. -/
theorem IsFan.fanTent_sector (hv : IsFan v) {j : Fin n} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (i : Fin n) : fanTent v i (α • v j + β • v (j + 1)) =
      (if i = j then α else 0) + if i = j + 1 then β else 0 := by
  have hl : ∀ u, planeCross (α • v j + β • v (j + 1)) u =
      α * planeCross (v j) u + β * planeCross (v (j + 1)) u := fun u => by
    simp only [planeCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hr : ∀ u, planeCross u (α • v j + β • v (j + 1)) =
      α * planeCross u (v j) + β * planeCross u (v (j + 1)) := fun u => by
    simp only [planeCross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hself : ∀ u : ℝ × ℝ, planeCross u u = 0 := fun u => by unfold planeCross; ring
  have hD : planeCross (v i) (v (i + 1)) < 0 := hv.cross_neg i
  have hD' : planeCross (v (i - 1)) (v i) < 0 := by simpa using hv.cross_neg (i - 1)
  rw [fanTent, hl, hr]
  rcases eq_or_ne i j with rfl | hij
  · rw [if_pos rfl, if_neg (hv.ne_succ i), hself, mul_zero, add_zero, add_zero,
      mul_div_cancel_right₀ _ hD.ne, min_eq_left, max_eq_right hα]
    rw [le_div_iff_of_neg hD']
    linarith [mul_nonpos_of_nonneg_of_nonpos hβ (hv.turn i)]
  rcases eq_or_ne i (j + 1) with rfl | hij'
  · rw [if_neg hij, if_pos rfl, add_sub_cancel_right, hself, mul_zero, zero_add, zero_add,
      mul_div_cancel_right₀ _ (hv.cross_neg j).ne, min_eq_right, max_eq_right hβ]
    rw [le_div_iff_of_neg hD]
    have h := hv.turn (j + 1)
    rw [add_sub_cancel_right] at h
    linarith [mul_nonpos_of_nonneg_of_nonpos hα h]
  rw [if_neg hij, if_neg hij', add_zero, max_eq_left]
  rcases hv.apart i j hij hij' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact (min_le_left _ _).trans (div_nonpos_of_nonneg_of_nonpos
      (add_nonneg (mul_nonneg hα h1) (mul_nonneg hβ h2)) hD.le)
  · exact (min_le_right _ _).trans (div_nonpos_of_nonneg_of_nonpos
      (add_nonneg (mul_nonneg hα h1) (mul_nonneg hβ h2)) hD'.le)
  · by_contra hc
    obtain ⟨a, b⟩ := lt_min_iff.1 (not_le.1 hc)
    have := add_nonneg (mul_nonneg hα h1) (mul_nonneg hβ h2)
    rw [lt_div_iff_of_neg hD, zero_mul] at a
    rw [lt_div_iff_of_neg hD', zero_mul] at b
    linarith

/-- On a sector the map is linear. -/
theorem IsFan.fanMap_sector (hv : IsFan v) {j : Fin n} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    fanMap v w (α • v j + β • v (j + 1)) = α • w j + β • w (j + 1) := by
  simp only [fanMap, hv.fanTent_sector hα hβ, add_smul, ite_smul, zero_smul,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

open Fin.NatCast in
/-- Every point lies in a sector. -/
theorem IsFan.exists_sector (hv : IsFan v) (p : ℝ × ℝ) :
    ∃ (j : Fin n) (α β : ℝ), 0 ≤ α ∧ 0 ≤ β ∧ p = α • v j + β • v (j + 1) := by
  obtain ⟨j, hj, hj'⟩ : ∃ j : Fin n, planeCross (v j) p ≤ 0 ∧ 0 ≤ planeCross (v (j + 1)) p := by
    by_contra hcon
    simp only [not_exists, not_and, not_le] at hcon
    obtain ⟨j₀, hj₀⟩ := hv.covers p
    obtain ⟨j₁, hj₁⟩ := hv.covers (-p)
    have hneg : planeCross (v j₁) p ≤ 0 := by
      simp only [planeCross, Prod.fst_neg, Prod.snd_neg] at hj₁ ⊢
      linarith
    have key : ∀ k : ℕ, planeCross (v (j₁ + (k : Fin n) + 1)) p < 0 := fun k => by
      induction k with
      | zero => simpa using hcon _ hneg
      | succ k ih => simpa [Nat.cast_succ, add_assoc] using hcon _ ih.le
    have := key (j₀ - j₁ - 1 : Fin n).val
    rw [Fin.cast_val_eq_self, show j₁ + (j₀ - j₁ - 1) + 1 = j₀ by abel] at this
    linarith
  have hD := hv.cross_neg j
  refine ⟨j, planeCross p (v (j + 1)) / planeCross (v j) (v (j + 1)),
    planeCross (v j) p / planeCross (v j) (v (j + 1)),
    div_nonneg_of_nonpos ?_ hD.le, div_nonneg_of_nonpos hj hD.le, ?_⟩
  · simp only [planeCross] at hj' ⊢
    linarith
  · rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, eq_inv_smul_iff₀ hD.ne]
    simp only [planeCross]
    ext <;> simp <;> ring

/-- The two maps are inverse to each other. -/
theorem IsFan.fanMap_fanMap (hv : IsFan v) (hw : IsFan w) (p : ℝ × ℝ) :
    fanMap w v (fanMap v w p) = p := by
  obtain ⟨j, α, β, hα, hβ, rfl⟩ := hv.exists_sector p
  rw [hv.fanMap_sector hα hβ, hw.fanMap_sector hα hβ]

/-- A point of a sector lies in the polygon cut out by the functionals `F k ≤ 1`, which has the
vectors in its boundary and each side inside one edge, when its coefficients sum to at most one;
the same holds strictly. -/
theorem fanPolygon_iff {m : Type*} {F : m → ℝ × ℝ →ₗ[ℝ] ℝ} (hle : ∀ k i, F k (v i) ≤ 1)
    {j : Fin n} (hedge : ∃ k, F k (v j) = 1 ∧ F k (v (j + 1)) = 1) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) :
    ((∀ k, F k (α • v j + β • v (j + 1)) ≤ 1) ↔ α + β ≤ 1) ∧
      ((∀ k, F k (α • v j + β • v (j + 1)) < 1) ↔ α + β < 1) := by
  obtain ⟨k₀, h1, h2⟩ := hedge
  have hk : ∀ k, F k (α • v j + β • v (j + 1)) ≤ α + β := fun k => by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact add_le_add (mul_le_of_le_one_right hα (hle k j))
      (mul_le_of_le_one_right hβ (hle k (j + 1)))
  have h₀ : F k₀ (α • v j + β • v (j + 1)) = α + β := by simp [h1, h2]
  exact ⟨⟨fun h => h₀ ▸ h k₀, fun h k => (hk k).trans h⟩,
    ⟨fun h => h₀ ▸ h k₀, fun h k => (hk k).trans_lt h⟩⟩

end FiniteTypeFoundations

end
