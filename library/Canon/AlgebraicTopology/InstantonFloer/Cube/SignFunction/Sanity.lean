/-
Tests for the sign function of the cube of resolutions.
-/
import Canon.AlgebraicTopology.InstantonFloer.Cube.SignFunction
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the sign function `s(v, u)`

Values on small vectors, among them pairs that are not comparable; the value `∑ i, v i` when
`u = v` and along an edge of the cube; exactness of the division by two; the rule for a
composite `v ≥ w ≥ u`, which is what the signs of the cube differential rest on.
-/

namespace InstantonFloer.SignFunctionSanity

/-- `s((3, 1), (0, 0)) = 10`: here `|v - u|₁ = 4`, the first term is `6` and `∑ i, v i = 4`. -/
theorem signFunction_three_one : signFunction ![3, 1] ![0, 0] = 10 := by
  decide

/-- `s((2, 2), (1, 0)) = 7`: here `|v - u|₁ = 3`, the first term is `3` and `∑ i, v i = 4`. -/
theorem signFunction_two_two : signFunction ![2, 2] ![1, 0] = 7 := by
  decide

/-- A pair that is not comparable: `s((1, 0), (0, 1)) = 2`, with `|v - u|₁ = 2`. -/
theorem signFunction_incomparable : signFunction ![1, 0] ![0, 1] = 2 := by
  decide

/-- A pair with `v ≤ u`: `s((0, 0), (1, 0)) = 0`, with `|v - u|₁ = 1`. -/
theorem signFunction_reversed : signFunction ![0, 0] ![1, 0] = 0 := by
  decide

/-- A negative value: `s((-3, 0), (-4, 0)) = -3`. -/
theorem signFunction_neg : signFunction ![-3, 0] ![-4, 0] = -3 := by
  decide

/-- `s(v, v) = ∑ i, v i`. -/
theorem signFunction_self {N : ℕ} (v : Fin N → ℤ) : signFunction v v = ∑ i, v i := by
  simp [signFunction]

/-- The division by two in the first term is exact: twice the first term is
`|v - u|₁ (|v - u|₁ - 1)`. -/
theorem two_mul_signFunction_sub {N : ℕ} (v u : Fin N → ℤ) :
    2 * (signFunction v u - ∑ i, v i) = (∑ i, |v i - u i|) * ((∑ i, |v i - u i|) - 1) := by
  rw [signFunction, add_sub_cancel_right]
  exact Int.mul_ediv_cancel' (Int.even_mul_pred_self _).two_dvd

/-- Along an edge of the cube, where `|v - u|₁ = 1`, the sign function is `∑ i, v i`. -/
theorem signFunction_of_l1_eq_one {N : ℕ} (v u : Fin N → ℤ) (h : ∑ i, |v i - u i| = 1) :
    signFunction v u = ∑ i, v i := by
  simp [signFunction, h]

/-- On the source's domain `v ≥ u` the `ℓ¹`-norm of `v - u` is the sum of the differences of
the coordinates: `s(v, u) = n (n - 1) / 2 + ∑ i, v i` with `n = ∑ i, (v i - u i)`. -/
theorem signFunction_of_le {N : ℕ} (v u : Fin N → ℤ) (h : u ≤ v) :
    signFunction v u = (∑ i, (v i - u i)) * ((∑ i, (v i - u i)) - 1) / 2 + ∑ i, v i := by
  have hn : ∑ i, |v i - u i| = ∑ i, (v i - u i) :=
    Finset.sum_congr rfl fun i _ => abs_of_nonneg (sub_nonneg.mpr (h i))
  rw [signFunction, hn]

/-- For `v ≥ w ≥ u` the sign functions of the two steps add up to the sign function of the
composite, corrected by the product of the two lengths and the sum of the coordinates of the
middle point: `s(v, w) + s(w, u) = s(v, u) - |v - w|₁ |w - u|₁ + ∑ i, w i`. -/
theorem signFunction_add_signFunction {N : ℕ} (v w u : Fin N → ℤ) (hvw : w ≤ v) (hwu : u ≤ w) :
    signFunction v w + signFunction w u =
      signFunction v u - (∑ i, |v i - w i|) * (∑ i, |w i - u i|) + ∑ i, w i := by
  have hl : ∑ i, |v i - u i| = ∑ i, |v i - w i| + ∑ i, |w i - u i| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (hvw i)), abs_of_nonneg (sub_nonneg.mpr (hwu i)),
      abs_of_nonneg (sub_nonneg.mpr ((hwu i).trans (hvw i)))]
    ring
  have h1 := two_mul_signFunction_sub v w
  have h2 := two_mul_signFunction_sub w u
  have h3 := two_mul_signFunction_sub v u
  rw [hl] at h3
  have key : 2 * (signFunction v w + signFunction w u) =
      2 * (signFunction v u - (∑ i, |v i - w i|) * (∑ i, |w i - u i|) + ∑ i, w i) := by
    linear_combination h1 + h2 - h3
  exact mul_left_cancel₀ two_ne_zero key

/-- The sign function enters through the signs `(-1) ^ s(v, u)` only. For `v ≥ w ≥ u` they
satisfy `(-1) ^ s(v, w) * (-1) ^ s(w, u) = (-1) ^ s(v, u) * (-1) ^ (|v - w|₁ |w - u|₁ + ∑ i, w i)`. -/
theorem negOnePow_signFunction_mul {N : ℕ} (v w u : Fin N → ℤ) (hvw : w ≤ v) (hwu : u ≤ w) :
    (signFunction v w).negOnePow * (signFunction w u).negOnePow =
      (signFunction v u).negOnePow *
        ((∑ i, |v i - w i|) * (∑ i, |w i - u i|) + ∑ i, w i).negOnePow := by
  rw [← Int.negOnePow_add, ← Int.negOnePow_add, signFunction_add_signFunction v w u hvw hwu,
    Int.negOnePow_eq_iff]
  exact ⟨-((∑ i, |v i - w i|) * (∑ i, |w i - u i|)), by ring⟩

end InstantonFloer.SignFunctionSanity
