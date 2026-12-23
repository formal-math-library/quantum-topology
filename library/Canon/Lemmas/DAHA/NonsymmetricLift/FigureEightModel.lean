/-
The three sequences carrying the nonsymmetric skein module of the figure-eight knot.
-/
import Canon.Lemmas.DAHA.NonsymmetricLift.Sequence
import Canon.Lemmas.QHolonomic.FigureEightRecurrence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The figure-eight model on sequences

Over a field with a parameter `Q` which is no root of unity, let `p` be the constant sequence
`1 / (Q² - Q⁻²)`, let `u` be the coloured Jones function of the figure-eight knot and define `v`
by `Y u = -X b p + a u + b v` with `a = -Q⁻² X⁴ + Q⁻² X² + Q²` and `b = -Q⁻² X² + Q² X⁻²`.
The recurrence of the coloured Jones function says precisely that `v` is invariant, and the
three sequences span a stable module.

* `DAHA.RankOne.FigureEight.unknot`, `empty`, `extra`: the sequences `p`, `u`, `v`.
* `DAHA.RankOne.FigureEight.Y_empty`, `Y_extra`, `s_extra`: the formulas of the action.
-/

open scoped LaurentPolynomial
open LaurentPolynomial (C T)

namespace DAHA.RankOne.FigureEight

section Coefficients

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- The coefficient `a`. -/
noncomputable def coeffA : R[T;T⁻¹] :=
  -(C (((q ^ 2)⁻¹ : Rˣ) : R) * T 4) + C (((q ^ 2)⁻¹ : Rˣ) : R) * T 2 + C ((q : R) ^ 2)

/-- The coefficient `a' (X) = a (Q² X⁻¹)`. -/
noncomputable def coeffA' : R[T;T⁻¹] :=
  -(C ((q : R) ^ 6) * T (-4)) + C ((q : R) ^ 2) * T (-2) + C ((q : R) ^ 2)

/-- The coefficient `b`. -/
noncomputable def coeffB : R[T;T⁻¹] :=
  -(C (((q ^ 2)⁻¹ : Rˣ) : R) * T 2) + C ((q : R) ^ 2) * T (-2)

end Coefficients

variable {F : Type*} [Field F] (Q : Fˣ)

/-- The constant sequence carrying the unknot. -/
def unknot : ℤ → F := fun _ => ((Q : F) ^ 2 - ((Q ^ 2)⁻¹ : Fˣ))⁻¹

/-- The sequence of the empty link. -/
def empty : ℤ → F := QHolonomic.figureEightSeq Q

/-- The third basis sequence. -/
noncomputable def extra : ℤ → F := fun n =>
  (-empty Q (n - 1) - seqEval F Q (coeffA Q) n * empty Q n) / seqEval F Q (coeffB Q) n +
    (seqPoint F Q n : F) * unknot Q n

/-- The point at `n` is `-Q ^ (2 n)`. -/
theorem seqPoint_val (n : ℤ) : (seqPoint F Q n : F) = -((Q ^ (2 * n) : Fˣ) : F) := by
  simp [seqPoint]

/-- The value of `a` at the point of index `n`. -/
theorem eval_coeffA (n : ℤ) :
    seqEval F Q (coeffA Q) n = -((Q : F) ^ 2)⁻¹ * (seqPoint F Q n : F) ^ 4 +
      ((Q : F) ^ 2)⁻¹ * (seqPoint F Q n : F) ^ 2 + (Q : F) ^ 2 := by
  simp [coeffA, seqEval_C, seqEval_T, zpow_ofNat]

/-- The value of `a'` at the point of index `n`. -/
theorem eval_coeffA' (n : ℤ) :
    seqEval F Q (coeffA' Q) n = -(Q : F) ^ 6 / (seqPoint F Q n : F) ^ 4 +
      (Q : F) ^ 2 / (seqPoint F Q n : F) ^ 2 + (Q : F) ^ 2 := by
  simp [coeffA', seqEval_C, seqEval_T, zpow_ofNat, div_eq_mul_inv]

/-- The value of `b` at the point of index `n`. -/
theorem eval_coeffB (n : ℤ) :
    seqEval F Q (coeffB Q) n = -((Q : F) ^ 2)⁻¹ * (seqPoint F Q n : F) ^ 2 +
      (Q : F) ^ 2 / (seqPoint F Q n : F) ^ 2 := by
  simp [coeffB, seqEval_C, seqEval_T, zpow_ofNat, div_eq_mul_inv]

/-- The point at `1 - n` is `Q²` over the point at `n`. -/
theorem seqPoint_one_sub (n : ℤ) :
    (seqPoint F Q (1 - n) : F) = (Q : F) ^ 2 / (seqPoint F Q n : F) := by
  rw [seqPoint_val, seqPoint_val, show 2 * (1 - n) = 2 + -(2 * n) by ring, zpow_add, zpow_neg,
    zpow_ofNat]
  simp [div_eq_mul_inv, inv_neg]

variable {Q} (hQ : ∀ m : ℤ, m ≠ 0 → Q ^ m ≠ 1)
include hQ

/-- The value of `b` vanishes at no point. -/
theorem eval_coeffB_ne_zero (n : ℤ) : seqEval F Q (coeffB Q) n ≠ 0 := by
  intro h
  have hx : (seqPoint F Q n : F) ≠ 0 := Units.ne_zero _
  have hQ0 : (Q : F) ≠ 0 := Units.ne_zero _
  rw [eval_coeffB] at h
  field_simp at h
  rw [seqPoint_val, Units.val_zpow_eq_zpow_val] at h
  refine hQ (8 * n - 4) (by omega) (Units.ext ?_)
  rw [Units.val_zpow_eq_zpow_val, Units.val_one, zpow_sub₀ hQ0, zpow_ofNat,
    div_eq_one_iff_eq (pow_ne_zero 4 hQ0), show 8 * n = 2 * n * 4 by ring, zpow_mul, zpow_ofNat]
  linear_combination -h

/-- The number `Q⁴ - 1` is nonzero. -/
theorem pow_four_sub_one_ne_zero : (Q : F) ^ 4 - 1 ≠ 0 := fun h =>
  hQ 4 (by norm_num) <| Units.ext <| by
    rw [zpow_ofNat, Units.val_pow_eq_pow_val, Units.val_one]
    exact sub_eq_zero.1 h

omit hQ in
/-- The constant sequence takes the value `Q² / (Q⁴ - 1)`. -/
theorem unknot_apply (n : ℤ) : unknot Q n = (Q : F) ^ 2 / ((Q : F) ^ 4 - 1) := by
  have hQ0 : (Q : F) ≠ 0 := Units.ne_zero _
  rw [unknot, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
    show (Q : F) ^ 2 - ((Q : F) ^ 2)⁻¹ = ((Q : F) ^ 4 - 1) / (Q : F) ^ 2 by field_simp, inv_div]

/-- The recurrence of the coloured Jones function, cleared of the denominators. -/
theorem empty_recurrence (n : ℤ) :
    seqEval F Q (coeffB Q) n * empty Q (n + 1) -
      seqEval F Q (coeffB Q) (-n) * empty Q (n - 1) +
      (seqEval F Q (coeffB Q) n * seqEval F Q (coeffA Q) (-n) -
        seqEval F Q (coeffB Q) (-n) * seqEval F Q (coeffA Q) n) * empty Q n +
      ((seqPoint F Q n : F) + (seqPoint F Q n : F)⁻¹) *
        (seqEval F Q (coeffB Q) n * seqEval F Q (coeffB Q) (-n) * unknot Q n) = 0 := by
  have hQ0 : (Q : F) ≠ 0 := Units.ne_zero _
  have hk := pow_four_sub_one_ne_zero hQ
  rcases eq_or_ne n 0 with rfl | hn
  · have h1 := QHolonomic.figureEightSeq_neg Q 1
    have e0 := QHolonomic.figureEightSeq_zero Q
    have e1 : QHolonomic.figureEightSeq Q 1 = (1 : F) := by simp [QHolonomic.figureEightSeq]
    rw [e1] at h1
    simp [empty, eval_coeffA, eval_coeffB, seqPoint_val, e0, h1, e1, unknot_apply] at hk ⊢
    field_simp
    ring
  have h := QHolonomic.figureEightSeq_recurrence Q (n - 1)
  rw [show n - 1 + 2 = n + 1 by ring, sub_add_cancel] at h
  have hM : ((Q ^ (2 * (n - 1)) : Fˣ) : F) = -(seqPoint F Q n : F) * ((Q : F) ^ 2)⁻¹ := by
    rw [seqPoint_val, mul_sub, mul_one, zpow_sub, zpow_ofNat]
    simp
  have hM1 : (seqPoint F Q n : F) ^ 2 - 1 ≠ 0 := fun h0 => hQ (4 * n) (by omega) <| Units.ext <| by
    rw [seqPoint_val, neg_sq, Units.val_zpow_eq_zpow_val, ← zpow_natCast, ← zpow_mul] at h0
    rw [Units.val_zpow_eq_zpow_val, Units.val_one, show 4 * n = 2 * n * 2 by ring]
    exact sub_eq_zero.1 h0
  rw [hM] at h
  simp only [empty, eval_coeffA, eval_coeffB, seqPoint_neg, Units.val_inv_eq_inv_val, unknot_apply]
  have hx : (seqPoint F Q n : F) ≠ 0 := Units.ne_zero _
  field_simp at h ⊢
  refine mul_left_cancel₀ hM1 ?_
  linear_combination -h

/-- `v` is invariant: this is the recurrence of the coloured Jones function. -/
theorem extra_neg (n : ℤ) : extra Q (-n) = -extra Q n := by
  have h := empty_recurrence hQ n
  have hb := eval_coeffB_ne_zero hQ n
  have hb' := eval_coeffB_ne_zero hQ (-n)
  have hx : (seqPoint F Q n : F) ≠ 0 := Units.ne_zero _
  simp only [extra, seqPoint_neg, Units.val_inv_eq_inv_val, empty,
    show -n - 1 = -(n + 1) by ring, QHolonomic.figureEightSeq_neg,
    show unknot Q (-n) = unknot Q n from rfl] at h ⊢
  field_simp at h ⊢
  linear_combination h

/-- The value of `v` one step below. -/
theorem Y_extra (n : ℤ) :
    -extra Q (n - 1) = (Q : F) ^ 4 / (seqPoint F Q n : F) * seqEval F Q (coeffB Q) n * unknot Q n -
      (Q : F) ^ 4 * seqEval F Q (coeffB Q) n * empty Q n +
      seqEval F Q (coeffA' Q) n * extra Q n := by
  have hb := eval_coeffB_ne_zero hQ n
  have hx : (seqPoint F Q n : F) ≠ 0 := Units.ne_zero _
  have hQ0 : (Q : F) ≠ 0 := Units.ne_zero _
  have hb1 : seqEval F Q (coeffB Q) (1 - n) = -seqEval F Q (coeffB Q) n := by
    simp only [eval_coeffB, seqPoint_one_sub]
    field_simp
    ring
  have ha1 : seqEval F Q (coeffA Q) (1 - n) = seqEval F Q (coeffA' Q) n := by
    simp only [eval_coeffA, eval_coeffA', seqPoint_one_sub]
    field_simp
  have key : seqEval F Q (coeffA Q) n * seqEval F Q (coeffA' Q) n +
      (Q : F) ^ 4 * seqEval F Q (coeffB Q) n ^ 2 = 1 := by
    simp only [eval_coeffA, eval_coeffA', eval_coeffB]
    field_simp
    ring
  have key' : seqEval F Q (coeffA' Q) n * (seqPoint F Q n : F) +
      (Q : F) ^ 4 / (seqPoint F Q n : F) * seqEval F Q (coeffB Q) n =
      (Q : F) ^ 2 / (seqPoint F Q n : F) := by
    simp only [eval_coeffA', eval_coeffB]
    field_simp
    ring
  rw [show n - 1 = -(1 - n) by ring, extra_neg hQ, extra, extra, hb1, ha1, seqPoint_one_sub,
    neg_neg, show (1 : ℤ) - n - 1 = -n by ring,
    show unknot Q (1 - n) = unknot Q n from rfl, empty, QHolonomic.figureEightSeq_neg,
    show (1 : ℤ) - n = -(n - 1) by ring, QHolonomic.figureEightSeq_neg]
  generalize seqEval F Q (coeffA Q) n = a at *
  generalize seqEval F Q (coeffA' Q) n = a' at *
  generalize seqEval F Q (coeffB Q) n = b at *
  field_simp at key' ⊢
  linear_combination (QHolonomic.figureEightSeq Q n * (seqPoint F Q n : F)) * key -
    b * unknot Q n * key'

/-- The value of `u` one step below. -/
theorem Y_empty (n : ℤ) :
    -empty Q (n - 1) = -(seqPoint F Q n : F) * seqEval F Q (coeffB Q) n * unknot Q n +
      seqEval F Q (coeffA Q) n * empty Q n + seqEval F Q (coeffB Q) n * extra Q n := by
  have hb := eval_coeffB_ne_zero hQ n
  rw [extra]
  field_simp
  ring

end DAHA.RankOne.FigureEight
