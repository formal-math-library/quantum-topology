import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Model
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Exchange

/-!
# The standard extremum

The standard quadratic model of sign `ε`: intervals `[-4, -2]` for the slot zero and `[2, 4]` for
the slot one in both directions, the centre at zero, times `(w₀, ε (w₀ ^ 2 + w₁ ^ 2))` and a
constant label.

## Main definitions

* `CobordismLow.Sites.dotForm`: the sum of the products of coordinates.
* `CobordismLow.Sites.standardData`: the standard quadratic data.

## Main results

* `CobordismLow.Sites.isAdmissible_standardData`.
-/

open Set Function Canon Canon.Bordism
open CobordismLow.DimensionTwo.Framed

noncomputable section

namespace CobordismLow.Sites

/-- The sum of the products of the coordinates of two points of the plane. -/
def dotForm : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ∑ r, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) r).smulRight
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) r)

/-- The value of `dotForm`. -/
theorem dotForm_apply (v w : Fin 2 → ℝ) : dotForm v w = v 0 * w 0 + v 1 * w 1 := by
  simp [dotForm, Fin.sum_univ_two]

/-- The sum of the squares of the coordinates is positive off zero. -/
theorem dotForm_self_pos {w : Fin 2 → ℝ} (hw : w ≠ 0) : 0 < dotForm w w := by
  rw [dotForm_apply]
  rcases eq_or_ne (w 0) 0 with h | h
  · have h1 : w 1 ≠ 0 := fun h1 ↦ hw (funext (Fin.forall_fin_two.2 ⟨h, h1⟩))
    linarith [mul_self_pos.2 h1, mul_self_nonneg (w 0)]
  · linarith [mul_self_pos.2 h, mul_self_nonneg (w 1)]

/-- Over the outer intervals the first coordinate is less than two in absolute value. -/
theorem abs_apply_zero_lt_two {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {w : Fin 2 → ℝ}
    (hw : ε * dotForm w w ∈ Ioo (-4 : ℝ) 4) : |w 0| < 2 := by
  rw [dotForm_apply, mem_Ioo] at hw
  rw [abs_lt]
  rcases hε with rfl | rfl <;> constructor <;> nlinarith [mul_self_nonneg (w 1)]

variable (P : Type) [TopologicalSpace P] {k : Fin 2 → ℕ} (θ : ∀ r, Fin (k r + 1) →o Fin 2)

/-- The ends `u` at the slot zero and `v` at the slot one are monotone. -/
theorem monotone_ite_slot {u v : ℝ} (huv : u ≤ v) (r : Fin 2) :
    Monotone fun j ↦ if θ r j = 0 then u else v := fun i j hij ↦ by
  have := (θ r).monotone hij
  dsimp only
  split_ifs with h h' h' <;> first | exact le_rfl | exact huv | skip
  exact absurd (le_bot_iff.1 (h' ▸ this : θ r i ≤ 0)) h

/-- The standard grid of slots. -/
def standardGrid : MovingGrid P k :=
  Exchange.boxGrid P (fun r j ↦ if θ r j = 0 then -4 else 2) (fun r j ↦ if θ r j = 0 then -2 else 4)
    (fun r j ↦ by split_ifs <;> norm_num)
    (monotone_ite_slot θ (by norm_num)) (monotone_ite_slot θ (by norm_num))

/-- The standard quadratic data with a label. -/
def standardData (ε : ℝ) (l : ℝ × ℝ) : QuadraticData P k where
  grid := standardGrid P θ
  centre := ContinuousMap.const P 0
  form := ContinuousMap.const P (ε • dotForm)
  tilt := ContinuousMap.const P 1
  label := ContinuousMap.const P l

variable {P θ}

/-- The standard data are admissible. -/
theorem isAdmissible_standardData {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {C : Set (ℝ × ℝ)} {l : ℝ × ℝ}
    (hθ : ∀ r, θ r 0 = 0 ∧ θ r (Fin.last _) = 1) (hl : normalValues (ε • dotForm) l ∈ C) :
    (standardData P θ ε l).IsAdmissible ε C θ where
  definite _ w hw := by
    show 0 < ε * (ε • dotForm w w)
    rcases hε with rfl | rfl <;> simpa using dotForm_self_pos hw
  slot_ends := hθ
  hi_lt p r j e := by simp [standardData, standardGrid, Exchange.boxGrid, e]
  lt_lo p r j e := by simp [standardData, standardGrid, Exchange.boxGrid, e]
  gap q hq j := by
    simp only [QuadraticData.times, standardData, standardGrid, Exchange.boxGrid,
      ContinuousMap.const_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.cons_val_zero,
      Pi.zero_apply, zero_add, one_mul, (hθ 1).1, (hθ 1).2, if_true, one_ne_zero, if_false,
      smul_apply, smul_eq_mul] at hq ⊢
    have h := abs_lt.1 (abs_apply_zero_lt_two hε hq)
    constructor <;> intro e <;> simp only [e, if_true, one_ne_zero, if_false] <;>
      linarith [h.1, h.2]
  label_mem _ := hl

end CobordismLow.Sites
