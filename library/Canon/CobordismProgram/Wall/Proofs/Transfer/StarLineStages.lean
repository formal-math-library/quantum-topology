import Canon.CobordismGeneral.Generation.Proofs.Legs.LineStagesNatural
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarLineData

/-!
# The stages of line data across the wall

The five stages from line data to standard data stay across the wall.  Their rows are rows of the
data, rows following the framing or segments of these, and none of them sees the last coordinate
vector, as the framing lies in the hyperplane.  Their forms are combinations with nonnegative
coefficients, not both zero, of the form of the data and the standard form of the framing, which
both keep that vector positive and orthogonal to the hyperplane.

## Main results

* `IsWallLine.of_combination`: such combinations are across the wall.
* `IsWallLine.isWallLine_growing`, `isWallLine_raising`, `isWallLine_following`,
  `isWallLine_straightening`, `isWallLine_normalising`: the stages.
* `modelForm_normalVec`, `timedRow_normalVec`: standard data of framings in the hyperplane.
-/

open Set Matrix Function Canon Canon.Bordism CobordismLow
open CobordismGeneral.Generation (Coord FramingSpace LineData IsLineData timedRow timedRow_apply
  modelForm alignedRows alignedRows_castSucc alignedRows_last frameProjection
  frameProjection_eq_zero_of_rows dotProduct_frameProjection framingRows scaledRows_apply)
open scoped Matrix unitInterval

noncomputable section

-- The forms are valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Transfer

variable {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] {j m i : ℕ}
  {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)}

/-- Rows of vectors in the hyperplane do not see the last vector. -/
theorem timedRow_normalVec {R : Fin i → Coord (j + 2)} (hR : ∀ l, R l (Fin.last (j + 1)) = 0) :
    timedRow R (normalVec j) = 0 := by
  funext r
  rw [timedRow_apply]
  split_ifs
  · simp [normalVec, hR]
  · rfl

/-- The standard form of a framing in the hyperplane reads the last coordinate on the last
vector. -/
theorem modelForm_normalVec {B : C(P, FramingSpace i (j + 2))}
    (hB : ∀ s l, (B s).1 l (Fin.last (j + 1)) = 0) (c : ℕ) (s : P) (v : Coord (j + 2)) :
    modelForm B c s (normalVec j) v = v (Fin.last (j + 1)) := by
  have hP : frameProjection (B s).1 (normalVec j) = 0 :=
    frameProjection_eq_zero_of_rows (Models.framingRows_single_last (hB s))
  change CobordismGeneral.Generation.modelBilin c (B s).1 (normalVec j) v = _
  simp [hP, normalVec, hB s]

namespace IsWallLine

variable {X : LineData P k m p} (hX : IsWallLine X) (h : IsLineData X)
include hX h

/-- **Combinations of the form of data across the wall and the standard form** with rows not
seeing the last vector are across the wall. -/
theorem of_combination {Z : LineData Q k m p} (π : Q → P) (a b : Q → ℝ) (ha : ∀ z, 0 ≤ a z)
    (hb : ∀ z, 0 ≤ b z) (hab : ∀ z, 0 < a z + b z)
    (hrows : ∀ z, Z.rows z (normalVec j) = 0)
    (hform : ∀ z u v, Z.form z u v = a z * X.form (π z) u v +
      b z * modelForm X.framing (p : ℕ) (π z) u v) :
    IsWallLine Z := by
  have hm := modelForm_normalVec (hX.framing_last h) (p : ℕ)
  have hone : (normalVec j) (Fin.last (j + 1)) = 1 := by simp [normalVec]
  refine ⟨hrows, fun z v ↦ ?_, fun z ↦ ?_⟩
  · rw [hform, hform, hm, hm, hone, hX.form_single]
    ring
  · rw [hform, hm, hone]
    rcases (ha z).lt_or_eq with hz | hz
    · linarith [mul_pos hz (hX.coeff_pos (π z)), hb z]
    · have := hab z
      rw [← hz] at this ⊢
      linarith

/-- The rows following the framing do not see the last vector. -/
theorem alignedData_normalVec (s : P) : X.alignedData s (normalVec j) = 0 := by
  refine timedRow_normalVec fun l ↦ ?_
  cases l using Fin.lastCases with
  | last => rw [alignedRows_last]; exact hX.framing_last h s _
  | cast l =>
    have h₀ : frameProjection (X.framing s).1 (normalVec j) = 0 :=
      frameProjection_eq_zero_of_rows (Models.framingRows_single_last (hX.framing_last h s))
    have e := dotProduct_frameProjection (X.framing s).1
      (X.label s (CobordismGeneral.Generation.labelIndex (X.framing s) l.castSucc)) (normalVec j)
    rw [h₀, dotProduct_zero, dotProduct_single, mul_one] at e
    rw [alignedRows_castSucc]
    exact e

/-- Nor do the scaled rows. -/
theorem scaled_normalVec (s : P) : h.scaled s (normalVec j) = 0 := by
  funext r
  have e := congrFun (hX.alignedData_normalVec h s) r
  simp only [IsLineData.scaled, ContinuousMap.coe_mk, scaledRows_apply]
  split_ifs
  · rw [hX.rows_single]
  · change _ * X.alignedData s (normalVec j) r = 0
    rw [e, Pi.zero_apply, mul_zero]

/-- **Growing data are across the wall.** -/
theorem isWallLine_growing : IsWallLine h.growing :=
  hX.of_combination h Prod.fst (fun z ↦ (1 - (z.2 : ℝ)) + z.2 * h.formRate z.1) (fun _ ↦ 0)
    (fun z ↦ by nlinarith [h.one_le_formRate z.1, z.2.2.1, z.2.2.2]) (fun _ ↦ le_rfl)
    (fun z ↦ by nlinarith [h.one_le_formRate z.1, z.2.2.1, z.2.2.2])
    (fun z ↦ hX.rows_single z.1) fun z u v ↦ by
      simp [IsLineData.growing, LineData.withData]
      ring

/-- **Raising data are across the wall.** -/
theorem isWallLine_raising : IsWallLine h.raising :=
  hX.of_combination h Prod.fst (fun z ↦ h.formRate z.1) (fun _ ↦ 0)
    (fun z ↦ zero_le_one.trans (h.one_le_formRate z.1)) (fun _ ↦ le_rfl)
    (fun z ↦ by linarith [h.one_le_formRate z.1])
    (fun z ↦ by
      simp [IsLineData.raising, IsLineData.far, IsLineData.raised, LineData.withData,
        hX.rows_single, hX.scaled_normalVec h])
    fun z u v ↦ by simp [IsLineData.raising, IsLineData.far, IsLineData.raised, LineData.withData]

/-- **Following data are across the wall.** -/
theorem isWallLine_following : IsWallLine h.following :=
  hX.of_combination h Prod.fst (fun z ↦ h.formRate z.1) (fun _ ↦ 0)
    (fun z ↦ zero_le_one.trans (h.one_le_formRate z.1)) (fun _ ↦ le_rfl)
    (fun z ↦ by linarith [h.one_le_formRate z.1])
    (fun z ↦ by
      simp [IsLineData.following, IsLineData.far, IsLineData.aligning, LineData.withData,
        hX.alignedData_normalVec h, hX.scaled_normalVec h])
    fun z u v ↦ by
      simp [IsLineData.following, IsLineData.far, IsLineData.aligning, LineData.withData]

/-- **Straightening data are across the wall.** -/
theorem isWallLine_straightening : IsWallLine h.straightening :=
  hX.of_combination h Prod.fst (fun z ↦ h.formRate z.1 * (1 - (z.2 : ℝ)))
    (fun z ↦ h.formRate z.1 * (z.2 : ℝ))
    (fun z ↦ mul_nonneg (zero_le_one.trans (h.one_le_formRate z.1)) (sub_nonneg.2 z.2.2.2))
    (fun z ↦ mul_nonneg (zero_le_one.trans (h.one_le_formRate z.1)) z.2.2.1)
    (fun z ↦ by
      rw [← mul_add, sub_add_cancel, mul_one]
      exact one_pos.trans_le (h.one_le_formRate z.1))
    (fun z ↦ by
      simp [IsLineData.straightening, IsLineData.far, LineData.standardising, LineData.withData,
        hX.alignedData_normalVec h, timedRow_normalVec (hX.framing_last h z.1)])
    fun z u v ↦ by
      simp [IsLineData.straightening, IsLineData.far, LineData.standardising, LineData.withData]
      ring

/-- **Normalising data are across the wall.** -/
theorem isWallLine_normalising : IsWallLine h.normalising :=
  hX.of_combination h Prod.fst (fun _ ↦ 0)
    (fun z ↦ (1 - (z.2 : ℝ)) * h.formRate z.1 + z.2) (fun _ ↦ le_rfl)
    (fun z ↦ by nlinarith [h.one_le_formRate z.1, z.2.2.1, z.2.2.2])
    (fun z ↦ by nlinarith [h.one_le_formRate z.1, z.2.2.1, z.2.2.2])
    (fun z ↦ by
      simp [IsLineData.normalising, IsLineData.far, LineData.withData,
        timedRow_normalVec (hX.framing_last h z.1)])
    fun z u v ↦ by
      simp [IsLineData.normalising, IsLineData.far, IsLineData.shrinkingForm, LineData.withData]
      ring

end IsWallLine

end CobordismProgram.Transfer
