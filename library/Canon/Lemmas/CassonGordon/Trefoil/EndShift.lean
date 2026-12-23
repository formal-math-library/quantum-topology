/-
The segment towards the translation by cusp in the coordinates of the ends.
-/
import Canon.Lemmas.CassonGordon.Trefoil.CapCoordinates
import Canon.Lemmas.CassonGordon.Trefoil.FibreShift

/-!
# The segment in the coordinates of the ends

In the parameters of the end at the `j`th pole the segment of translations towards the translation
by `cusp` is the segment of a vector in the two angular coordinates of the fibre.

## Main definitions

* `Knot.CassonGordon.Hex.paramVector`.

## Main results

* `Knot.CassonGordon.Hex.segmentShift_endPoint`, `Knot.CassonGordon.Hex.capPoint_add_paramVector`.
-/

open Manifold (FlatTorus)
open Manifold.FlatTorus (proj latticeMap)

noncomputable section

namespace Knot.CassonGordon.Hex

/-- The vector of the segment in the parameters of the end at the `j`th pole. -/
def paramVector (j : ZMod 3) : EuclideanSpace ℝ (Fin 4) :=
  ![!₂[0, 0, 1 / 3, 0], !₂[0, 1, -2 / 3, 0], !₂[0, -1, 1 / 3, 0]] j

theorem paramVector_zero_coord (j : ZMod 3) : paramVector j 0 = 0 := by
  fin_cases j <;> rfl

theorem paramVector_three_coord (j : ZMod 3) : paramVector j 3 = 0 := by
  fin_cases j <;> rfl

theorem add_smul_paramVector_mem (j : ZMod 3) (t : ℝ) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ Param) : y + t • paramVector j ∈ Param := by
  simpa [Param, paramVector_zero_coord] using hy

/-- The turns carry the vector in the fibre to that of `cusp`. -/
theorem turn_iterate_proj_paramVector (j : ZMod 3) (t : ℝ) :
    turn^[j.val] (proj (!₂[t * (paramVector j 1 + 2 * paramVector j 2), t * paramVector j 2] :
      Plane)) = proj (!₂[t * (2 / 3), t * (1 / 3)] : Plane) := by
  fin_cases j
  · simp [paramVector]; norm_num; rfl
  · simp only [paramVector, ZMod.val]
    simp [turn_proj]
    congr 1
    ext i
    fin_cases i <;> simp [Manifold.FlatTorus.latticeMap_apply, Fin.sum_univ_two, turnMatrix] <;>
      ring
  · simp only [paramVector, ZMod.val]
    simp [turn_proj]
    congr 1
    ext i
    fin_cases i <;> simp [Manifold.FlatTorus.latticeMap_apply, Fin.sum_univ_two, turnMatrix] <;>
      ring

/-- **The segment on an end.** -/
theorem segmentShift_endPoint (j : ZMod 3) (t : unitInterval) (y : EuclideanSpace ℝ (Fin 4)) :
    segmentShift fibreVector (t, endPoint j y) = endPoint j (y + (t : ℝ) • paramVector j) := by
  rw [← join₄_fibre_base (segmentShift fibreVector (t, endPoint j y)),
    ← join₄_fibre_base (endPoint j (y + _)), base_segmentShift_fibreVector]
  congr 1
  · rw [fibre_endPoint]
    refine Eq.trans (b := proj (!₂[(t : ℝ) * (2 / 3), (t : ℝ) * (1 / 3)] : Plane) +
      fibre (d := 2) (endPoint j y)) ?_ ?_
    · rw [segmentShift_apply, Manifold.FlatTorus.addDiffeo_apply]
      funext i
      fin_cases i <;> simp [fibre, fibreVector] <;> rfl
    · rw [fibre_endPoint, ← turn_iterate_proj_paramVector j, ← turn_iterate_add,
        ← Manifold.FlatTorus.proj_add]
      congr 2
      ext i
      fin_cases i <;> simp <;> ring
  · rw [base_endPoint, base_endPoint]
    simp [slopeParam, paramVector_zero_coord, paramVector_three_coord]

/-- The vector ends at the translation `(1, 0)` of the caps. -/
theorem capPoint_add_paramVector (j : ZMod 3) (y : EuclideanSpace ℝ (Fin 4)) :
    capPoint j (y + paramVector j) = capAct (1, 0) (capPoint j y) := by
  rw [capAct, capPoint, capPoint, Manifold.FlatTorus.addDiffeo_apply,
    ← Manifold.FlatTorus.proj_add, Manifold.FlatTorus.proj_eq_proj_iff]
  have hp : Manifold.polar (2 * Real.pi) (y 0 + paramVector j 0, y 1 + paramVector j 1) =
      Manifold.polar (2 * Real.pi) (y 0, y 1) := by
    fin_cases j <;> simp [paramVector, Manifold.polar, mul_add, Complex.exp_add, add_mul]
    simp [Complex.exp_neg]
  intro i
  fin_cases i
  · exact ⟨0, by simp [capLift, capVector, hp]⟩
  · exact ⟨0, by simp [capLift, capVector, hp]⟩
  · fin_cases j
    · exact ⟨0, by simp [capLift, capVector, paramVector, ZMod.val_one]; ring⟩
    · exact ⟨1, by simp [capLift, capVector, paramVector, ZMod.val_one]; ring⟩
    · exact ⟨0, by simp [capLift, capVector, paramVector, ZMod.val_one]; ring⟩
  · exact ⟨0, by simp [capLift, capVector, paramVector_three_coord]⟩

end Knot.CassonGordon.Hex

end
