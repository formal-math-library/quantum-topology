/-
Coordinates on the rational first homology of the standard surface.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Homology
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Windings

/-!
# Coordinates dual to the rational classes of the meridians and parallels

## Main results

* `FiniteTypeFoundations.CylinderLie.meridianCoord_meridian` and the three like it.
* `FiniteTypeFoundations.CylinderLie.isIntersectionForm_standardForm`: the form
  `∑ aᵢ ∧ bᵢ` of the coordinates is an intersection form.
-/

open scoped TensorProduct

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

variable {g : ℕ}

/-- A winding as a functional on `H_ℚ`. -/
def rationalWinding (f : C(standardSurface g, Circle)) : RationalHomology g →ₗ[ℚ] ℚ :=
  ((TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ).toLinearMap ∘ₗ
    LinearMap.baseChange ℚ (Windings.winding f) :)

theorem baseChange_winding_apply (f : C(standardSurface g, Circle))
    (x : firstHomology (standardSurface g)) :
    ((TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ).toLinearMap ∘ₗ
      LinearMap.baseChange ℚ (Windings.winding f)) ((1 : ℚ) ⊗ₜ[ℤ] x) =
        (Windings.winding f x : ℚ) := by
  simp [zsmul_eq_mul]

theorem rationalWinding_meridian (f : C(standardSurface g, Circle)) (j : Fin g) :
    rationalWinding f (rationalMeridian j) = (Windings.winding f (meridianClass j) : ℚ) :=
  baseChange_winding_apply f _

theorem rationalWinding_parallel (f : C(standardSurface g, Circle)) (j : Fin g) :
    rationalWinding f (rationalParallel j) = (Windings.winding f (parallelClass j) : ℚ) :=
  baseChange_winding_apply f _

/-- The coordinate along the meridian of handle `i`. -/
def meridianCoord (i : Fin g) : RationalHomology g →ₗ[ℚ] ℚ :=
  rationalWinding (HandleTwist.angleMap i)

/-- The coordinate along the parallel of handle `i`. -/
def parallelCoord (i : Fin g) : RationalHomology g →ₗ[ℚ] ℚ :=
  -rationalWinding (Windings.alongMap i)

theorem meridianCoord_meridian (i j : Fin g) :
    meridianCoord i (rationalMeridian j) = if i = j then 1 else 0 := by
  rw [meridianCoord, rationalWinding_meridian, Windings.core_meridianClass]
  split_ifs <;> simp

theorem meridianCoord_parallel (i j : Fin g) : meridianCoord i (rationalParallel j) = 0 := by
  rw [meridianCoord, rationalWinding_parallel, Windings.core_parallelClass]
  simp

theorem parallelCoord_meridian (i j : Fin g) : parallelCoord i (rationalMeridian j) = 0 := by
  rw [parallelCoord, LinearMap.neg_apply, rationalWinding_meridian,
    Windings.along_meridianClass]
  simp

theorem parallelCoord_parallel (i j : Fin g) :
    parallelCoord i (rationalParallel j) = if i = j then 1 else 0 := by
  rw [parallelCoord, LinearMap.neg_apply, rationalWinding_parallel,
    Windings.along_parallelClass]
  split_ifs <;> simp

/-- The form `∑ aᵢ ∧ bᵢ` of the coordinates. -/
def standardForm (g : ℕ) : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ :=
  ∑ i : Fin g, ((meridianCoord i).smulRight (parallelCoord i) -
    (parallelCoord i).smulRight (meridianCoord i))

theorem isIntersectionForm_standardForm (g : ℕ) : IsIntersectionForm (standardForm g) := by
  refine ⟨fun x => ?_, fun i j => ⟨?_, ?_, ?_⟩⟩ <;>
  simp [standardForm, LinearMap.sum_apply, meridianCoord_meridian, meridianCoord_parallel,
    parallelCoord_meridian, parallelCoord_parallel, mul_comm, eq_comm]

end FiniteTypeFoundations.CylinderLie

end
