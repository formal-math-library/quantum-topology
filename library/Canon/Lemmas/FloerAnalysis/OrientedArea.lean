/-
The oriented area of a linear map of the plane.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The oriented area of a linear map of the plane

The oriented area of the image of the unit square under a real linear map of the plane is the
determinant of the map.  It is multiplicative, and a map of non-zero area is an isomorphism.

## Main results

* `FloerAnalysis.det_eq_im_conj_mul`: the determinant from the values at `1` and `i`.
* `FloerAnalysis.Cells.area_comp`: the area of a composite is the product of the areas.
* `FloerAnalysis.Cells.exists_equiv_of_area_ne_zero`: a map of non-zero area is an isomorphism.
-/

noncomputable section

open scoped ComplexConjugate

namespace FloerAnalysis

/-- The determinant of a real linear map of the plane from its values at `1` and `i`. -/
theorem det_eq_im_conj_mul (L : ℂ →L[ℝ] ℂ) : L.det = (conj (L 1) * L Complex.I).im := by
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.mul_im]
  ring

namespace Cells

/-- The oriented area of the image of the unit square under a real linear map of the plane. -/
def area (L : ℂ →L[ℝ] ℂ) : ℝ := (conj (L 1) * L Complex.I).im

/-- A linear map of the plane multiplies oriented areas by its own. -/
theorem im_conj_mul_map (L : ℂ →L[ℝ] ℂ) (x y : ℂ) :
    (conj (L x) * L y).im = area L * (conj x * y).im := by
  have h : ∀ z : ℂ, L z = z.re • L 1 + z.im • L Complex.I := fun z => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [h x, h y, area]
  simp only [Complex.real_smul, map_add, map_mul, Complex.conj_ofReal, Complex.mul_im,
    Complex.mul_re, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The area of a composite is the product of the areas. -/
theorem area_comp (L M : ℂ →L[ℝ] ℂ) : area (L.comp M) = area L * area M := by
  rw [area, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, im_conj_mul_map]
  rfl

/-- The area of the identity is one. -/
theorem area_id : area (ContinuousLinearMap.id ℝ ℂ) = 1 := by simp [area]

/-- Multiplication by a complex number has area its squared norm. -/
theorem area_mul_pos {k : ℂ} (hk : k ≠ 0) :
    0 < area ((ContinuousLinearMap.toSpanSingleton ℂ k).restrictScalars ℝ) := by
  have : area ((ContinuousLinearMap.toSpanSingleton ℂ k).restrictScalars ℝ) = Complex.normSq k := by
    simp [area, Complex.normSq_apply]
  rw [this]
  exact Complex.normSq_pos.2 hk

/-- A linear map of non-zero area is an isomorphism. -/
theorem exists_equiv_of_area_ne_zero {L : ℂ →L[ℝ] ℂ} (hL : area L ≠ 0) :
    ∃ e : ℂ ≃L[ℝ] ℂ, (e : ℂ →L[ℝ] ℂ) = L := by
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 := im_conj_mul_map L 1 x
    have h2 := im_conj_mul_map L Complex.I x
    simp [hx, hL] at h1 h2
    apply Complex.ext <;> simp_all
  exact ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun x => rfl⟩

end Cells

end FloerAnalysis
