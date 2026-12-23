/-
The phase of the surgery formula in a unitary modular category.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.CutPositivity

/-!
# The phase of a unitary modular category

In a unitary modular category with positive dimensions `D / Δ`, for `Δ` the Gauss sum of the
inverse twists, has absolute value one.

## Main results

* `Canon.HasPositiveDimensions.mul_conj_phase`: the phase has absolute value one.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped ComplexConjugate

universe v u

namespace Canon

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsModularCategory ℂ C] [∀ s : SimpleClass C, HasScalarEnd_o ℂ s.rep]
  [Finite (SimpleClass C)] {D : ℂ}

/-- In a unitary category with positive dimensions the phase `D / Δ` has absolute value one. -/
theorem HasPositiveDimensions.mul_conj_phase (h : HasPositiveDimensions C) (hU : IsUnitary C)
    (hD : D ^ 2 = sphericalDim ℂ C) :
    D / gaussSumInv ℂ C * conj (D / gaussSumInv ℂ C) = 1 := by
  classical
  have : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hS := IsModularCategory.isUnit_sMatrix (k := ℂ) (C := C)
  have hmul : gaussSum ℂ C * gaussSumInv ℂ C = D ^ 2 := by
    rw [gaussSum_mul_gaussSumInv hS, hD]
  have hD0 : D ≠ 0 := fun h0 => sphericalDim_ne_zero_of_isUnit_sMatrix hS
    (by rw [← hD, h0]; ring)
  rw [map_div₀, h.conj_sqrt_sphericalDim hD, h.gaussSumInv_eq_conj hU, Complex.conj_conj,
    div_mul_div_comm, ← sq, ← hmul, ← h.gaussSumInv_eq_conj hU,
    mul_comm (gaussSum ℂ C), div_self]
  rw [mul_comm, hmul]
  exact pow_ne_zero 2 hD0

end Canon

end
