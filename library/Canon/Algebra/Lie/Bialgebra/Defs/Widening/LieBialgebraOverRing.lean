import Canon.Algebra.Lie.Bialgebra.Defs
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.Tactic.Module

noncomputable section

open TensorProduct

namespace LieBialgebra.WideningOverRing

section

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable (R : Type*) [CommRing R]

/-- The abelian Lie algebra `R × R` with the cocommutator `δ (a, b) = b • (e₁ ⊗ e₂ - e₂ ⊗ e₁)`
(`e₁ = (1, 0)`, `e₂ = (0, 1)`), over any commutative ring `R`.
See more: drinfeld-icm-1986, §3, DEFINITION (unnumbered), pdf p. 904.
Catalogue: qt-def-lie-bialgebra. -/
def dualAff : LieBialgebra R (R × R) where
  cobracket := (LinearMap.snd R R R).smulRight
    (((1, 0) : R × R) ⊗ₜ ((0, 1) : R × R) - ((0, 1) : R × R) ⊗ₜ ((1, 0) : R × R))
  cobracket_mem_span a := by
    rw [LinearMap.smulRight_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(1, 0), (0, 1), rfl⟩)
  coJacobi := LinearMap.ext fun a => by
    simp [TensorProduct.tmul_sub, TensorProduct.sub_tmul]
    module
  cocycle := Subtype.ext <| LinearMap.ext fun a => LinearMap.ext fun b => by
    simp [LieModule.lie_tmul_right, Ring.lie_def, mul_comm]

/-- The cocommutator of `dualAff` at `e₂ = (0, 1)` is `e₁ ⊗ e₂ - e₂ ⊗ e₁`.
See more: drinfeld-icm-1986, §3, DEFINITION (unnumbered), pdf p. 904.
Catalogue: qt-def-lie-bialgebra. -/
theorem dualAff_cobracket_e₂ :
    (dualAff R).cobracket ((0, 1) : R × R) =
      ((1, 0) : R × R) ⊗ₜ ((0, 1) : R × R) - ((0, 1) : R × R) ⊗ₜ ((1, 0) : R × R) := by
  simp [dualAff]

/-- Over a nontrivial ring the cocommutator of `dualAff` is nonzero: the pairing
`a ⊗ b ↦ a₁ b₂` takes the value `1` on `δ e₂`.
See more: drinfeld-icm-1986, §3, DEFINITION (unnumbered), pdf p. 904.
Catalogue: qt-def-lie-bialgebra. -/
theorem dualAff_cobracket_ne_zero [Nontrivial R] : (dualAff R).cobracket ≠ 0 := by
  intro h
  have := congrArg (TensorProduct.lift ((LinearMap.mul R R).compl₁₂
    (LinearMap.fst R R R) (LinearMap.snd R R R))) (LinearMap.congr_fun h ((0, 1) : R × R))
  simp [dualAff_cobracket_e₂] at this

/-- The declaration holds over `ℤ`: `dualAff ℤ` is a Lie bialgebra on `ℤ × ℤ` whose cocommutator
is nonzero (a witness other than the zero cocommutator).
See more: drinfeld-icm-1986, §3, DEFINITION (unnumbered), pdf p. 904.
Catalogue: qt-def-lie-bialgebra. -/
theorem exists_over_int : ∃ B : LieBialgebra ℤ (ℤ × ℤ), B.cobracket ≠ 0 :=
  ⟨dualAff ℤ, dualAff_cobracket_ne_zero ℤ⟩

/-- The print's standing assumption fails at that instance: the base ring `ℤ` is not a field
(the print takes a vector space, so a field of scalars).
See more: drinfeld-icm-1986, §3, DEFINITION (unnumbered), pdf p. 904.
Catalogue: qt-def-lie-bialgebra. -/
theorem not_isField_int : ¬ IsField ℤ :=
  Int.not_isField

/-- The printed case back: the same construction over the field `ℚ` is a Lie bialgebra on the
vector space `ℚ × ℚ` with nonzero cocommutator, and `ℚ` is a field.
See more: drinfeld-icm-1986, §3, DEFINITION (unnumbered), pdf p. 904.
Catalogue: qt-def-lie-bialgebra. -/
theorem exists_over_rat : IsField ℚ ∧ ∃ B : LieBialgebra ℚ (ℚ × ℚ), B.cobracket ≠ 0 :=
  ⟨Field.toIsField ℚ, dualAff ℚ, dualAff_cobracket_ne_zero ℚ⟩

end

end LieBialgebra.WideningOverRing
