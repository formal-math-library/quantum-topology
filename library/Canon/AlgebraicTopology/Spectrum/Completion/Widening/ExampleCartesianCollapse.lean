import Canon.AlgebraicTopology.Spectrum.Completion
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

universe v u

open CategoryTheory Limits MonoidalCategory

namespace CartesianCollapse

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasFiniteProducts C]

/-- With the cartesian monoidal structure, every object of a pretriangulated category with
finite products has finite type mod `p`: the unit is terminal, hence a zero object, so each
`[𝟙⟦k⟧, X ⊗ C_p]` has at most one element. -/
theorem finiteTypeModP_of_cartesian (p : ℕ) [Fact p.Prime] (X : C) :
    (letI : CartesianMonoidalCategory C := .ofHasFiniteProducts
    Pretriangulated.FiniteTypeModP p X) := by
  let _ : CartesianMonoidalCategory C := .ofHasFiniteProducts
  intro M k
  have h1 : IsZero (𝟙_ C) :=
    (IsZero.iff_id_eq_zero _).2 (CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _)
  have hk : IsZero ((𝟙_ C)⟦k⟧) := (shiftFunctor C k).map_isZero h1
  have : Subsingleton ((𝟙_ C)⟦k⟧ ⟶ M.reduction X) := ⟨fun f g => hk.eq_of_src f g⟩
  infer_instance

/-- With the cartesian monoidal structure, the reduction `X/pⁿ = X ⊗ C_{pⁿ}` of a non-zero
object is never zero, for `n = 0` too: `X` is a retract of `X ⊗ Y` for every `Y`. -/
theorem reduction_not_isZero_of_cartesian (p : ℕ) [Fact p.Prime] (n : ℕ) (X : C)
    (hX : ¬ IsZero X) :
    (letI : CartesianMonoidalCategory C := .ofHasFiniteProducts
    ∀ M : Pretriangulated.MooreSpectrum C p n, ¬ IsZero (M.reduction X)) := by
  let _ : CartesianMonoidalCategory C := .ofHasFiniteProducts
  intro M hz
  apply hX
  rw [IsZero.iff_id_eq_zero]
  rw [← CartesianMonoidalCategory.lift_fst (𝟙 X) (0 : X ⟶ M.obj),
    hz.eq_of_tgt (CartesianMonoidalCategory.lift (𝟙 X) (0 : X ⟶ M.obj)) 0, zero_comp]

end CartesianCollapse
