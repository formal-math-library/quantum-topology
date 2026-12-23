import Canon.CategoryTheory.Bicategory.Morita.Algebra
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Linarith

namespace CategoryTheory.MoritaAlgOverRat

open CategoryTheory MonoidalCategory

attribute [local instance] Bimod.monBicategory

/-- The `ℚ`-algebra `M₂(ℚ)` of `2 × 2` rational matrices.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition A.1.
Catalogue: qt-def-morita-2-category-of-algebras-bimodules-and-bimodule-maps. -/
abbrev MatQ : AlgCat ℚ := AlgCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ)

/-- The dropped assumption fails at `K = ℚ`: `ℚ` is not algebraically closed, since `-1` has no
square root in `ℚ`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Appendix A, opening paragraph, p. 55.
Catalogue: qt-def-morita-2-category-of-algebras-bimodules-and-bimodule-maps. -/
theorem rat_not_isAlgClosed : ¬ IsAlgClosed ℚ := fun _ => by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℚ) (n := 2) (by norm_num)
  nlinarith [sq_nonneg z]

/-- In `ALG_ℚ` (the bicategory `MoritaAlg.bicategory ℚ`), the identity 1-cell of `M₂(ℚ)` has
carrier `M₂(ℚ)`, and its left action sends `E₁₂ ⊗ E₂₁` to `E₁₂ E₂₁ = E₁₁`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition A.1.
Catalogue: qt-def-morita-2-category-of-algebras-bimodules-and-bimodule-maps. -/
theorem id_matQ_actLeft :
    ((𝟙 (MoritaAlg.of MatQ) : MoritaAlg.of MatQ ⟶ MoritaAlg.of MatQ).hom.X : Type) =
        Matrix (Fin 2) (Fin 2) ℚ ∧
      (𝟙 (MoritaAlg.of MatQ) : MoritaAlg.of MatQ ⟶ MoritaAlg.of MatQ).hom.actLeft.hom
        ((Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ) ⊗ₜ[ℚ]
          (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℚ)) =
        (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  refine ⟨rfl, ?_⟩
  change Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) * Matrix.single 1 0 1 = Matrix.single 0 0 1
  rw [Matrix.single_mul_single_same, mul_one]

/-- At `K = ℂ`, which is algebraically closed, `ALG_ℂ` is nonempty.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition A.1.
Catalogue: qt-def-morita-2-category-of-algebras-bimodules-and-bimodule-maps. -/
theorem complex_printed_case : IsAlgClosed ℂ ∧ Nonempty (MoritaAlg ℂ) :=
  ⟨Complex.isAlgClosed, ⟨MoritaAlg.of (AlgCat.of ℂ ℂ)⟩⟩

end CategoryTheory.MoritaAlgOverRat
