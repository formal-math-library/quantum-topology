import Canon.CategoryTheory.Bicategory.Morita.Algebra
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Matrix.Basis

namespace CategoryTheory.MoritaBimodOverInt

open CategoryTheory Opposite

/-- The ring `M₂(ℤ)` of `2 × 2` integer matrices.

See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.8.
Catalogue: qt-def-the-bicategory-bimod. -/
abbrev MatZ : Type := Matrix (Fin 2) (Fin 2) ℤ

/-- An integer matrix as an endomorphism of the single object of the one-object category of
`M₂(ℤ)`.

See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.8.
Catalogue: qt-def-the-bicategory-bimod. -/
abbrev homZ (x : MatZ) : SingleObj.star MatZ ⟶ SingleObj.star MatZ := x

/-- The dropped assumption fails at `k = ℤ`: `ℤ` is not a field.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Appendix A, opening paragraph, p. 55.
Catalogue: qt-def-the-bicategory-bimod. -/
theorem int_not_isField : ¬ IsField ℤ :=
  Int.not_isField

/-- The identity bimodule of the one-object `ℤ`-linear category of `M₂(ℤ)`: the Hom-functor
`(⋆, ⋆) ↦ M₂(ℤ)`, a linear profunctor over `k = ℤ`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.8.
Catalogue: qt-def-the-bicategory-bimod. -/
abbrev idMatZ : LinearProfunctor ℤ (SingleObj MatZ) (SingleObj MatZ) :=
  LinearProfunctor.id ℤ (SingleObj MatZ)

/-- In the identity bimodule of `M₂(ℤ)` over `ℤ`, `E₁₂` acting covariantly (postcomposition,
`x ↦ E₁₂ x`) sends `E₂₁` to `E₁₁`, and acting contravariantly (precomposition, `x ↦ x E₁₂`) sends
`E₂₁` to `E₂₂`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.8.
Catalogue: qt-def-the-bicategory-bimod. -/
theorem idMatZ_actions :
    ((idMatZ.functor.obj (op (SingleObj.star MatZ))).map (X := SingleObj.star MatZ)
        (Y := SingleObj.star MatZ) (homZ (Matrix.single 0 1 1))).hom
        (homZ (Matrix.single 1 0 1)) = homZ (Matrix.single 0 0 1) ∧
    ((idMatZ.functor.map (X := op (SingleObj.star MatZ)) (Y := op (SingleObj.star MatZ))
        (homZ (Matrix.single 0 1 1)).op).app (SingleObj.star MatZ)).hom
        (homZ (Matrix.single 1 0 1)) = homZ (Matrix.single 1 1 1) := by
  constructor
  · change Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ) * Matrix.single 1 0 1 =
      Matrix.single 0 0 1
    rw [Matrix.single_mul_single_same, mul_one]
  · change Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ) * Matrix.single 0 1 1 =
      Matrix.single 1 1 1
    rw [Matrix.single_mul_single_same, mul_one]

/-- The composite of the identity bimodule of `M₂(ℤ)` with itself over `ℤ`: the coend
`∫^⋆ M₂(ℤ) ⊗_ℤ M₂(ℤ)` exists in `ModuleCat ℤ`, so `LinearProfunctor.comp` applies at `k = ℤ`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.8.
Catalogue: qt-def-the-bicategory-bimod. -/
noncomputable abbrev idMatZSquared : LinearProfunctor ℤ (SingleObj MatZ) (SingleObj MatZ) :=
  idMatZ.comp idMatZ

/-- The printed case is given back: at `k = ℂ`, which is algebraically closed, linear
profunctors on the one-object `ℂ`-linear category of `M₂(ℂ)` exist, the identity bimodule among
them.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.8.
Catalogue: qt-def-the-bicategory-bimod. -/
theorem complex_printed_case :
    IsAlgClosed ℂ ∧ Nonempty (LinearProfunctor ℂ (SingleObj (Matrix (Fin 2) (Fin 2) ℂ))
      (SingleObj (Matrix (Fin 2) (Fin 2) ℂ))) :=
  ⟨Complex.isAlgClosed, ⟨LinearProfunctor.id ℂ (SingleObj (Matrix (Fin 2) (Fin 2) ℂ))⟩⟩

end CategoryTheory.MoritaBimodOverInt
