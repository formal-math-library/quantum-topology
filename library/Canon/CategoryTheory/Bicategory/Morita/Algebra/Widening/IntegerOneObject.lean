import Canon.CategoryTheory.Bicategory.Morita.Algebra
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Matrix.Basis

namespace CategoryTheory.MoritaOneObjectOverInt

open CategoryTheory Opposite

/-- The ring `M₂(ℤ)` of `2 × 2` integer matrices, a `ℤ`-algebra.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §A.2, unnumbered (prose following the sub-2-categories).
Catalogue: qt-con-algebras-as-one-object-enriched-categories. -/
abbrev MatZ : Type := Matrix (Fin 2) (Fin 2) ℤ

/-- An integer matrix as an endomorphism of the single object of the one-object category of
`M₂(ℤ)`.

See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §A.2, unnumbered (prose following the sub-2-categories).
Catalogue: qt-con-algebras-as-one-object-enriched-categories. -/
abbrev homZ (x : MatZ) : SingleObj.star MatZ ⟶ SingleObj.star MatZ := x

/-- The dropped assumption fails at `k = ℤ`: `ℤ` is not a field (so not an algebraically closed
field, as the source takes `k`).
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Appendix A, opening paragraph, p. 55.
Catalogue: qt-con-algebras-as-one-object-enriched-categories. -/
theorem int_not_isField : ¬ IsField ℤ :=
  Int.not_isField

/-- `SingleObj.linear` elaborates at `k = ℤ`, `A = M₂(ℤ)`. Its field `smul_comp` at `2`, `E₂₁` and
`E₁₂`:
`(2 • E₂₁) ≫ E₁₂ = 2 • (E₁₂ E₂₁) = 2 • E₁₁`. The equation holds for any `Linear ℤ` structure on this
category; it does not test the body of the instance.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §A.2, unnumbered (prose following the sub-2-categories).
Catalogue: qt-con-algebras-as-one-object-enriched-categories. -/
theorem singleObj_linear_int :
    letI := SingleObj.linear ℤ MatZ
    ((2 : ℤ) • homZ (Matrix.single 1 0 1)) ≫ homZ (Matrix.single 0 1 1) =
      (2 : ℤ) • homZ (Matrix.single 0 0 1) :=
  have h : homZ (Matrix.single 1 0 1) ≫ homZ (Matrix.single 0 1 1) =
      homZ (Matrix.single 0 0 1) := by
    change Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ) * Matrix.single 1 0 1 =
      Matrix.single 0 0 1
    rw [Matrix.single_mul_single_same, mul_one]
  letI := SingleObj.linear ℤ MatZ
  ((SingleObj.linear ℤ MatZ).smul_comp _ _ _ 2 (homZ _) (homZ _)).trans (congrArg _ h)

/-- The regular `(M₂(ℤ), M₂(ℤ))`-bimodule `M₂(ℤ)` over `k = ℤ`, as a bimodule of one-object
`ℤ`-linear categories.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §A.2, unnumbered (prose following the sub-2-categories).
Catalogue: qt-con-algebras-as-one-object-enriched-categories. -/
abbrev regularInt : LinearProfunctor ℤ (SingleObj MatZ) (SingleObj MatZ) :=
  LinearProfunctor.ofBimodule ℤ MatZ MatZ MatZ

/-- In the regular bimodule of `M₂(ℤ)` over `ℤ`, `E₁₂` acting covariantly on `E₂₁` gives
`E₁₂ E₂₁ = E₁₁`, and acting contravariantly gives `E₂₁ E₁₂ = E₂₂`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §A.2, unnumbered (prose following the sub-2-categories).
Catalogue: qt-con-algebras-as-one-object-enriched-categories. -/
theorem regularInt_actions :
    ((regularInt.functor.obj (op (SingleObj.star MatZ))).map
        (X := SingleObj.star MatZ) (Y := SingleObj.star MatZ) (Matrix.single 0 1 1)).hom
        (Matrix.single 1 0 1) = (Matrix.single 0 0 1 : MatZ) ∧
    ((regularInt.functor.map (X := op (SingleObj.star MatZ)) (Y := op (SingleObj.star MatZ))
        (show SingleObj.star MatZ ⟶ SingleObj.star MatZ from Matrix.single 0 1 1).op).app
        (SingleObj.star MatZ)).hom (Matrix.single 1 0 1) = (Matrix.single 1 1 1 : MatZ) := by
  constructor
  · change Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ) * Matrix.single 1 0 1 =
      Matrix.single 0 0 1
    rw [Matrix.single_mul_single_same, mul_one]
  · change Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ) * Matrix.single 0 1 1 =
      Matrix.single 1 1 1
    rw [Matrix.single_mul_single_same, mul_one]

/-- The bimodule map `m ↦ 2 • m` of the regular `(M₂(ℤ), M₂(ℤ))`-bimodule, as a 2-cell of
bimodules of one-object `ℤ`-linear categories.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §A.2, unnumbered (prose following the sub-2-categories).
Catalogue: qt-con-algebras-as-one-object-enriched-categories. -/
abbrev doubleInt : regularInt ⟶ regularInt :=
  LinearProfunctor.ofBimoduleMap ℤ MatZ MatZ ((2 : ℤ) • LinearMap.id)
    (fun a m => smul_comm (2 : ℤ) a m) (fun b m => smul_comm (2 : ℤ) b m)

/-- The 2-cell `doubleInt` at the single object sends `E₂₁` to `E₂₁ + E₂₁`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §A.2, unnumbered (prose following the sub-2-categories).
Catalogue: qt-con-algebras-as-one-object-enriched-categories. -/
theorem doubleInt_app :
    ((doubleInt.hom.app (op (SingleObj.star MatZ))).app (SingleObj.star MatZ)).hom
        (Matrix.single 1 0 1) = (Matrix.single 1 0 1 + Matrix.single 1 0 1 : MatZ) :=
  two_smul ℤ _

/-- At `k = ℂ`, which is algebraically closed, some bimodule of the one-object `ℂ`-linear categories
of
`M₂(ℂ)` exists; the statement shows existence only and does not name the regular bimodule.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §A.2, unnumbered (prose following the sub-2-categories).
Catalogue: qt-con-algebras-as-one-object-enriched-categories. -/
theorem complex_printed_case :
    IsAlgClosed ℂ ∧ Nonempty (LinearProfunctor ℂ (SingleObj (Matrix (Fin 2) (Fin 2) ℂ))
      (SingleObj (Matrix (Fin 2) (Fin 2) ℂ))) :=
  ⟨Complex.isAlgClosed, ⟨LinearProfunctor.ofBimodule ℂ (Matrix (Fin 2) (Fin 2) ℂ)
    (Matrix (Fin 2) (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ)⟩⟩

end CategoryTheory.MoritaOneObjectOverInt
