import Canon.CategoryTheory.Bicategory.Morita.Algebra
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Matrix.Basis

namespace CategoryTheory.MoritaRepresentableOverInt

open CategoryTheory Opposite

/-- The ring `M₂(ℤ)` of `2 × 2` integer matrices.

See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.9.
Catalogue: qt-def-representable-profunctor. -/
abbrev MatZ : Type := Matrix (Fin 2) (Fin 2) ℤ

/-- An integer matrix as an endomorphism of the single object of the one-object category of
`M₂(ℤ)`.

See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.9.
Catalogue: qt-def-representable-profunctor. -/
abbrev homZ (x : MatZ) : SingleObj.star MatZ ⟶ SingleObj.star MatZ := x

/-- The dropped assumption fails at `k = ℤ`: `ℤ` is not a field.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Appendix A, opening paragraph, p. 55.
Catalogue: qt-def-representable-profunctor. -/
theorem int_not_isField : ¬ IsField ℤ :=
  Int.not_isField

/-- The scalar functor `ℤ ⥤ M₂(ℤ)` of one-object categories, `r ↦ r·1`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.9 (the functor `F`).
Catalogue: qt-def-representable-profunctor. -/
abbrev scalarZ : SingleObj ℤ ⥤ SingleObj MatZ :=
  (algebraMap ℤ MatZ : ℤ →+* MatZ).toMonoidHom.toFunctor

/-- The scalar functor is additive.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.9 (linear functors).
Catalogue: qt-def-representable-profunctor. -/
instance scalarZ_additive : scalarZ.Additive where
  map_add {_ _ f g} := _root_.map_add (algebraMap ℤ MatZ) f g

/-- The scalar functor is `ℤ`-linear.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.9 (linear functors).
Catalogue: qt-def-representable-profunctor. -/
instance scalarZ_linear : scalarZ.Linear ℤ where
  map_smul f r := by
    change (algebraMap ℤ MatZ (r * f) : MatZ) = r • (algebraMap ℤ MatZ f : MatZ)
    rw [_root_.map_mul, Algebra.smul_def]

/-- In `F_*(⋆, ⋆) = Hom(⋆, F ⋆) = M₂(ℤ)` over `ℤ`, a morphism `a` of the target category acts
contravariantly by precomposition `x ↦ a ≫ x = x a`: `E₁₂` sends `E₂₁` to `E₂₁ E₁₂ = E₂₂`
(not `E₁₁`).
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.9.
Catalogue: qt-def-representable-profunctor. -/
theorem toLinearProfunctor_int_right :
    (((scalarZ.toLinearProfunctor ℤ).functor.map
        (X := op (SingleObj.star MatZ)) (Y := op (SingleObj.star MatZ))
        (homZ (Matrix.single 0 1 1)).op).app (SingleObj.star ℤ)).hom
        (homZ (Matrix.single 1 0 1)) = homZ (Matrix.single 1 1 1) := by
  change Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ) * Matrix.single 0 1 1 = Matrix.single 1 1 1
  rw [Matrix.single_mul_single_same, mul_one]

/-- In `F^*(⋆, ⋆) = Hom(F ⋆, ⋆) = M₂(ℤ)` over `ℤ`, a morphism `a` of the target category acts
covariantly by postcomposition `x ↦ x ≫ a = a x`: `E₁₂` sends `E₂₁` to `E₁₂ E₂₁ = E₁₁`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.9.
Catalogue: qt-def-representable-profunctor. -/
theorem toLinearProfunctorRev_int_left :
    (((scalarZ.toLinearProfunctorRev ℤ).functor.obj (op (SingleObj.star ℤ))).map
        (X := SingleObj.star MatZ) (Y := SingleObj.star MatZ) (homZ (Matrix.single 0 1 1))).hom
        (homZ (Matrix.single 1 0 1)) = homZ (Matrix.single 0 0 1) := by
  change Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ) * Matrix.single 1 0 1 = Matrix.single 0 0 1
  rw [Matrix.single_mul_single_same, mul_one]

/-- The natural endomorphism of the scalar functor with component `E₁₁` (it commutes with every
scalar matrix).
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.9.
Catalogue: qt-def-representable-profunctor. -/
def projE11 : scalarZ ⟶ scalarZ where
  app _ := homZ (Matrix.single 0 0 1)
  naturality _ _ r := by
    change Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ) * algebraMap ℤ MatZ r =
      algebraMap ℤ MatZ r * Matrix.single 0 0 1
    exact (Algebra.commutes (show ℤ from r) (Matrix.single 0 0 1 : MatZ)).symm

/-- `(−)_*` of the 2-cell `E₁₁ : F ⟶ F` over `ℤ` is `x ↦ x ≫ E₁₁ = E₁₁ x`: it fixes `E₁₂` and
kills `E₂₁` (neither the identity nor zero).
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.9.
Catalogue: qt-def-representable-profunctor. -/
theorem toLinearProfunctorMap_int :
    (((Functor.toLinearProfunctorMap ℤ projE11).hom.app (op (SingleObj.star MatZ))).app
        (SingleObj.star ℤ)).hom (homZ (Matrix.single 0 1 1)) = homZ (Matrix.single 0 1 1) ∧
    (((Functor.toLinearProfunctorMap ℤ projE11).hom.app (op (SingleObj.star MatZ))).app
        (SingleObj.star ℤ)).hom (homZ (Matrix.single 1 0 1)) = homZ 0 := by
  constructor
  · change Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ) * Matrix.single 0 1 1 =
      Matrix.single 0 1 1
    rw [Matrix.single_mul_single_same, mul_one]
  · change Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℤ) * Matrix.single 1 0 1 = 0
    exact Matrix.single_mul_single_of_ne (h := (by decide : (0 : Fin 2) ≠ 1)) ..

/-- Over `ℤ`, `F_*` of the scalar functor is representable, by `F` itself and the identity
isomorphism: `IsRepresentable` is stated and inhabited at `k = ℤ`; nothing of the body of `F_*`
is used.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.9.
Catalogue: qt-def-representable-profunctor. -/
theorem scalarZ_isRepresentable : (scalarZ.toLinearProfunctor ℤ).IsRepresentable :=
  ⟨scalarZ, inferInstance, inferInstance, ⟨Iso.refl _⟩⟩

/-- At `k = ℂ`, which is algebraically closed, `F_*` of the identity functor of the one-object
`ℂ`-linear category of `M₂(ℂ)` is representable, by the identity isomorphism; no comparison
with the printed definition is made.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.9.
Catalogue: qt-def-representable-profunctor. -/
theorem complex_printed_case :
    IsAlgClosed ℂ ∧
      ((𝟭 (SingleObj (Matrix (Fin 2) (Fin 2) ℂ))).toLinearProfunctor ℂ).IsRepresentable :=
  ⟨Complex.isAlgClosed, ⟨𝟭 _, inferInstance, inferInstance, ⟨Iso.refl _⟩⟩⟩

end CategoryTheory.MoritaRepresentableOverInt
