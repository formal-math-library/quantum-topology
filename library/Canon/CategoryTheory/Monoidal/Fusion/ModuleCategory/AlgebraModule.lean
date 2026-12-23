import Canon.CategoryTheory.Monoidal.TensorCategory.Semigroup
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.Basic
import Canon.CategoryTheory.Monoidal.Fusion.FPDimension
import Canon.TensorCat.FiniteFPdim

noncomputable section

universe w v u v₁ u₁

namespace CategoryTheory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction Limits

namespace Center

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The induced unit algebra `I(𝟙)` in the Drinfeld centre `Z(C)`: the image of the trivial algebra
`𝟙` of `C` under the right adjoint `R` of the forgetful functor `Z(C) ⥤ C`, with the lax monoidal
structure of the right adjoint of a strong monoidal functor (unit adjoint to `F(𝟙) ≅ 𝟙`,
multiplication adjoint to `F(R𝟙 ⊗ R𝟙) ≅ FR𝟙 ⊗ FR𝟙 ⟶ 𝟙 ⊗ 𝟙 ≅ 𝟙`). Stated whenever the forgetful
functor has a right adjoint (true for fusion `C`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Remark 9.2.3.
Catalogue: qt-con-canonical-algebra-structure-on-the-induced-unit-object-i-1. -/
def inducedUnitAlgebra [(Center.forget C).IsLeftAdjoint] : Mon (Center C) :=
  letI := (Adjunction.ofIsLeftAdjoint (Center.forget C)).rightAdjointLaxMonoidal
  (Center.forget C).rightAdjoint.mapMon.obj (Mon.trivial C)

end Center

namespace MonoidalCategory

namespace MonoidalLeftAction

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M]

/-- `μ : O(M) → ℝ` is a vector of Frobenius–Perron dimensions of the simple objects `M_i` of `M`
(the common positive eigenvector of the matrices `[X]_M`): every `μ_i > 0`, and for all `X ∈ C`
and simple `M_j`, `Σᵢ [X ⊙ M_j : M_i] μ_i = FPdim(X) μ_j`. Defined only up to a common positive
scalar; for indecomposable `M` over fusion `C` the admissible `μ` form one ray.
See more: Etingof–Nikshych–Ostrik, On fusion categories, p. 31, prose.
See more: Etingof–Nikshych–Ostrik, Weakly group-theoretical and solvable fusion categories, §2.2.
See more: Etingof–Nikshych–Ostrik, Weakly group-theoretical and solvable fusion categories, §2.2.
Catalogue: qt-def-frobenius-perron-dimension-of-a-module-category. -/
def IsFrobeniusPerronEigenvector (μ : SimpleClass M → ℝ) : Prop :=
  (∀ i, 0 < μ i) ∧ ∀ (X : C) (j : SimpleClass M),
    extendDim k μ (X ⊙ₗ j.1.out) =
      _root_.CategoryTheory.MonoidalCategory.frobeniusPerronDim k X * μ j

end MonoidalLeftAction

end MonoidalCategory

namespace BraidedCategory

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C]

/-- `(C, A)` is a quantum Manin pair: `C` is a non-degenerate braided fusion category (every
transparent simple object is isomorphic to `𝟙`) and `A` is a connected (`dim Hom(𝟙, A) = 1`) étale
(commutative, and separable: `m : A ⊗ A ⟶ A` has an `A`-bimodule section) algebra in `C` with
`FPdim(A)² = FPdim(C)`, where `FPdim(A) = Σ_l [A : X_l] FPdim(X_l)`.
See more: Drinfeld–Gelaki–Nikshych–Ostrik, On braided fusion categories I, §1.5.2, unnumbered.
Catalogue: qt-def-quantum-manin-pair. -/
structure IsQuantumManinPair (A : C) [MonObj A] : Prop where
  isFusionCategory : IsFusionCategory k C
  nondegenerate (X : C) : Simple X → IsTransparent X → Nonempty (X ≅ 𝟙_ C)
  mul_comm : (β_ A A).hom ≫ MonObj.mul = MonObj.mul
  finrank_unit_hom : Module.finrank k (𝟙_ C ⟶ A) = 1
  separable : ∃ s : A ⟶ A ⊗ A, s ≫ MonObj.mul = 𝟙 A ∧
    MonObj.mul ≫ s = A ◁ s ≫ (α_ A A A).inv ≫ MonObj.mul ▷ A ∧
    MonObj.mul ≫ s = s ▷ A ≫ (α_ A A A).hom ≫ A ◁ MonObj.mul
  frobeniusPerronDim_sq : (∑ᶠ l : SimpleClass C,
      (jordanHolderMultiplicity A l.1.out : ℝ) * frobeniusPerronDimSimple l) ^ 2 =
    TensorCat.finiteFPdim C

end BraidedCategory

end CategoryTheory
