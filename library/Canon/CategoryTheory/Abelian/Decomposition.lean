import Mathlib.Algebra.Notation.Indicator
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Data.Set.Finite.Basic

universe w v u

namespace CategoryTheory

open Limits

section DirectSum

variable {I : Type w} (C : I → Type u) [∀ i, Category.{v} (C i)]

/-- The families `X = (X_i)_{i ∈ I}` of objects with finite support: `X_i` is a zero object for
all but finitely many `i`. These are the objects of the direct sum `⊕_i C_i`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §1.3, unnumbered (p. 3).
Catalogue: qt-con-direct-sum-of-categories. -/
def Pi.finiteSupport : ObjectProperty (∀ i, C i) :=
  fun X => {i | ¬ IsZero (X i)}.Finite

/-- The direct sum `⊕_{i ∈ I} C_i` of a family of categories: the full subcategory of the
product category `∀ i, C i` on the finitely supported families (`Pi.finiteSupport`), with
`Hom(X, Y) = ∀ i, X_i ⟶ Y_i`, all but finitely many factors of which are trivial.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §1.3, unnumbered (p. 3).
Catalogue: qt-con-direct-sum-of-categories. -/
abbrev DirectSumCategory : Type (max w u) :=
  (Pi.finiteSupport C).FullSubcategory

/-- The product `∀ i, C i` of preadditive categories is preadditive, with morphisms added
componentwise: `Hom(X, Y) = ∀ i, X_i ⟶ Y_i` as an abelian group. Through Mathlib's
`Preadditive.fullSubcategory` this makes `DirectSumCategory C` preadditive, with hom-groups
EGNO's `⊕_α Hom(X_α, Y_α)`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §1.3, unnumbered (p. 3).
Catalogue: qt-con-direct-sum-of-categories. -/
instance Preadditive.pi {C : I → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] :
    Preadditive (∀ i, C i) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp _ _ _ f f' g := funext fun i => Preadditive.add_comp _ _ _ (f i) (f' i) (g i)
  comp_add _ _ _ f g g' := funext fun i => Preadditive.comp_add _ _ _ (f i) (g i) (g' i)

end DirectSum

section Indecomposable

variable (C : Type u) [Category.{v} C]

/-- A category `C` is indecomposable if it is nonzero (some object is not a zero object) and it
does not split as a product: every equivalence `F : C ⥤ C₁ × C₂` has `C₁` or `C₂` zero (all
objects zero objects).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 1.3.7.
Catalogue: qt-def-indecomposable-abelian-category. -/
def IsIndecomposableCategory : Prop :=
  (¬ ∀ X : C, IsZero X) ∧
    ∀ (C₁ C₂ : Type u) [Category.{v} C₁] [Category.{v} C₂] (F : C ⥤ C₁ × C₂) [F.IsEquivalence],
      (∀ X : C₁, IsZero X) ∨ (∀ X : C₂, IsZero X)

end Indecomposable

namespace ObjectProperty

variable {C : Type u} [Category.{v} C]

/-- The characteristic function `χ_K` of a subcategory `K` of `C` (given by its objects, an
`ObjectProperty C`): `χ_K(X) = 1` if `X ∈ K` and `χ_K(X) = 0` otherwise, with values in `R`.
See more: Müger, On the structure of modular categories, §2.3, unnumbered.
Catalogue: qt-not-characteristic-function-k-of-a-subcategory. -/
noncomputable def charFun (K : ObjectProperty C) (R : Type w) [Zero R] [One R] : C → R :=
  Set.indicator {X | K X} 1

end ObjectProperty

section KernelCokernelFactorisation

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- A canonical decomposition `K →k X →i I →j Y →c Q` of a morphism `φ : X ⟶ Y`: `i ≫ j = φ`,
`(K, k)` is a kernel of `φ`, `(Q, c)` a cokernel of `φ`, `(I, i)` a cokernel of `k` and `(I, j)`
a kernel of `c` (EGNO write `C` for `Q`).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 1.3.1.
Catalogue: qt-def-canonical-decomposition. -/
structure KernelCokernelFactorisation {X Y : C} (φ : X ⟶ Y) where
  /-- The kernel object `K`. -/
  K : C
  /-- The kernel morphism `k : K ⟶ X`. -/
  k : K ⟶ X
  /-- The image object `I`. -/
  I : C
  /-- The epimorphism `i : X ⟶ I`. -/
  i : X ⟶ I
  /-- The monomorphism `j : I ⟶ Y`. -/
  j : I ⟶ Y
  /-- The cokernel object (EGNO's `C`). -/
  Q : C
  /-- The cokernel morphism `c : Y ⟶ Q`. -/
  c : Y ⟶ Q
  /-- `j i = φ`, in diagrammatic order. -/
  fac : i ≫ j = φ
  /-- `φ k = 0`. -/
  k_comp : k ≫ φ = 0
  /-- `c φ = 0`. -/
  comp_c : φ ≫ c = 0
  /-- `i k = 0`. -/
  k_comp_i : k ≫ i = 0
  /-- `c j = 0`. -/
  j_comp_c : j ≫ c = 0
  /-- `(K, k) = Ker(φ)`. -/
  isLimitK : IsLimit (KernelFork.ofι k k_comp)
  /-- `(Q, c) = Coker(φ)`. -/
  isColimitQ : IsColimit (CokernelCofork.ofπ c comp_c)
  /-- `(I, i) = Coker(k)`. -/
  isColimitI : IsColimit (CokernelCofork.ofπ i k_comp_i)
  /-- `(I, j) = Ker(c)`. -/
  isLimitI : IsLimit (KernelFork.ofι j j_comp_c)

end KernelCokernelFactorisation

end CategoryTheory
