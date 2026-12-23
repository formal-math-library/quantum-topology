import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Dimension
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs


universe w v₁ v₂ u₁ u₂

namespace CategoryTheory

open MonoidalCategory Limits

attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type w) [Field k]

namespace MonoidalCategory

variable (C : Type u₁) [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]

structure Grading [HasFiniteBiproducts C] (G : Type*) [Group G] [Finite G] where
  component : G → ObjectProperty C
  isClosedUnderIsomorphisms (g : G) : (component g).IsClosedUnderIsomorphisms
  hom_eq_zero {g h : G} (hgh : g ≠ h) {X Y : C} (hX : component g X) (hY : component h Y)
    (f : X ⟶ Y) : f = 0
  exists_iso_biproduct (X : C) : ∃ Y : G → C, (∀ g, component g (Y g)) ∧ Nonempty (X ≅ ⨁ Y)
  tensor_mem {g h : G} {X Y : C} (hX : component g X) (hY : component h Y) :
    component (g * h) (X ⊗ Y)
  exists_not_isZero (g : G) : ∃ X : C, component g X ∧ ¬ IsZero X

def Grading.IsStronglyGraded [HasFiniteBiproducts C] {G : Type*} [Group G] [Finite G]
    (γ : Grading C G) : Prop :=
  ∀ g : G, ∃ X : C, γ.component g X ∧
    ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C)

structure Extension [Linear k C] [HasFiniteBiproducts C] (G : Type*) [Group G] [Finite G]
    (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    extends Grading C G where
  functor : D ⥤ C
  [monoidal : functor.Monoidal]
  [additive : functor.Additive]
  [linear : functor.Linear k]
  fullyFaithful : functor.FullyFaithful
  essImage_eq : functor.essImage = component 1

noncomputable def frobeniusPerronDimCat [Linear k C] : ℝ :=
  ∑ᶠ X : SimpleClass C, frobeniusPerronDim k X.1.out ^ 2

namespace MonoidalLeftAction

variable (M : Type u₂) [Category.{v₂} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]

/-- A module category over `C` is **finite semisimple** when its spaces of morphisms have finite
dimension, every object is a direct sum of finitely many simple objects, there are finitely many
simple objects up to isomorphism, and the action is linear in each of its two variables.

See more: egno-tensor-categories p.152
Convention: finite semisimple means semisimple with finitely many classes of simple objects; `C` is meant semisimple, as a fusion category is, so that a bilinear action is exact in the first variable and exactness is not asked separately. -/
structure IsFiniteSemisimple [Linear k C] : Prop where
  finiteDimensional_hom (m n : M) : FiniteDimensional k (m ⟶ n)
  exists_iso_biproduct_simple (m : M) :
    ∃ (n : ℕ) (S : Fin n → M), (∀ i, Simple (S i)) ∧ Nonempty (m ≅ ⨁ S)
  exists_simple_representatives :
    ∃ (n : ℕ) (S : Fin n → M), ∀ m : M, Simple m → ∃ i, Nonempty (m ≅ S i)
  linear_left (X : C) : ∃ _ : (actionLeft M X).Additive, (actionLeft M X).Linear k
  linear_right (m : M) : ∃ _ : (actionRight C m).Additive, (actionRight C m).Linear k

def IsIndecomposable : Prop :=
  (∃ m : M, Simple m) ∧ ∀ m n : M, Simple m → Simple n → ∃ (X : C) (f : X ⊙ₗ m ⟶ n), f ≠ 0

end MonoidalLeftAction

end MonoidalCategory

section Properties

variable (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

def HasIntegralSimpleDims : Prop :=
  ∀ X : C, Simple X → ∃ n : ℕ, frobeniusPerronDim k X = n

def HasFrobeniusProperty : Prop :=
  ∀ X : C, Simple X → IsIntegral ℤ (frobeniusPerronDimCat k C / frobeniusPerronDim k X)

end Properties

section FusionProperties

variable (C : Type u₁) [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

def IsIntegralFusionCategory : Prop :=
  IsFusionCategory k C ∧ HasIntegralSimpleDims k C

end FusionProperties

inductive IsNilpotentFusionCategory : (C : Type u₁) → [Category.{v₁} C] → [Abelian C] →
    [Linear k C] → [MonoidalCategory C] → [MonoidalPreadditive C] → [MonoidalLinear k C] →
    [RigidCategory C] → Prop
  | vec (C : Type u₁) [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
      [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] :
      IsFusionCategory k C → (∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C)) →
      IsNilpotentFusionCategory C
  | extension (C D : Type u₁) [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
      [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [Category.{v₁} D] [Abelian D]
      [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
      [RigidCategory D] (G : Type) [Group G] [Finite G] :
      IsFusionCategory k C → Nonempty (Extension k C G D) → IsNilpotentFusionCategory D →
      IsNilpotentFusionCategory C

inductive IsCyclicallyNilpotentFusionCategory : (C : Type u₁) → [Category.{v₁} C] → [Abelian C] →
    [Linear k C] → [MonoidalCategory C] → [MonoidalPreadditive C] → [MonoidalLinear k C] →
    [RigidCategory C] → Prop
  | vec (C : Type u₁) [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
      [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] :
      IsFusionCategory k C → (∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C)) →
      IsCyclicallyNilpotentFusionCategory C
  | extension (C D : Type u₁) [Category.{v₁} C] [Abelian C] [Linear k C] [MonoidalCategory C]
      [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [Category.{v₁} D] [Abelian D]
      [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
      [RigidCategory D] (G : Type) [Group G] [Finite G] [IsCyclic G] :
      IsFusionCategory k C → Nonempty (Extension k C G D) →
      IsCyclicallyNilpotentFusionCategory D → IsCyclicallyNilpotentFusionCategory C

end CategoryTheory
