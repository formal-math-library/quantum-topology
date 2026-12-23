import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.RingTheory.Ideal.Quotient.Defs

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory

open MonoidalCategory Limits Polynomial

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C]

def SimpleClass (C : Type u₁) [Category.{v₁} C] [HasZeroMorphisms C] : Type _ :=
  {x : _root_.Quotient (isIsomorphicSetoid C) // Simple x.out}

noncomputable def Linear.multiplicity [Preadditive C] [Linear k C] (Z W : C) : ℕ :=
  Module.finrank k (Z ⟶ W) / Module.finrank k (Z ⟶ Z)

noncomputable def _root_.Matrix.perronRoot {ι : Type*} (A : Matrix ι ι ℝ) : ℝ :=
  sSup {r | 0 ≤ r ∧ ∃ v : ι → ℝ, v ≠ 0 ∧ ∀ i, ∑ᶠ j, A i j * v j = r * v i}

namespace MonoidalCategory

variable [Preadditive C] [Linear k C] [MonoidalCategory C]

noncomputable def frobeniusPerronDim (X : C) : ℝ :=
  Matrix.perronRoot fun Z Y : SimpleClass C => (Linear.multiplicity k Z.1.out (X ⊗ Y.1.out) : ℝ)

noncomputable def virtualRegularObject (X : SimpleClass C) : ℝ := frobeniusPerronDim k X.1.out

namespace MonoidalLeftAction

variable (C) {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [∀ m : M, (actionRight C m).IsLeftAdjoint]

noncomputable def extendDim (d : SimpleClass M → ℝ) (m : M) : ℝ :=
  ∑ᶠ N : SimpleClass M, (Linear.multiplicity k N.1.out m : ℝ) * d N

structure IsFrobeniusPerronDim (d : SimpleClass M → ℝ) : Prop where
  pos (N : SimpleClass M) : 0 < d N
  action (X : C) (m : M) : extendDim k d (X ⊙ₗ m) = frobeniusPerronDim k X * extendDim k d m
  internalHom (m n : M) :
    frobeniusPerronDim k (internalHom (C := C) m n) = extendDim k d m * extendDim k d n

noncomputable def frobeniusPerronDim (m : M) : ℝ :=
  by classical exact if h : ∃ d, IsFrobeniusPerronDim k C d then extendDim k h.choose m else 0

end MonoidalLeftAction

abbrev UniversalGradingGroup (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] : Type _ :=
  PresentedGroup {r | ∃ X Y Z : SimpleClass C, Linear.multiplicity k Z.1.out (X.1.out ⊗ Y.1.out)
    ≠ 0 ∧ r = (FreeGroup.of Z)⁻¹ * (FreeGroup.of X * FreeGroup.of Y)}

def universalGrading : SimpleClass C → UniversalGradingGroup k C := PresentedGroup.of

def IsPointed (C : Type u₁) [Category.{v₁} C] [Preadditive C] [MonoidalCategory C] : Prop :=
  ∀ X : C, Simple X → ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C)

attribute [local instance] Abelian.hasFiniteBiproducts in
def IsGroupTheoretical (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] : Prop :=
  ∃ (D : Type u₁) (_ : Category.{v₁} D) (_ : Abelian D) (_ : Linear k D) (_ : MonoidalCategory D)
    (_ : MonoidalPreadditive D) (_ : MonoidalLinear k D) (_ : RigidCategory D),
    IsFusionCategory k D ∧ IsPointed D ∧ ∃ (M : Type u₁) (_ : Category.{v₁} M) (_ : Abelian M)
      (_ : Linear k M) (_ : MonoidalLeftAction C M) (_ : MonoidalRightAction D M)
      (_ : BimoduleAction C D M),
      (∀ m n : M, FiniteDimensional k (m ⟶ n)) ∧
      (∀ m : M, ∃ (n : ℕ) (S : Fin n → M), (∀ i, Simple (S i)) ∧ Nonempty (m ≅ ⨁ S)) ∧
      (∃ (n : ℕ) (S : Fin n → M), ∀ m : M, Simple m → ∃ i, Nonempty (m ≅ S i)) ∧
      (∀ m : M, (MonoidalLeftAction.actionRight C m).Additive ∧
        (MonoidalLeftAction.actionRight C m).Linear k) ∧
      (∀ m : M, (MonoidalRightAction.actionLeft D m).Additive ∧
        (MonoidalRightAction.actionLeft D m).Linear k) ∧
      (∀ d : D, (MonoidalRightAction.actionRight M d).Additive ∧
        (MonoidalRightAction.actionRight M d).Linear k) ∧
      ∃ hL : ∀ c : C, (MonoidalLeftAction.actionLeft M c).Additive ∧
        (MonoidalLeftAction.actionLeft M c).Linear k,
        (ObjectProperty.lift (fun F : RightModuleEndofunctor D M =>
          F.toFunctor.Additive ∧ F.toFunctor.Linear k) (BimoduleAction.leftMul C D M)
          hL).IsEquivalence

structure PivotalStructure (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    [RightRigidCategory C] where
  iso (X : C) : X ≅ (Xᘁ)ᘁ
  naturality {X Y : C} (f : X ⟶ Y) : f ≫ (iso Y).hom = (iso X).hom ≫ (fᘁ)ᘁ
  tensor (X Y : C) : (iso (X ⊗ Y)).hom ≫ (rightDualTensorIso X Y).invᘁ ≫
    (rightDualTensorIso Yᘁ Xᘁ).hom = (iso X).hom ⊗ₘ (iso Y).hom

variable [RightRigidCategory C]

def PivotalStructure.dim (φ : PivotalStructure C) (X : C) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X Xᘁ ≫ (φ.iso X).hom ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ

def PivotalStructure.dimensionField (φ : PivotalStructure C) : Subfield k :=
  Subfield.closure {c | ∃ X : C, φ.dim X = c • 𝟙 (𝟙_ C)}

end MonoidalCategory

structure FiberFunctor (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] where
  toFunctor : C ⥤ FGModuleCat.{w} k
  [monoidal : toFunctor.Monoidal]
  [linear : toFunctor.Linear k]
  [faithful : toFunctor.Faithful]
  [preservesFiniteLimits : PreservesFiniteLimits toFunctor]
  [preservesFiniteColimits : PreservesFiniteColimits toFunctor]

end CategoryTheory
