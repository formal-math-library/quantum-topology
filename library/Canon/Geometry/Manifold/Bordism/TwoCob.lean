import Canon.Geometry.Manifold.Bordism.CobordismCategory
import Canon.Geometry.Manifold.Bordism.DisjointUnion
import Mathlib.CategoryTheory.Monoidal.Category

open Set Topology CategoryTheory Filter Module Manifold
open scoped Manifold ContDiff

noncomputable section
universe u v w

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

class BordismInterface.DisjointUnion (I : BordismInterface.{w}) : Type (max w (v + 1)) where
  Pt : I.Obj → Type v
  IsDisjointUnion : ∀ {Y Y' Z : I.Obj}, (Pt Y → Pt Z) → (Pt Y' → Pt Z) → Prop
  IsDisjointUnionRep : ∀ {Y₀ Y₁ Y₀' Y₁' Z₀ Z₁ : I.Obj}, I.Rep Z₀ Z₁ → I.Rep Y₀ Y₁ →
    I.Rep Y₀' Y₁' → (Pt Y₀ → Pt Z₀) → (Pt Y₀' → Pt Z₀) → (Pt Y₁ → Pt Z₁) → (Pt Y₁' → Pt Z₁) →
      Prop
  IsCylinder : ∀ {Y₀ Y₁ : I.Obj}, I.Rep Y₀ Y₁ → (Pt Y₀ → Pt Y₁) → Prop

instance BordismInterface.smooth.disjointUnion (n : ℕ) :
    BordismInterface.DisjointUnion (BordismInterface.smooth.{u} n) where
  Pt := ClosedOrientedManifold.carrier
  IsDisjointUnion := @ClosedOrientedManifold.IsDisjointUnion n
  IsDisjointUnionRep V W W' a a' b b' :=
    ClosedOrientedManifold.Cobordism.IsDisjointUnion V W W' a a' b b'
  IsCylinder W φ := ClosedOrientedManifold.Cobordism.IsMappingCylinderFun W φ

namespace ClosedOrientedManifold

open BordismInterface.DisjointUnion

variable {I : BordismInterface.{w}} [BordismInterface.DisjointUnion.{v} I]

structure DisjointUnionMonoidal (C : BordismCategory I) where
  monoidal : @MonoidalCategory I.Obj C.toCategory
  inl : ∀ Y Y' : I.Obj, Pt Y → Pt (monoidal.tensorObj Y Y')
  inr : ∀ Y Y' : I.Obj, Pt Y' → Pt (monoidal.tensorObj Y Y')
  isDisjointUnion : ∀ Y Y', BordismInterface.DisjointUnion.IsDisjointUnion (inl Y Y') (inr Y Y')
  isEmpty_tensorUnit : IsEmpty (Pt (@MonoidalCategoryStruct.tensorUnit I.Obj C.toCategory
    monoidal.toMonoidalCategoryStruct))
  tensorHom_eq : ∀ {Y₀ Y₁ Y₀' Y₁' : I.Obj} (W : I.Rep Y₀ Y₁) (W' : I.Rep Y₀' Y₁'),
      ∃ V : I.Rep (monoidal.tensorObj Y₀ Y₀') (monoidal.tensorObj Y₁ Y₁'),
      IsDisjointUnionRep V W W' (inl _ _) (inr _ _) (inl _ _) (inr _ _) ∧
      monoidal.tensorHom (I.cls W) (I.cls W') = I.cls V
  associator_eq : ∀ X Y Z,
    ∃ (V : I.Rep (monoidal.tensorObj (monoidal.tensorObj X Y) Z)
      (monoidal.tensorObj X (monoidal.tensorObj Y Z))) (φ : Pt _ → Pt _), IsCylinder V φ ∧
    (∀ x, φ (inl _ _ (inl X Y x)) = inl _ _ x) ∧ (∀ z, φ (inr _ _ z) = inr X _ (inr Y Z z)) ∧
    (∀ y, φ (inl _ _ (inr X Y y)) = inr _ _ (inl _ Z y)) ∧
    @Iso.hom _ C.toCategory _ _ (monoidal.associator X Y Z) = I.cls V
  leftUnitor_eq : ∀ X, ∃ (V : I.Rep (@MonoidalCategoryStruct.tensorObj I.Obj C.toCategory
      monoidal.toMonoidalCategoryStruct (@MonoidalCategoryStruct.tensorUnit I.Obj C.toCategory
        monoidal.toMonoidalCategoryStruct) X) X) (φ : Pt _ → Pt X), IsCylinder V φ ∧
    (∀ x, φ (inr _ X x) = x) ∧ @Iso.hom _ C.toCategory _ _ (monoidal.leftUnitor X) = I.cls V
  rightUnitor_eq : ∀ X, ∃ (V : I.Rep (@MonoidalCategoryStruct.tensorObj I.Obj C.toCategory
      monoidal.toMonoidalCategoryStruct X (@MonoidalCategoryStruct.tensorUnit I.Obj C.toCategory
        monoidal.toMonoidalCategoryStruct)) X) (φ : Pt _ → Pt X), IsCylinder V φ ∧
    (∀ x, φ (inl X _ x) = x) ∧ @Iso.hom _ C.toCategory _ _ (monoidal.rightUnitor X) = I.cls V

def DisjointUnionMonoidal.IsTwist {C : BordismCategory I} (S : DisjointUnionMonoidal C)
    {Y Y'} (W : I.Rep (S.monoidal.tensorObj Y Y') (S.monoidal.tensorObj Y' Y)) : Prop :=
  ∃ φ, IsCylinder W φ ∧ φ ∘ Sum.elim (S.inl Y Y') (S.inr Y Y') =
    Sum.elim (S.inl Y' Y) (S.inr Y' Y) ∘ Sum.swap

end ClosedOrientedManifold
