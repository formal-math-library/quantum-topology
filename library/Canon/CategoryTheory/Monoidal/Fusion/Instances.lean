import Canon.CategoryTheory.Monoidal.Fusion.GroupTheoretical
import Canon.CategoryTheory.Monoidal.Fusion.Gauging
import Canon.CategoryTheory.Monoidal.TensorCategory.Component
import Canon.CategoryTheory.Monoidal.TensorCategory.GrCategory

universe w₁ w₂ v₁ u₁

namespace CategoryTheory

open MonoidalCategory Limits

attribute [local instance] Abelian.hasFiniteBiproducts

section

universe u₂ w v u

structure FusionModel (k : Type w) [Field k] (A : Type u) [Category.{v} A]
    [Preadditive A] [Linear k A] [MonoidalCategory A] where
  carrier : Type u₂
  [category : Category.{v} carrier]
  [abelian : Abelian carrier]
  [linear : Linear k carrier]
  [monoidal : MonoidalCategory carrier]
  [monoidalPreadditive : MonoidalPreadditive carrier]
  [monoidalLinear : MonoidalLinear k carrier]
  [rigid : RigidCategory carrier]
  [isFusion : IsFusionCategory k carrier]
  functor : A ⥤ carrier
  [functorMonoidal : functor.Monoidal]
  [full : functor.Full]
  [faithful : functor.Faithful]
  [additive : functor.Additive]
  [functorLinear : functor.Linear k]
  exists_iso_biproduct (Y : carrier) :
    ∃ (n : ℕ) (a : Fin n → A), Nonempty (Y ≅ ⨁ fun i => functor.obj (a i))

end

attribute [instance] FusionModel.category FusionModel.abelian FusionModel.linear
  FusionModel.monoidal FusionModel.monoidalPreadditive FusionModel.monoidalLinear
  FusionModel.rigid FusionModel.isFusion FusionModel.functorMonoidal FusionModel.full
  FusionModel.faithful FusionModel.additive FusionModel.functorLinear

namespace GradedObject

variable {β : Type w₁} {C : Type u₁} [Category.{v₁} C] [Preadditive C]

instance preadditiveOfComponents : Preadditive (GradedObject β C) where
  homGroup X Y := (Pi.addCommGroup : AddCommGroup (∀ b, X b ⟶ Y b))
  add_comp _ _ _ f f' g := funext fun b => Preadditive.add_comp _ _ _ (f b) (f' b) (g b)
  comp_add _ _ _ f g g' := funext fun b => Preadditive.comp_add _ _ _ (f b) (g b) (g' b)

instance linearOfComponents {R : Type w₂} [Semiring R] [Linear R C] :
    Linear R (GradedObject β C) where
  homModule X Y := (Pi.module β (fun b => X b ⟶ Y b) R : Module R (∀ b, X b ⟶ Y b))
  smul_comp _ _ _ r f g := funext fun b => Linear.smul_comp _ _ _ r (f b) (g b)
  comp_smul _ _ _ f r g := funext fun b => Linear.comp_smul _ _ _ (f b) r (g b)

end GradedObject

namespace TwistedMonoidGradedVect

variable {G : Type u₁} [Monoid G] [DecidableEq G] (k : Type u₁) [Field k] (ω : G × G × G → kˣ)

instance : Preadditive (TwistedGradedObject k ω) :=
  inferInstanceAs (Preadditive (MonoidGradedVect k G))

instance : Linear k (TwistedGradedObject k ω) :=
  inferInstanceAs (Linear k (MonoidGradedVect k G))

end TwistedMonoidGradedVect

end CategoryTheory
