import Canon.CategoryTheory.Abelian.LocallyFinite.JordanHolder
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Quotient.Linear
import Mathlib.CategoryTheory.Quotient.Preadditive


universe w v u

namespace CategoryTheory

open Limits

variable {C : Type u} [Category.{v} C]

structure HomRel.IsLinearCongruence (k : Type w) [Semiring k] [Preadditive C] [Linear k C]
    (r : HomRel C) : Prop extends Congruence r where
  add : ∀ ⦃X Y : C⦄ (f₁ f₂ g₁ g₂ : X ⟶ Y), r f₁ f₂ → r g₁ g₂ → r (f₁ + g₁) (f₂ + g₂)
  smul : ∀ (a : k) ⦃X Y : C⦄ (f₁ f₂ : X ⟶ Y), r f₁ f₂ → r (a • f₁) (a • f₂)

namespace MorphismProperty

variable (k : Type w) [CommRing k] [Preadditive C] [Linear k C] (S : MorphismProperty C)

def linearIdealRel : HomRel C := fun _ _ f g =>
  ∀ r : HomRel C, HomRel.IsLinearCongruence k r → (∀ ⦃P Q : C⦄ (s : P ⟶ Q), S s → r s 0) → r f g

@[instance] theorem linearIdealRel_congruence : Congruence (S.linearIdealRel k) where
  equivalence :=
    { refl := fun f _ hr _ => hr.equivalence.refl f
      symm := fun h r hr hS => hr.equivalence.symm (h r hr hS)
      trans := fun h h' r hr hS => hr.equivalence.trans (h r hr hS) (h' r hr hS) }
  comp_left f _ _ h r hr hS := hr.comp_left f (h r hr hS)
  comp_right g h r hr hS := hr.comp_right g (h r hr hS)

theorem linearIdealRel_add ⦃X Y : C⦄ (f₁ f₂ g₁ g₂ : X ⟶ Y) (h₁ : S.linearIdealRel k f₁ f₂)
    (h₂ : S.linearIdealRel k g₁ g₂) : S.linearIdealRel k (f₁ + g₁) (f₂ + g₂) :=
  fun r hr hS => hr.add _ _ _ _ (h₁ r hr hS) (h₂ r hr hS)

theorem linearIdealRel_smul (a : k) ⦃X Y : C⦄ (f₁ f₂ : X ⟶ Y) (h : S.linearIdealRel k f₁ f₂) :
    S.linearIdealRel k (a • f₁) (a • f₂) :=
  fun r hr hS => hr.smul a _ _ (h r hr hS)

abbrev LinearQuotient : Type u := CategoryTheory.Quotient (S.linearIdealRel k)

instance LinearQuotient.preadditive : Preadditive (S.LinearQuotient k) :=
  Quotient.preadditive _ (S.linearIdealRel_add k)

instance LinearQuotient.functor_additive :
    (Quotient.functor (S.linearIdealRel k)).Additive :=
  Quotient.functor_additive _ _

instance LinearQuotient.linear : Linear k (S.LinearQuotient k) :=
  Quotient.linear k _ (S.linearIdealRel_smul k)

instance LinearQuotient.functor_linear : (Quotient.functor (S.linearIdealRel k)).Linear k :=
  Quotient.linear_functor k _ _

end MorphismProperty

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable (C) in
class HasKrullSchmidtDecomposition [Preadditive C] [HasFiniteBiproducts C] : Prop where
  exists_iso_biproduct : ∀ X : C, ∃ (n : ℕ) (Y : Fin n → C),
    (∀ i, Indecomposable (Y i)) ∧ Nonempty (X ≅ ⨁ Y)
  exists_equiv_of_iso : ∀ {m n : ℕ} (Y : Fin m → C) (Z : Fin n → C),
    (∀ i, Indecomposable (Y i)) → (∀ j, Indecomposable (Z j)) → Nonempty (⨁ Y ≅ ⨁ Z) →
      ∃ e : Fin m ≃ Fin n, ∀ i, Nonempty (Y i ≅ Z (e i))

variable (C) in
class IsJordanHolderCategory [Abelian C] : Prop where
  nonempty_jordanHolderSeries : ∀ X : C, Nonempty (JordanHolderSeries X)

end CategoryTheory
