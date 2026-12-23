/-
Statement: the simple objects of a Deligne product.
-/
import Canon.TensorCat.DeligneTensor
import Canon.TensorCat.Simples
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Simple objects of a Deligne tensor product

Over an algebraically closed field the simple objects of the Deligne product of two finite
semisimple categories are, up to isomorphism, the external products of simple objects.
-/

open CategoryTheory

namespace Export

universe w v

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C₁ : Type (v + 1)} [Category.{v} C₁] [Abelian C₁] [Linear k C₁]
  [TensorCat.IsFiniteAbelian k C₁] [TensorCat.IsSemisimple C₁]
  {C₂ : Type (v + 1)} [Category.{v} C₂] [Abelian C₂] [Linear k C₂]
  [TensorCat.IsFiniteAbelian k C₂] [TensorCat.IsSemisimple C₂]
  {C : Type (v + 1)} [Category.{v} C] [Abelian C] [Linear k C]

/-- Let `T` exhibit `C` as the Deligne product of finite semisimple categories `C₁` and `C₂` over
an algebraically closed field.  External products of simples are simple, every simple of `C` is
one, two are isomorphic exactly when their factors are, and sending a pair of classes to the class
of the external product is a bijection onto the simple classes of `C`.

Catalogue: qt-thm-w-export-exists-equiv-simpleclass
Convention: the bifunctor is given in curried form; the three categories have morphisms in one universe and objects in the next. -/
theorem exists_equiv_simpleClass (T : C₁ ⥤ C₂ ⥤ C)
    (hT : TensorCat.IsDeligneTensorProduct k T) :
    (∀ (X : C₁) (Y : C₂), Simple X → Simple Y → Simple ((T.obj X).obj Y)) ∧
      (∀ Z : C, Simple Z → ∃ (X : C₁) (Y : C₂), Simple X ∧ Simple Y ∧
        Nonempty (Z ≅ (T.obj X).obj Y)) ∧
      (∀ (X X' : C₁) (Y Y' : C₂), Simple X → Simple X' → Simple Y → Simple Y' →
        (Nonempty ((T.obj X).obj Y ≅ (T.obj X').obj Y') ↔
          Nonempty (X ≅ X') ∧ Nonempty (Y ≅ Y'))) ∧
      ∃ e : TensorCat.SimpleClass C₁ × TensorCat.SimpleClass C₂ ≃ TensorCat.SimpleClass C,
        ∀ (X : C₁) (Y : C₂) [Simple X] [Simple Y] [Simple ((T.obj X).obj Y)],
          e (TensorCat.SimpleClass.mk X, TensorCat.SimpleClass.mk Y) =
            TensorCat.SimpleClass.mk ((T.obj X).obj Y) :=
  sorry

end Export
