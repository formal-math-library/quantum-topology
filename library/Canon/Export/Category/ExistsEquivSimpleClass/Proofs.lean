/-
Proof: the simple objects of a Deligne product.
-/
import Canon.Export.Category.ExistsEquivSimpleClass.Statements
import Canon.Lemmas.Export.Category.DeligneSimplePairs

/-!
# Simple objects of a Deligne tensor product: proof

The Hom formula separates the pairs of simple objects and every simple object is a quotient of
the object of a pair.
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

/-- External products of simple objects are exactly the simple objects of a Deligne product, with
a bijection on isomorphism classes.

Route: simplicity is `TensorCat.IsDeligneTensorProduct.simple_obj_obj`; exhaustion is
`TensorCat.IsDeligneTensorProduct.exists_simple_iso`; the comparison of factors is
`Export.nonempty_obj_iso_iff`, by the Hom formula `exists_linearEquiv_hom` and Schur's lemma; the
bijection is `Export.exists_equiv_simpleClass_prod`. Departure: the older
`exists_equiv_simpleClass` assumes fusion categories and a monoidal universal functor; the proof
here uses only that the factors are finite abelian, so semisimplicity is not used. -/
theorem exists_equiv_simpleClass_proved (T : C₁ ⥤ C₂ ⥤ C)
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
            TensorCat.SimpleClass.mk ((T.obj X).obj Y) := by
  refine ⟨fun X Y _ _ => hT.simple_obj_obj X Y, fun Z _ => ?_,
    fun X X' Y Y' _ _ _ _ => nonempty_obj_iso_iff hT, ?_⟩
  · obtain ⟨X, Y, hX, hY, ⟨i⟩⟩ := hT.exists_simple_iso Z
    exact ⟨X, Y, hX, hY, ⟨i.symm⟩⟩
  · obtain ⟨e, he⟩ := exists_equiv_simpleClass_prod hT
    exact ⟨e, fun X Y _ _ _ => (he X Y).2⟩

end Export
