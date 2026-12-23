/-
Every monoidal category is equivalent to a strict one.
-/
import Canon.Lemmas.RibbonGraph.Eval.TensorList
import Canon.TensorCat.LinearMonoidalCat
import Canon.TensorCat.StrictMonoidal
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Strict models of monoidal categories

Mac Lane's coherence theorem: a monoidal category is equivalent, by a monoidal functor, to a
strict one, whose objects are the finite lists of objects and whose tensor product is the
concatenation of lists. For a linear monoidal category the equivalence is linear (Teleman, *Five
lectures on topological field theory*, 5.7).

## Main statements

* `Checks.StrictMonoidal.exists_isStrictMonoidal`: every monoidal category has a strict model.
* `Checks.StrictMonoidal.exists_linear_isStrictMonoidal`: every linear monoidal category has a
  linear strict model.
* `Checks.StrictMonoidal.exists_linear_isStrictMonoidal_of_prime`: one with a prime unit.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat RibbonGraphB

namespace Checks.StrictMonoidal

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The lists of objects, with the morphisms between their tensor products. -/
private abbrev Words : Type u := InducedCategory C (tensorList (C := C))

private instance : MonoidalCategoryStruct (Words C) where
  tensorObj L M := List.append L M
  tensorUnit := ([] : List C)
  whiskerLeft L M N f := InducedCategory.homMk
    ((tensorListAppend L M).inv ≫ tensorList L ◁ f.hom ≫ (tensorListAppend L N).hom)
  whiskerRight {L M} f N := InducedCategory.homMk
    ((tensorListAppend L N).inv ≫ f.hom ▷ tensorList N ≫ (tensorListAppend M N).hom)
  tensorHom {L M L' M'} f g := InducedCategory.homMk
    ((tensorListAppend L L').inv ≫ (f.hom ⊗ₘ g.hom) ≫ (tensorListAppend M M').hom)
  associator L M N := eqToIso (List.append_assoc L M N)
  leftUnitor L := eqToIso (List.nil_append L)
  rightUnitor L := eqToIso (List.append_nil L)

/-- The tensor product of a list of objects is compatible with the structure on lists. -/
private def inducingData : Monoidal.InducingFunctorData (inducedFunctor (tensorList (C := C))) where
  μIso := tensorListAppend
  whiskerLeft_eq _ _ _ _ := rfl
  whiskerRight_eq _ _ := rfl
  tensorHom_eq _ _ := rfl
  εIso := Iso.refl _
  associator_eq L M N := by
    have h := tensorListAppend_assoc L M N
    refine (eqToHom_map (inducedFunctor tensorList) (List.append_assoc L M N)).trans ?_
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, tensorHom_id, id_tensorHom,
      Category.assoc]
    refine (Iso.eq_inv_comp _).2 ((cancel_epi ((tensorListAppend L M).hom ▷ tensorList N)).1 ?_)
    exact h.trans (hom_inv_whiskerRight_assoc _ _ _).symm
  leftUnitor_eq L := by
    refine (eqToHom_map (inducedFunctor tensorList) (List.nil_append L)).trans ?_
    change 𝟙 (tensorList L) =
      ((λ_ (tensorList L)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (tensorList L))) ≫ (λ_ (tensorList L)).hom
    simp
  rightUnitor_eq L := by
    have h : (tensorListAppend L []).inv ≫ (ρ_ (tensorList L)).hom =
        eqToHom (congrArg tensorList (List.append_nil L)) :=
      (Iso.inv_comp_eq _).2 ((comp_eqToHom_iff _ _ _).2 (tensorListAppend_nil_right L)).symm
    refine (eqToHom_map (inducedFunctor tensorList) (List.append_nil L)).trans (h.symm.trans ?_)
    exact congrArg (· ≫ (ρ_ (tensorList L)).hom)
      ((congrArg (_ ≫ ·) (id_tensorHom_id _ _)).trans (Category.comp_id _)).symm

private instance : MonoidalCategory (Words C) :=
  Monoidal.induced _ (inducingData C)

private instance : (inducedFunctor (tensorList (C := C))).Monoidal :=
  Monoidal.fromInducedMonoidal _ (inducingData C)

private instance : (inducedFunctor (tensorList (C := C))).IsEquivalence where
  essSurj := ⟨fun X ↦ ⟨([X] : List C), ⟨Iso.refl X⟩⟩⟩

private theorem isStrictMonoidal_words : IsStrictMonoidal (Words C) where
  tensor_assoc L M N := List.append_assoc L M N
  tensor_unit L := List.append_nil L
  unit_tensor L := List.nil_append L
  associator_eq _ _ _ := rfl
  unitor_tensor_unit_eq _ := rfl
  unitor_unit_tensor_eq _ := rfl

/-- **Mac Lane's coherence theorem**: every monoidal category is equivalent, by a monoidal
functor, to a strict one. -/
theorem exists_isStrictMonoidal :
    ∃ (D : Type u) (_ : Category.{v} D) (_ : MonoidalCategory D) (F : D ⥤ C) (_ : F.Monoidal),
      IsStrictMonoidal D ∧ F.IsEquivalence :=
  ⟨Words C, inferInstance, inferInstance, inducedFunctor _, inferInstance,
    isStrictMonoidal_words C, inferInstance⟩

/-- Every linear monoidal category is equivalent, by a linear monoidal functor, to a strict one in
which only the unit is a factor of the unit.  Every object has a copy there other than the unit. -/
theorem exists_linear_isStrictMonoidal_of_prime {k : Type w} [Field k]
    (A : LinearMonoidalCat.{w, v, u} k) :
    ∃ (B : LinearMonoidalCat.{w, v, u} k) (F : B ⥤ A) (_ : F.Monoidal),
      IsStrictMonoidal B ∧ F.Additive ∧ F.Linear k ∧ F.IsEquivalence ∧
        (∀ X Y : B, X ⊗ Y = 𝟙_ B → X = 𝟙_ B ∧ Y = 𝟙_ B) ∧
          ∀ X : A, ∃ Y : B, Y ≠ 𝟙_ B ∧ F.obj Y = X := by
  let F : Words A ⥤ A := inducedFunctor tensorList
  have : MonoidalPreadditive (Words A) := monoidalPreadditive_of_faithful F
  have : MonoidalLinear k (Words A) := .ofFaithful k F
  exact ⟨⟨Words A⟩, F, (inferInstance : (inducedFunctor (tensorList (C := A))).Monoidal),
    isStrictMonoidal_words A, (inferInstance : (inducedFunctor (tensorList (C := A))).Additive),
    (inferInstance : (inducedFunctor (tensorList (C := A))).Linear k),
    (inferInstance : (inducedFunctor (tensorList (C := A))).IsEquivalence),
    fun _ _ => List.append_eq_nil_iff.1, fun X => ⟨([X] : List A), List.cons_ne_nil X [], rfl⟩⟩

/-- Every linear monoidal category is equivalent, by a linear monoidal functor, to a strict
one. -/
theorem exists_linear_isStrictMonoidal {k : Type w} [Field k] (A : LinearMonoidalCat.{w, v, u} k) :
    ∃ (B : LinearMonoidalCat.{w, v, u} k) (F : B ⥤ A) (_ : F.Monoidal),
      IsStrictMonoidal B ∧ F.Linear k ∧ F.IsEquivalence := by
  obtain ⟨B, F, hF, hB, -, hlin, heq, -⟩ := exists_linear_isStrictMonoidal_of_prime A
  exact ⟨B, F, hF, hB, hlin, heq⟩

end Checks.StrictMonoidal
