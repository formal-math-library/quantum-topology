/-
The signed words of a unitary fusion category.
-/
import Canon.Lemmas.DouglasReutter.Strictification.Prefusion
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.UnitaryTransport
import Mathlib.CategoryTheory.Bicategory.SingleObj

/-!
# The signed words of a unitary fusion category

Every unitary fusion category has a strict model: its signed words, with the dagger of the
category.  The isomorphisms which merge two words are composites of associators and unitors, so
that they are unitary and the dagger of the category is compatible with concatenation.

## Main results

* `DouglasReutter.SignedWord.dagger_mergeIso`: the merging isomorphisms are unitary.
* `DouglasReutter.SignedWord.isUnitaryFusion`: the signed words form a unitary fusion category.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat TensorCat.DaggerCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace DouglasReutter

namespace SignedWord

instance {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] :
    Bicategory.Strict (MonoidalSingleObj (SignedWord C)) where
  id_comp f := SignedWord.ext (List.nil_append f.letters)
  comp_id f := SignedWord.ext (List.append_nil f.letters)
  assoc f g h := SignedWord.ext (List.append_assoc f.letters g.letters h.letters)
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C] [IsFusion ℂ C]

/-- The signed words of a fusion category form a fusion category. -/
theorem isFusion : IsFusion ℂ (SignedWord C) :=
  haveI : (forget C).asEquivalence.functor.Monoidal := inferInstanceAs (forget C).Monoidal
  haveI : (forget C).asEquivalence.functor.Additive := inferInstanceAs (forget C).Additive
  haveI : (forget C).asEquivalence.functor.Linear ℂ := inferInstanceAs ((forget C).Linear ℂ)
  letI := (forget C).asEquivalence.inverseMonoidal
  haveI : (forget C).asEquivalence.symm.functor.Monoidal := (forget C).asEquivalence.inverseMonoidal
  haveI : (forget C).asEquivalence.symm.functor.Additive :=
    inferInstanceAs (forget C).asEquivalence.inverse.Additive
  haveI : (forget C).asEquivalence.symm.functor.Linear ℂ :=
    inferInstanceAs ((forget C).asEquivalence.inverse.Linear ℂ)
  IsFusion.of_equivalence ℂ (forget C).asEquivalence.symm

variable [DaggerCategory C] [IsUnitaryFusion C]

omit [RightRigidCategory C] in
/-- Tensoring with an identity and composing preserves unitarity. -/
theorem dagger_unitary_step {X A B P : C} (m : A ⊗ B ≅ P) (h : dagger m.hom = m.inv) :
    dagger ((α_ X A B).hom ≫ X ◁ m.hom) = X ◁ m.inv ≫ (α_ X A B).inv := by
  rw [dagger_comp, IsUnitaryFusion.dagger_associator, IsUnitaryFusion.dagger_whiskerLeft, h]

/-- The merging isomorphisms are unitary. -/
theorem dagger_mergeIso : ∀ l l' : List (C × Bool),
    dagger (mergeIso l l').hom = (mergeIso l l').inv
  | [], _ => IsUnitaryFusion.dagger_leftUnitor _
  | _ :: l, l' => dagger_unitary_step (mergeIso l l') (dagger_mergeIso l l')

/-- The dagger of the signed words. -/
@[instance_reducible]
noncomputable def daggerCategory : DaggerCategory (SignedWord C) :=
  DaggerCategory.transport (forget C)

/-- The signed words of a unitary fusion category form a unitary fusion category. -/
theorem isUnitaryFusion [IsFusion ℂ (SignedWord C)] :
    @IsUnitaryFusion (SignedWord C) _ _ _ _ _ daggerCategory :=
  IsUnitaryFusion.transport (forget C) (dagger_id _) fun w w' =>
    dagger_mergeIso w.letters w'.letters

end SignedWord

end DouglasReutter
