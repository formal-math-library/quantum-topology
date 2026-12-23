/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CategoryTheory.Monoidal.BraidedFunctorLift
import Canon.Lemmas.FieldTheoryResults.ConcreteTwoCategory.FullSubobject
import Canon.FieldTheoryResults.ConcreteTwoCategory.SymmetricMonoidal

/-!
# Full symmetric monoidal subcategories

A class of objects of a symmetric monoidal category that contains the unit and is closed under
tensor products is a full subobject in the 2-category of symmetric monoidal categories.

## Main definitions

* `FieldTheoryResults.ConcreteTwoCategory.fullMonoidalSubobject`: this subobject.
-/

universe u v

noncomputable section

namespace FieldTheoryResults.ConcreteTwoCategory

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]
  {P : ObjectProperty D} [P.IsMonoidal]

section

variable {W : Type u} [Category.{v} W] [MonoidalCategory W] [SymmetricCategory W]

/-- The factorisation of a symmetric monoidal functor through a full subcategory is symmetric
monoidal. -/
@[instance_reducible]
def braidedLift (F : W ⥤ D) [F.Braided] (h : ∀ X, P (F.obj X)) : (P.lift F h).Braided where
  toMonoidal := BraidedFunctor.liftMonoidal F h
  braided X Y := P.hom_ext (Functor.LaxBraided.braided (F := F) X Y)

/-- The factorisation followed by the inclusion has the structure of the functor. -/
theorem braidedLift_ι (F : W ⥤ D) [F.Braided] (h : ∀ X, P (F.obj X)) :
    letI := braidedLift F h
    (inferInstanceAs (P.lift F h ⋙ P.ι).Braided : F.Braided) = ‹F.Braided› :=
  braided_eq (Category.id_comp _) fun _ _ => Category.id_comp _

/-- Symmetric monoidal structures on a functor to a full subcategory are determined after the
inclusion. -/
theorem braided_ext_ι {J : W ⥤ P.FullSubcategory} (a b : J.Braided)
    (h : (letI := a; (inferInstance : (J ⋙ P.ι).Braided)) =
      (letI := b; (inferInstance : (J ⋙ P.ι).Braided))) : a = b :=
  braided_eq (P.hom_ext (by simpa using congrArg (fun c => c.toLaxMonoidal.ε) h)) fun x y =>
    P.hom_ext (by simpa using congrArg (fun c => c.toLaxMonoidal.μ x y) h)

/-- A natural transformation of functors to a full subcategory is monoidal when it is so after the
inclusion. -/
theorem isMonoidal_of_ι {J K : W ⥤ P.FullSubcategory} [J.Braided] [K.Braided] (α : J ⟶ K)
    (h : NatTrans.IsMonoidal (Functor.whiskerRight α P.ι)) : NatTrans.IsMonoidal α where
  unit := P.hom_ext (by simpa using h.unit)
  tensor x y := P.hom_ext (by simpa using h.tensor x y)

end

variable (P)

/-- **Full symmetric monoidal subcategories are full subobjects**: a class of objects that contains
the unit and is closed under tensor products. -/
def fullMonoidalSubobject : FullSubobject (K := smc.{u, v}) ⟨D, ⟨‹_›, ‹_›⟩⟩ where
  prop := P
  str := ⟨inferInstance, inferInstance⟩
  inclStr := inferInstanceAs P.ι.Braided
  factorStr {W} f h :=
    letI := W.str.monoidal; letI := W.str.symmetric; letI : f.toFunctor.Braided := f.str
    braidedLift f.toFunctor h
  factorStr_incl {W} f h := by
    let := W.str.monoidal; let := W.str.symmetric; let : f.toFunctor.Braided := f.str
    exact braidedLift_ι f.toFunctor h
  mapStr_ext {W J j k} h := by
    let := W.str.monoidal; let := W.str.symmetric
    exact braided_ext_ι j k h
  twoCell_ext {W J J' j k α} h := by
    let := W.str.monoidal; let := W.str.symmetric
    let : J.Braided := j
    let : J'.Braided := k
    exact isMonoidal_of_ι α h

end FieldTheoryResults.ConcreteTwoCategory
