import Mathlib.CategoryTheory.FinCategory.Basic
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Finite colimits in pretriangulated categories

Epimorphisms in a pretriangulated category split. A colimit over a finite category is therefore a
retract of a finite sum, and the retracts of the values of an additive functor are closed under such
colimits.
-/

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace ComplementaryLemmas.Telescope

variable {C D : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category* D] [Preadditive D]

/-- In a pretriangulated category a colimit over a finite category is a retract of the sum of the
objects of the diagram. -/
theorem exists_retract_biproduct {J : Type} [SmallCategory J] [FinCategory J] {F : J ⥤ C}
    {c : Cocone F} (hc : IsColimit c) [HasBiproduct F.obj] :
    Nonempty (Retract c.pt (⨁ F.obj)) :=
  have : Epi (biproduct.desc c.ι.app) := ⟨fun f g h => hc.hom_ext fun j => by
    rw [← biproduct.ι_desc c.ι.app j, Category.assoc, h, Category.assoc]⟩
  have := isSplitEpi_of_epi (biproduct.desc c.ι.app)
  ⟨⟨section_ _, biproduct.desc c.ι.app, IsSplitEpi.id _⟩⟩

/-- The retracts of the values of an additive functor to a pretriangulated category are closed under
finite colimits. -/
theorem isClosedUnderColimitsOfShape_retractClosure [HasFiniteBiproducts D] (L : D ⥤ C) [L.Additive]
    (J : Type) [SmallCategory J] [FinCategory J] :
    L.essImage.retractClosure.IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le X := by
    rintro ⟨p⟩
    have := HasFiniteBiproducts.of_hasFiniteProducts (C := C)
    choose Y hY r using p.prop_diag_obj
    let N (j : J) : D := (hY j).choose
    let e (j : J) : L.obj (N j) ≅ Y j := (hY j).choose_spec.some
    obtain ⟨h⟩ := exists_retract_biproduct p.isColimit
    have h' : Retract (⨁ Y) (⨁ fun j => L.obj (N j)) := Retract.ofIso (biproduct.mapIso e).symm
    refine ObjectProperty.prop_retractClosure (L.obj_mem_essImage (⨁ N)) (h.trans
      (Retract.trans ⟨biproduct.map fun j => (r j).some.i, biproduct.map fun j => (r j).some.r, ?_⟩
        (h'.trans (Retract.ofIso (L.mapBiproduct N).symm))))
    ext
    simp

end ComplementaryLemmas.Telescope
