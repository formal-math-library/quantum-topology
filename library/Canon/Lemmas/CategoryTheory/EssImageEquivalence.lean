import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.EssentialImage

/-!
# Equivalences between the sources of fully faithful functors

An equivalence that identifies the essential images of two fully faithful functors restricts to an
equivalence of their sources.

## Main results

* `CategoryTheory.Equivalence.exists_equivalence_of_essImage`
-/

open CategoryTheory

/-- An equivalence that identifies the essential images of two fully faithful functors restricts to
an equivalence of their sources. -/
theorem CategoryTheory.Equivalence.exists_equivalence_of_essImage {B B' D D' : Type*}
    [Category* B] [Category* B'] [Category* D] [Category* D'] (e : D ≌ D') (j : B ⥤ D) [j.Full]
    [j.Faithful] (j' : B' ⥤ D') [j'.Full] [j'.Faithful]
    (h : ∀ F, j'.essImage (e.functor.obj F) ↔ j.essImage F) :
    ∃ E : B ≌ B', Nonempty (E.functor ⋙ j' ≅ j ⋙ e.functor) := by
  let E : B ⥤ B' := Functor.essImage.liftFunctor (j ⋙ e.functor) j'
    fun X => (h _).2 (j.obj_mem_essImage X)
  let i : E ⋙ j' ≅ j ⋙ e.functor := Functor.essImage.liftFunctorCompIso _ _ _
  have : (E ⋙ j').Faithful := Functor.Faithful.of_iso i.symm
  have : (E ⋙ j').Full := Functor.Full.of_iso i.symm
  have : E.Faithful := Functor.Faithful.of_comp E j'
  have : E.Full := Functor.Full.of_comp_faithful E j'
  have : E.EssSurj := ⟨fun Y => by
    obtain ⟨X, ⟨a⟩⟩ := (h (e.functor.objPreimage (j'.obj Y))).1
      (Functor.essImage.ofIso (e.functor.objObjPreimageIso _).symm (j'.obj_mem_essImage Y))
    exact ⟨X, ⟨j'.preimageIso (i.app X ≪≫ e.functor.mapIso a ≪≫ e.functor.objObjPreimageIso _)⟩⟩⟩
  have : E.IsEquivalence := { }
  exact ⟨E.asEquivalence, ⟨i⟩⟩
