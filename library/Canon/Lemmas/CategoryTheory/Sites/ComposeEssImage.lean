import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Sites.Whiskering

/-!
# Sheaves with values in the image of a functor

Let `F` be a fully faithful functor between the categories of values of two kinds of sheaves. A
sheaf whose sections are in the essential image of `F` comes from a sheaf of the other kind.
-/

open CategoryTheory

namespace CategoryTheory.Sheaf

variable {C A B : Type*} [Category* C] {J : GrothendieckTopology C} [Category* A] [Category* B]
  (F : A ⥤ B) [J.HasSheafCompose F]

/-- The sheaves whose sections are in the image of a fully faithful functor. -/
theorem essImage_sheafCompose [F.Full] [F.Faithful]
    (hF : ∀ P : Cᵒᵖ ⥤ A, Presheaf.IsSheaf J (P ⋙ F) → Presheaf.IsSheaf J P) {K : Sheaf J B}
    (h : ∀ U, F.essImage (K.obj.obj U)) : (sheafCompose J F).essImage K := by
  let P := Functor.essImage.liftFunctor K.obj F h
  let i : P ⋙ F ≅ K.obj := Functor.essImage.liftFunctorCompIso K.obj F h
  exact ⟨⟨P, hF P ((Presheaf.isSheaf_of_iso_iff i).2 K.property)⟩,
    ⟨(fullyFaithfulSheafToPresheaf J B).preimageIso i⟩⟩

end CategoryTheory.Sheaf
