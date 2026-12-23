import Mathlib.CategoryTheory.Localization.Monoidal.Braided
import Mathlib.CategoryTheory.Localization.Monoidal.Functor

/-!
# Braided functors out of a localization

Let `L` be a braided localization functor and `F` a functor on the localized category which lifts a
braided functor `G`. Then `F`, with the monoidal structure coming from `G`, is braided.
-/

open CategoryTheory MonoidalCategory Localization Localization.Monoidal
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace ComplementaryLemmas.TensorComplexes

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]
  (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W] [L.Braided]
  (F : D ⥤ E) (G : C ⥤ E) [G.Braided] [W.ContainsIdentities] [Lifting L W G F]

/-- The structure maps of the lifted functor respect the braidings of objects from `C`. -/
lemma functorMonoidalOfComp_braided (X Y : C) :
    letI := functorMonoidalOfComp L W F G
    μ F (L.obj X) (L.obj Y) ≫ F.map (β_ (L.obj X) (L.obj Y)).hom =
      (β_ (F.obj (L.obj X)) (F.obj (L.obj Y))).hom ≫ μ F (L.obj Y) (L.obj X) := by
  have hβ : δ L X Y ≫ (β_ (L.obj X) (L.obj Y)).hom = L.map (β_ X Y).hom ≫ δ L Y X := by
    rw [Functor.map_braiding]
    simp
  have hG := Functor.LaxBraided.braided (F := G) X Y
  have he : (Lifting.iso L W G F).inv.app (X ⊗ Y) ≫ F.map (L.map (β_ X Y).hom) =
      G.map (β_ X Y).hom ≫ (Lifting.iso L W G F).inv.app (Y ⊗ X) :=
    ((Lifting.iso L W G F).inv.naturality (β_ X Y).hom).symm
  rw [functorMonoidalOfComp_μ, functorMonoidalOfComp_μ]
  simp only [Category.assoc]
  rw [← Functor.map_comp, hβ, Functor.map_comp, reassoc_of% he, reassoc_of% hG,
    BraidedCategory.braiding_naturality_assoc]
  rfl

/-- A functor on a localization which lifts a braided functor is braided. -/
@[implicit_reducible]
def functorBraidedOfComp : F.Braided where
  toMonoidal := functorMonoidalOfComp L W F G
  braided X Y := by
    let := functorMonoidalOfComp L W F G
    have := essSurj L W
    let eX := L.objObjPreimageIso X
    let eY := L.objObjPreimageIso Y
    rw [← cancel_epi (F.map eX.hom ⊗ₘ F.map eY.hom), μ_natural_assoc,
      ← Functor.map_comp, BraidedCategory.braiding_naturality, Functor.map_comp,
      reassoc_of% (functorMonoidalOfComp_braided L W F G _ _),
      BraidedCategory.braiding_naturality_assoc, μ_natural]

end ComplementaryLemmas.TensorComplexes
