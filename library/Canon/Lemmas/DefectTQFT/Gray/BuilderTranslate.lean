import Canon.Lemmas.DefectTQFT.Gray.Builder.Category

/-!
# The product of a Gray category built from data, on one argument

In the Gray category of `DefectTQFT.GrayData` the product with an identity in one argument is the
given whiskering, on 2- and on 3-morphisms, and the tensorator is the given interchange, up to
identifications of 1-morphisms.  These translations turn statements about the Gray category, such
as the axioms for duals, into statements about the data.

## Main results

* `DefectTQFT.GrayData.map_left`, `DefectTQFT.GrayData.map_right`,
  `DefectTQFT.GrayData.map₂_left`, `DefectTQFT.GrayData.map₂_right`.
* `DefectTQFT.GrayData.tensorator_hom`, `DefectTQFT.GrayData.tensorator_inv`.
-/

universe w v u u₀

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace DefectTQFT.GrayData

open Pasting

variable (G : GrayData.{w, v, u, u₀}) {a b c : G.Obj} {f f' : G.Hom a b} {g g' : G.Hom b c}

/-- A product with an identity behind is the right whiskering. -/
theorem map_left (X : f ⟶ f') (g : G.Hom b c) :
    (G.comp a b c).map (X ×ₘ 𝟙 g) = G.rmap X g := by
  simp [comp, G.lmap_id]

/-- A product with an identity in front is the left whiskering. -/
theorem map_right (f : G.Hom a b) (Y : g ⟶ g') :
    (G.comp a b c).map (𝟙 f ×ₘ Y) = G.lmap f Y := by
  simp [comp, G.rmap_id]

/-- A product of a 3-morphism with an identity behind is its right whiskering. -/
theorem map₂_left {X X' : f ⟶ f'} (η : X ⟶ X') (g : G.Hom b c) :
    (G.comp a b c).map₂ (η ×ₘ 𝟙 (𝟙 g)) =
      eqToHom (G.map_left X g) ≫ G.rmap₂ η g ≫ eqToHom (G.map_left X' g).symm := by
  change G.rmap₂ η g ▷ G.lmap f' (𝟙 g) ≫ G.rmap X' g ◁ G.lmap₂ f' (𝟙 (𝟙 g)) = _
  rw [lmap₂_id, whiskerLeft_id, Category.comp_id, whiskerRight_congr _ (G.lmap_id f' g)]
  simp [Strict.rightUnitor_eqToIso]
  rfl

/-- A product of a 3-morphism with an identity in front is its left whiskering. -/
theorem map₂_right (f : G.Hom a b) {Y Y' : g ⟶ g'} (θ : Y ⟶ Y') :
    (G.comp a b c).map₂ (𝟙 (𝟙 f) ×ₘ θ) =
      eqToHom (G.map_right f Y) ≫ G.lmap₂ f θ ≫ eqToHom (G.map_right f Y').symm := by
  change G.rmap₂ (𝟙 (𝟙 f)) g ▷ G.lmap f Y ≫ G.rmap (𝟙 f) g ◁ G.lmap₂ f θ = _
  rw [rmap₂_id, id_whiskerRight, Category.id_comp, whiskerLeft_congr (G.rmap_id f g)]
  simp [Strict.leftUnitor_eqToIso]
  rfl

/-- The tensorator of the Gray category is the given interchange. -/
theorem tensorator_hom (X : f ⟶ f') (Y : g ⟶ g') :
    (G.grayCategory.tensorator X Y).hom =
      eqToHom (congrArg₂ (· ≫ ·) (G.map_left X g) (G.map_right f' Y)) ≫ (G.tens X Y).hom ≫
        eqToHom (congrArg₂ (· ≫ ·) (G.map_right f Y) (G.map_left X g')).symm := by
  have h : (G.tens (𝟙 f') (𝟙 g)).inv = eqToHom (by simp [G.rmap_id, G.lmap_id]) := by
    rw [← cancel_mono (G.tens (𝟙 f') (𝟙 g)).hom, Iso.inv_hom_id, tens_id_left, eqToHom_trans,
      eqToHom_refl]
  change ((G.mapCompIso X (𝟙 f') (𝟙 g) Y).symm ≪≫ eqToIso _ ≪≫
    G.mapCompIso (𝟙 f) X Y (𝟙 g')).hom = _
  simp [mapCompIso, h, whiskerLeft_congr (G.rmap_id f g), whiskerRight_congr _ (G.lmap_id f' g'),
    Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]
  erw [eqToHom_trans_assoc, eqToHom_trans_assoc]
  · rfl
  · simp

/-- The inverse tensorator of the Gray category is the inverse interchange. -/
theorem tensorator_inv (X : f ⟶ f') (Y : g ⟶ g') :
    (G.grayCategory.tensorator X Y).inv =
      eqToHom (congrArg₂ (· ≫ ·) (G.map_right f Y) (G.map_left X g')) ≫ (G.tens X Y).inv ≫
        eqToHom (congrArg₂ (· ≫ ·) (G.map_left X g) (G.map_right f' Y)).symm := by
  have h : G.grayCategory.tensorator X Y =
      eqToIso (congrArg₂ (· ≫ ·) (G.map_left X g) (G.map_right f' Y)) ≪≫ G.tens X Y ≪≫
        eqToIso (congrArg₂ (· ≫ ·) (G.map_right f Y) (G.map_left X g')).symm :=
    Iso.ext (G.tensorator_hom X Y)
  rw [h]
  simp only [Iso.trans_inv, eqToIso.inv]
  erw [Category.assoc]
  rfl

end DefectTQFT.GrayData
