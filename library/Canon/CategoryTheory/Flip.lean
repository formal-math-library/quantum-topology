import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.NatIso
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Bicategory.Strict.Basic

namespace CategoryTheory

universe v u v₁ u₁ v₂ u₂

/-- A flip for a category `C` (Stolz and Teichner, Definition 2.37, pdf p. 27): a family of
isomorphisms `θ_Y : Y ≅ Y`, natural in `Y ∈ C`. It is encoded as an automorphism
`θ : 𝟭 C ≅ 𝟭 C` of the identity functor, so that naturality is carried by the isomorphism of
functors. There is no clause `θ ∘ θ = id`: a flip need not be an involution. A flip is a choice,
not a property of `C`: one category can carry several flips (Example 2.39; `Man` carries the
trivial flip), so this is a structure and never an instance. No size condition is imposed on `C`.

See more: Stolz and Teichner, §2, Definition 2.37 (pdf p. 27).
Catalogue: qt-def-flip-for-a-category. -/
structure Flip (C : Type u) [Category.{v} C] where
  /-- The flip `θ_Y : Y ≅ Y`, natural in `Y`, as an automorphism of the identity functor. -/
  θ : 𝟭 C ≅ 𝟭 C

/-- A functor `F : C ⥤ D` between categories with flips `θC` on `C` and `θD` on `D` is
flip-preserving (Stolz and Teichner, Definition 2.37, pdf p. 27) when ⸤F(θ_Y) = θ_{FY}⸥ for every
object `Y` of `C`: an equality of endomorphisms of `F.obj Y`. Both flips are explicit arguments,
since the condition depends on the flips chosen and not on the categories alone.

See more: stolz-teichner-susy-field-theories, §2, Definition 2.37 (pdf p. 27).
Catalogue: qt-def-flip-preserving-functor. -/
def Functor.IsFlipPreserving {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) (θC : Flip C) (θD : Flip D) : Prop :=
  ∀ Y : C, F.map (θC.θ.hom.app Y) = θD.θ.hom.app (F.obj Y)

/-- A category with flip: a category `cat` together with a flip on it (Stolz and Teichner,
Definition 2.37, pdf p. 27). These are the objects of the strict 2-category `Cat_fl`.
The universes are those of Mathlib's `Cat.{v, u}`: `cat` is a `Category.{v}` on a `Type u`, of
any size. This does not mean `SmallCategory`: large categories are objects at suitable `v, u`
(super vector spaces, a `Type (u + 1)` with hom-types in `Type u`, are an object of
`CatFl.{u, u + 1}`). Two flips on one category give two distinct objects.

See more: stolz-teichner-susy-field-theories, §2, Definition 2.37 (pdf p. 27).
Catalogue: qt-def-strict-2-category-of-categories-with-flips. -/
structure CatFl where
  /-- The underlying category. -/
  cat : Cat.{v, u}
  /-- The flip carried by the category. -/
  flip : Flip cat

namespace CatFl

/-- The strict 2-category `Cat_fl` (Stolz and Teichner, Definition 2.37, pdf p. 27): its objects
are categories with flips, its 1-morphisms `X ⟶ Y` are the flip-preserving functors
`X.cat ⥤ Y.cat`, and its 2-morphisms are all natural transformations between them. The
hom-category is the full subcategory of the functor category on `Functor.IsFlipPreserving`; no
condition is put on 2-morphisms. For flip-preserving `F, G` and a natural transformation
`N : F ⟶ G` the square `N_Y ≫ θ_{GY} = θ_{FY} ≫ N_Y` holds in two ways: by naturality of `N` at
`θ_Y`, with `θ_{FY} = F(θ_Y)` and `θ_{GY} = G(θ_Y)`, as printed; and by naturality of the flip of
the target at `N_Y`, for any natural transformation. That identities and composites of
flip-preserving functors are flip-preserving is not printed; it is proved inline below.

See more: stolz-teichner-susy-field-theories, §2, Definition 2.37 (pdf p. 27).
Catalogue: qt-def-strict-2-category-of-categories-with-flips. -/
instance bicategory : Bicategory.{max v u, max v u} CatFl.{v, u} where
  Hom X Y := ObjectProperty.FullSubcategory
    (fun F : X.cat ⥤ Y.cat => F.IsFlipPreserving X.flip Y.flip)
  id X := ⟨𝟭 X.cat, fun _ => rfl⟩
  comp F G := ⟨F.obj ⋙ G.obj, fun Y => by
    simp only [Functor.comp_map, Functor.comp_obj]
    rw [F.property Y, G.property (F.obj.obj Y)]⟩
  homCategory _ _ := ObjectProperty.FullSubcategory.category _
  whiskerLeft F _ _ η := ⟨Functor.whiskerLeft F.obj η.hom⟩
  whiskerRight η H := ⟨Functor.whiskerRight η.hom H.obj⟩
  associator F G H :=
    { hom := ⟨(Functor.associator F.obj G.obj H.obj).hom⟩
      inv := ⟨(Functor.associator F.obj G.obj H.obj).inv⟩ }
  leftUnitor F :=
    { hom := ⟨(Functor.leftUnitor F.obj).hom⟩
      inv := ⟨(Functor.leftUnitor F.obj).inv⟩ }
  rightUnitor F :=
    { hom := ⟨(Functor.rightUnitor F.obj).hom⟩
      inv := ⟨(Functor.rightUnitor F.obj).inv⟩ }
  whiskerLeft_id := by
    intros; ext : 3
    simp only [Functor.comp_obj, ObjectProperty.FullSubcategory.id_hom,
      Functor.whiskerLeft_id', NatTrans.id_app]
  whiskerLeft_comp := by
    intros; ext : 3
    simp only [Functor.comp_obj, ObjectProperty.FullSubcategory.comp_hom,
      Functor.whiskerLeft_comp, NatTrans.comp_app, Functor.whiskerLeft_app]
  id_whiskerLeft := by
    intros; ext : 3
    simp only [Functor.comp_obj, Functor.id_obj, Functor.whiskerLeft_app,
      ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Functor.leftUnitor_hom_app,
      Functor.leftUnitor_inv_app, Category.comp_id, Category.id_comp]
  comp_whiskerLeft := by
    intros; ext : 3
    simp only [Functor.comp_obj, Functor.whiskerLeft_app, Functor.whiskerLeft_twice,
      ObjectProperty.FullSubcategory.comp_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.hom_inv_id_assoc]
  id_whiskerRight := by
    intros; ext : 3
    simp only [Functor.comp_obj, ObjectProperty.FullSubcategory.id_hom,
      Functor.whiskerRight_id', NatTrans.id_app]
  comp_whiskerRight := by
    intros; ext : 3
    simp only [Functor.comp_obj, ObjectProperty.FullSubcategory.comp_hom,
      Functor.whiskerRight_comp, NatTrans.comp_app, Functor.whiskerRight_app]
  whiskerRight_id := by
    intros; ext : 3
    simp only [Functor.comp_obj, Functor.id_obj, Functor.whiskerRight_app, Functor.id_map,
      ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Functor.rightUnitor_hom_app,
      Functor.rightUnitor_inv_app, Category.comp_id, Category.id_comp]
  whiskerRight_comp := by
    intros; ext : 3
    simp only [Functor.comp_obj, Functor.whiskerRight_app, Functor.comp_map,
      Functor.whiskerRight_twice, ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  whisker_assoc := by
    intros; ext : 3
    simp only [Functor.comp_obj, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Functor.associator_hom_app,
      Functor.associator_inv_app, Category.comp_id, Category.id_comp]
  whisker_exchange := by
    intros; ext : 3
    simp only [Functor.comp_obj, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, NatTrans.naturality]
  pentagon := by
    intros; ext : 3
    simp only [Functor.comp_obj, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      Functor.whiskerRight_app, Functor.associator_hom_app, Functor.map_id,
      Functor.whiskerLeft_app, Category.comp_id]
  triangle := by
    intros; ext : 3
    simp only [Functor.comp_obj, Functor.id_obj, ObjectProperty.FullSubcategory.comp_hom,
      NatTrans.comp_app, Functor.associator_hom_app, Functor.whiskerLeft_app,
      Functor.leftUnitor_hom_app, Category.comp_id, Functor.whiskerRight_app,
      Functor.rightUnitor_hom_app, Functor.map_id]

/-- `Cat_fl` is a strict bicategory (Stolz and Teichner, Definition 2.37, pdf p. 27, where
strictness is asserted, not proved): composition of flip-preserving functors is composition of
functors, so the unit and associativity laws hold by definition, as in `Cat.bicategory.strict`.

See more: stolz-teichner-susy-field-theories, §2, Definition 2.37 (pdf p. 27).
Catalogue: qt-def-strict-2-category-of-categories-with-flips. -/
instance bicategory.strict : Bicategory.Strict CatFl.{v, u} where
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end CatFl

end CategoryTheory
