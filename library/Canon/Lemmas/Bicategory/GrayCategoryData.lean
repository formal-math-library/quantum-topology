import Canon.Lemmas.DefectTQFT.Gray.BuilderTranslate
import Canon.Lemmas.FurtherTheory.Gray.CubicalExt
import Canon.Lemmas.FurtherTheory.Gray.GrayCategoryLaws

/-!
# Gray categories by products and tensorators

Carqueville, Meusburger and Schaumann define a Gray category (*3-dimensional defect TQFTs and
their tricategories*, Definition 3.4) by its objects, 2-categories of morphisms and identities, the
product with a 1-morphism on either side, which is a strict 2-functor, strictly associative and
unital, and the tensorators, invertible 3-morphisms that are natural, respect identities,
composition and products with a third 1-morphism.  These are the data and the equations of
`DefectTQFT.GrayData`.  A `CategoryTheory.GrayCategory` has cubical compositions instead, strictly
associative and unital homomorphisms on pairs.  The two agree.

## Main definitions

* `CategoryTheory.GrayCategory.grayData`: the products and tensorators of a Gray category.

## Main results

* `CategoryTheory.GrayCategory.bijective_grayCategory`: each Gray category is that of exactly one
  choice of products and tensorators.
-/

universe w v u u₀

open CategoryTheory Bicategory DefectTQFT FurtherTheory
open scoped CategoryTheory.Prod

namespace CategoryTheory.GrayCategory

section Whisker

variable {A B C : Type*} [Bicategory A] [Bicategory B] [Bicategory C] {F : A × B ⥤ᵖ C}

/-- The first whiskering of a cubical homomorphism preserves left whiskerings. -/
private theorem map₂_left_whiskerLeft [Bicategory.Strict B] (hF : F.IsCubical) {a a' a'' : A}
    (X : a ⟶ a') {Z Z' : a' ⟶ a''} (η : Z ⟶ Z') (b : B) :
    F.map₂ ((X ◁ η) ×ₘ 𝟙 (𝟙 b) : ((X ≫ Z) ×ₘ 𝟙 b) ⟶ ((X ≫ Z') ×ₘ 𝟙 b)) =
      eqToHom (Cubical.map_comp_left hF X Z b) ≫
        F.map (X ×ₘ 𝟙 b) ◁ F.map₂ (η ×ₘ 𝟙 (𝟙 b)) ≫
        eqToHom (Cubical.map_comp_left hF X Z' b).symm := by
  have h := Cubical.map₂_hcomp_left hF (𝟙 X) η b
  simp only [id_whiskerRight, Category.id_comp] at h
  refine eq_of_heq (h.trans (HEq.trans (heq_of_eq ?_) (Pasting.conj_eqToHom_heq _ _ _).symm))
  have : F.map₂ (𝟙 X ×ₘ 𝟙 (𝟙 b) : (X ×ₘ 𝟙 b) ⟶ (X ×ₘ 𝟙 b)) = 𝟙 _ := F.map₂_id _
  rw [this, id_whiskerRight, Category.id_comp]

/-- The first whiskering of a cubical homomorphism preserves right whiskerings. -/
private theorem map₂_left_whiskerRight [Bicategory.Strict B] (hF : F.IsCubical) {a a' a'' : A}
    {X X' : a ⟶ a'} (η : X ⟶ X') (Z : a' ⟶ a'') (b : B) :
    F.map₂ ((η ▷ Z) ×ₘ 𝟙 (𝟙 b) : ((X ≫ Z) ×ₘ 𝟙 b) ⟶ ((X' ≫ Z) ×ₘ 𝟙 b)) =
      eqToHom (Cubical.map_comp_left hF X Z b) ≫
        F.map₂ (η ×ₘ 𝟙 (𝟙 b)) ▷ F.map (Z ×ₘ 𝟙 b) ≫
        eqToHom (Cubical.map_comp_left hF X' Z b).symm := by
  have h := Cubical.map₂_hcomp_left hF η (𝟙 Z) b
  simp only [whiskerLeft_id, Category.comp_id] at h
  refine eq_of_heq (h.trans (HEq.trans (heq_of_eq ?_) (Pasting.conj_eqToHom_heq _ _ _).symm))
  have : F.map₂ (𝟙 Z ×ₘ 𝟙 (𝟙 b) : (Z ×ₘ 𝟙 b) ⟶ (Z ×ₘ 𝟙 b)) = 𝟙 _ := F.map₂_id _
  rw [this, whiskerLeft_id, Category.comp_id]

/-- The second whiskering of a cubical homomorphism preserves left whiskerings. -/
private theorem map₂_right_whiskerLeft [Bicategory.Strict A] (hF : F.IsCubical) (a : A)
    {b b' b'' : B} (Y : b ⟶ b') {Z Z' : b' ⟶ b''} (θ : Z ⟶ Z') :
    F.map₂ (𝟙 (𝟙 a) ×ₘ (Y ◁ θ) : (𝟙 a ×ₘ (Y ≫ Z)) ⟶ (𝟙 a ×ₘ (Y ≫ Z'))) =
      eqToHom (Cubical.map_comp_right hF a Y Z) ≫
        F.map (𝟙 a ×ₘ Y) ◁ F.map₂ (𝟙 (𝟙 a) ×ₘ θ) ≫
        eqToHom (Cubical.map_comp_right hF a Y Z').symm := by
  have h := Cubical.map₂_hcomp_right hF a (𝟙 Y) θ
  simp only [id_whiskerRight, Category.id_comp] at h
  refine eq_of_heq (h.trans (HEq.trans (heq_of_eq ?_) (Pasting.conj_eqToHom_heq _ _ _).symm))
  have : F.map₂ (𝟙 (𝟙 a) ×ₘ 𝟙 Y : (𝟙 a ×ₘ Y) ⟶ (𝟙 a ×ₘ Y)) = 𝟙 _ := F.map₂_id _
  rw [this, id_whiskerRight, Category.id_comp]

/-- The second whiskering of a cubical homomorphism preserves right whiskerings. -/
private theorem map₂_right_whiskerRight [Bicategory.Strict A] (hF : F.IsCubical) (a : A)
    {b b' b'' : B} {Y Y' : b ⟶ b'} (θ : Y ⟶ Y') (Z : b' ⟶ b'') :
    F.map₂ (𝟙 (𝟙 a) ×ₘ (θ ▷ Z) : (𝟙 a ×ₘ (Y ≫ Z)) ⟶ (𝟙 a ×ₘ (Y' ≫ Z))) =
      eqToHom (Cubical.map_comp_right hF a Y Z) ≫
        F.map₂ (𝟙 (𝟙 a) ×ₘ θ) ▷ F.map (𝟙 a ×ₘ Z) ≫
        eqToHom (Cubical.map_comp_right hF a Y' Z).symm := by
  have h := Cubical.map₂_hcomp_right hF a θ (𝟙 Z)
  simp only [whiskerLeft_id, Category.comp_id] at h
  refine eq_of_heq (h.trans (HEq.trans (heq_of_eq ?_) (Pasting.conj_eqToHom_heq _ _ _).symm))
  have : F.map₂ (𝟙 (𝟙 a) ×ₘ 𝟙 Z : (𝟙 a ×ₘ Z) ⟶ (𝟙 a ×ₘ Z)) = 𝟙 _ := F.map₂_id _
  rw [this, whiskerLeft_id, Category.comp_id]

/-- A homomorphism on pairs sends a pair of identities to an identity. -/
private theorem map₂_pair_id {a a' : A} {b b' : B} (X : a ⟶ a') (Y : b ⟶ b') :
    F.map₂ (𝟙 X ×ₘ 𝟙 Y : (X ×ₘ Y) ⟶ (X ×ₘ Y)) = 𝟙 (F.map (X ×ₘ Y)) :=
  F.map₂_id _

/-- A composite of two cells between identifications is the composite. -/
private theorem conj_heq {a a' : A} {f₀ f₁ f₂ f₃ f₄ f₅ : a ⟶ a'} (h : f₀ = f₁) (η : f₁ ⟶ f₂)
    (e : f₂ = f₃) (θ : f₃ ⟶ f₄) (h' : f₄ = f₅) :
    HEq (eqToHom h ≫ η ≫ eqToHom e ≫ θ ≫ eqToHom h') (η ≫ eqToHom e ≫ θ) := by
  subst h h'
  simp

end Whisker

variable (G : GrayCategory.{w, v, u, u₀})

/-- The products with a 1-morphism on either side and the tensorators of a Gray category. -/
def grayData : GrayData.{w, v, u, u₀} where
  Obj := G.Obj
  Hom := G.Hom
  id := G.id
  obj f g := (G.comp _ _ _).obj (f, g)
  rmap X g := (G.comp _ _ _).map (X ×ₘ 𝟙 g)
  lmap f _ _ Y := (G.comp _ _ _).map (𝟙 f ×ₘ Y)
  rmap₂ η g := (G.comp _ _ _).map₂ (η ×ₘ 𝟙 (𝟙 g))
  lmap₂ f _ _ _ _ θ := (G.comp _ _ _).map₂ (𝟙 (𝟙 f) ×ₘ θ)
  rmap_id f g := Cubical.map_id (G.comp_isCubical _ _ _) f g
  lmap_id f g := Cubical.map_id (G.comp_isCubical _ _ _) f g
  rmap_comp X X' g := Cubical.map_comp_left (G.comp_isCubical _ _ _) X X' g
  lmap_comp f _ _ _ Y Y' := Cubical.map_comp_right (G.comp_isCubical _ _ _) f Y Y'
  rmap₂_id X g := (G.comp _ _ _).map₂_id _
  lmap₂_id f _ _ Y := (G.comp _ _ _).map₂_id _
  rmap₂_comp η η' g := by
    rw [← PrelaxFunctor.map₂_comp]
    exact congrArg _ (Prod.ext rfl (Category.comp_id _).symm)
  lmap₂_comp f _ _ _ _ _ θ θ' := by
    rw [← PrelaxFunctor.map₂_comp]
    exact congrArg _ (Prod.ext (Category.comp_id _).symm rfl)
  rmap₂_whiskerLeft X _ _ η g := map₂_left_whiskerLeft (G.comp_isCubical _ _ _) X η g
  rmap₂_whiskerRight η Z g := map₂_left_whiskerRight (G.comp_isCubical _ _ _) η Z g
  lmap₂_whiskerLeft f _ _ _ Y _ _ θ := map₂_right_whiskerLeft (G.comp_isCubical _ _ _) f Y θ
  lmap₂_whiskerRight f _ _ _ _ _ θ Z := map₂_right_whiskerRight (G.comp_isCubical _ _ _) f θ Z
  tens X Y := G.tensorator X Y
  tens_natural_left {_ _ _ f f' _ _ _ _} η Y := by
    have h := GrayLaws.tensorator_natural G η (𝟙 Y)
    rw [grayProduct₂, map₂_pair_id (F := G.comp _ _ _) (𝟙 f') Y,
      map₂_pair_id (F := G.comp _ _ _) (𝟙 f) Y] at h
    simpa using h
  tens_natural_right {_ _ _ _ _ g g'} X _ _ θ := by
    have h := GrayLaws.tensorator_natural G (𝟙 X) θ
    rw [grayProduct₂, map₂_pair_id (F := G.comp _ _ _) X (𝟙 g),
      map₂_pair_id (F := G.comp _ _ _) X (𝟙 g')] at h
    simpa using h
  tens_id_left f g g' Y := by
    obtain ⟨e, he⟩ := (G.comp_isCubical _ _ _).2.1 (𝟙 f) Y (𝟙 g')
    refine eq_of_heq ((GrayLaws.tensorator_heq G (𝟙 f) Y).trans ?_)
    rw [he]
    refine Pasting.eqToHom_heq rfl rfl e _ (heq_of_eq (e.trans ?_))
    rw [Cubical.map_id (G.comp_isCubical _ _ _), Cubical.map_id (G.comp_isCubical _ _ _)]
    simp
  tens_id_right {_ _ _ f _} X g := by
    obtain ⟨e, he⟩ := (G.comp_isCubical _ _ _).2.2 (𝟙 f) X (𝟙 g)
    refine eq_of_heq ((GrayLaws.tensorator_heq G X (𝟙 g)).trans ?_)
    rw [he]
    refine Pasting.eqToHom_heq rfl rfl e _ (heq_of_eq (e.trans ?_))
    rw [Cubical.map_id (G.comp_isCubical _ _ _), Cubical.map_id (G.comp_isCubical _ _ _)]
    simp
  tens_comp_left X X' Y :=
    eq_of_heq ((GrayLaws.tensorator_comp_left G X X' Y).trans (conj_heq _ _ _ _ _).symm)
  tens_comp_right X Y Y' :=
    eq_of_heq ((GrayLaws.tensorator_comp_right G X Y Y').trans (conj_heq _ _ _ _ _).symm)
  obj_assoc f g h := GrayLaws.obj_assoc G f g h
  rmap_rmap X g h := by
    have h₁ := GrayLaws.map_assoc G X (𝟙 g) (𝟙 h)
    rwa [Cubical.map_id (G.comp_isCubical _ _ _)] at h₁
  rmap_lmap f _ _ Y h := GrayLaws.map_assoc G (𝟙 f) Y (𝟙 h)
  lmap_lmap f g _ _ Z := by
    have h₁ := GrayLaws.map_assoc G (𝟙 f) (𝟙 g) Z
    rwa [Cubical.map_id (G.comp_isCubical _ _ _)] at h₁
  rmap₂_rmap₂ {_ _ _ _ _ _ X X'} η g h :=
    (GrayLaws.map₂_assoc G η (𝟙 (𝟙 g)) (𝟙 (𝟙 h))).trans (by
      rw [map₂_pair_id (F := G.comp _ _ _) (𝟙 g) (𝟙 h), Cubical.map_id (G.comp_isCubical _ _ _)])
  rmap₂_lmap₂ f _ _ _ _ θ h := GrayLaws.map₂_assoc G (𝟙 (𝟙 f)) θ (𝟙 (𝟙 h))
  lmap₂_lmap₂ f g _ _ Z Z' θ :=
    HEq.trans (by
      rw [map₂_pair_id (F := G.comp _ _ _) (𝟙 f) (𝟙 g), Cubical.map_id (G.comp_isCubical _ _ _)])
        (GrayLaws.map₂_assoc G (𝟙 (𝟙 f)) (𝟙 (𝟙 g)) θ)
  tens_rmap_left X g _ _ Z := GrayLaws.tensorator_map_left G X g Z
  tens_lmap_left f _ _ Y _ _ Z := GrayLaws.tensorator_map_middle G f Y Z
  tens_rmap_right X _ _ Y h := GrayLaws.tensorator_map_right G X Y h
  id_obj f := congrArg (fun F : _ ⥤ᵖ _ => F.obj f) (G.id_comp _ _)
  obj_id f := congrArg (fun F : _ ⥤ᵖ _ => F.obj f) (G.comp_id _ _)
  lmap_id_obj X := GrayLaws.map_id_comp G X
  rmap_obj_id X := GrayLaws.map_comp_id G X
  lmap₂_id_obj η := GrayLaws.map₂_id_comp G η
  rmap₂_obj_id η := GrayLaws.map₂_comp_id G η

/-- The composition that the products and tensorators of a Gray category give is the given one. -/
theorem grayData_comp (a b c : G.grayData.Obj) : G.grayData.comp a b c = G.comp a b c := by
  let D := G.grayData
  refine Cubical.ext (D.comp_isCubical a b c) (G.comp_isCubical a b c) (fun _ _ => rfl)
    (fun X g => heq_of_eq (D.map_left X g)) (fun f _ _ Y => heq_of_eq (D.map_right f Y))
    (fun η g => ?_) (fun f _ _ _ _ θ => ?_) (fun X Y => ?_)
  · exact (heq_of_eq (D.map₂_left η g)).trans (Pasting.conj_eqToHom_heq _ _ _)
  · exact (heq_of_eq (D.map₂_right f θ)).trans (Pasting.conj_eqToHom_heq _ _ _)
  · refine (GrayLaws.tensorator_heq D.grayCategory X Y).symm.trans ?_
    refine (heq_of_eq (D.tensorator_hom X Y)).trans ((Pasting.conj_eqToHom_heq _ _ _).trans ?_)
    exact GrayLaws.tensorator_heq G X Y

/-- Gray categories with the same 2-categories, identities and compositions are equal. -/
private theorem eq_of_comp {G G' : GrayCategory.{w, v, u, u₀}} (hO : G.Obj = G'.Obj)
    (hH : HEq G.Hom G'.Hom) (hB : HEq G.bicategory G'.bicategory) (hi : HEq G.id G'.id)
    (hc : HEq G.comp G'.comp) : G = G' := by
  obtain ⟨Obj, Hom, id, comp, _, _, _, _⟩ := G
  obtain ⟨Obj', Hom', id', comp', _, _, _, _⟩ := G'
  dsimp only at hO hH hB hi hc
  subst hO
  cases hH
  cases hB
  cases hi
  cases hc
  rfl

/-- A Gray category is the one of its products and tensorators. -/
theorem grayCategory_grayData : G.grayData.grayCategory = G :=
  eq_of_comp rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq (funext fun a => funext fun b =>
    funext fun c => G.grayData_comp a b c))

/-- Isomorphisms with equal ends and equal underlying morphisms are equal. -/
private theorem iso_heq {C : Type*} [Category C] {x x' y y' : C} (hx : x = x') (hy : y = y')
    {e : x ≅ y} {e' : x' ≅ y'} (h : HEq e.hom e'.hom) : HEq e e' := by
  subst hx hy
  exact heq_of_eq (Iso.ext (eq_of_heq h))

/-- Data with the same 2-categories, identities, products and tensorators are equal. -/
private theorem eq_of_heq_fields {D D' : GrayData.{w, v, u, u₀}} (hO : D.Obj = D'.Obj)
    (hH : HEq D.Hom D'.Hom) (hB : HEq D.bicategory D'.bicategory) (hi : HEq D.id D'.id)
    (ho : HEq (@GrayData.obj D) (@GrayData.obj D'))
    (hr : HEq (@GrayData.rmap D) (@GrayData.rmap D'))
    (hl : HEq (@GrayData.lmap D) (@GrayData.lmap D'))
    (hr₂ : HEq (@GrayData.rmap₂ D) (@GrayData.rmap₂ D'))
    (hl₂ : HEq (@GrayData.lmap₂ D) (@GrayData.lmap₂ D'))
    (ht : HEq (@GrayData.tens D) (@GrayData.tens D')) : D = D' := by
  obtain ⟨Obj, Hom, id, obj, rmap, lmap, rmap₂, lmap₂, _, _, _, _, _, _, _, _, _, _, _, _, tens,
    _⟩ := D
  obtain ⟨Obj', Hom', id', obj', rmap', lmap', rmap₂', lmap₂', _, _, _, _, _, _, _, _, _, _, _, _,
    tens', _⟩ := D'
  dsimp only at hO hH hB hi ho hr hl hr₂ hl₂ ht
  subst hO
  cases hH
  cases hB
  cases hi
  cases ho
  cases hr
  cases hl
  cases hr₂
  cases hl₂
  cases ht
  rfl

section

variable (D : GrayData.{w, v, u, u₀}) {a b c : D.Obj} {f f' : D.Hom a b} {g g' : D.Hom b c}

/-- The product of a pair of 3-morphisms with an identity behind is the product on the right. -/
private theorem rmap₂_heq {X X' : f ⟶ f'} (η : X ⟶ X') (g : D.Hom b c) :
    HEq ((D.comp a b c).map₂ (η ×ₘ 𝟙 (𝟙 g) : (X ×ₘ 𝟙 g) ⟶ (X' ×ₘ 𝟙 g))) (D.rmap₂ η g) :=
  (heq_of_eq (D.map₂_left η g)).trans (Pasting.conj_eqToHom_heq _ _ _)

/-- The product of a pair of 3-morphisms with an identity in front is the product on the left. -/
private theorem lmap₂_heq (f : D.Hom a b) {Y Y' : g ⟶ g'} (θ : Y ⟶ Y') :
    HEq ((D.comp a b c).map₂ (𝟙 (𝟙 f) ×ₘ θ : (𝟙 f ×ₘ Y) ⟶ (𝟙 f ×ₘ Y'))) (D.lmap₂ f θ) :=
  (heq_of_eq (D.map₂_right f θ)).trans (Pasting.conj_eqToHom_heq _ _ _)

/-- The tensorator of the Gray category is the given one. -/
private theorem tens_heq (X : f ⟶ f') (Y : g ⟶ g') :
    HEq (D.grayCategory.tensorator X Y) (D.tens X Y) := by
  refine iso_heq (congrArg₂ (· ≫ ·) (D.map_left X g) (D.map_right f' Y))
    (congrArg₂ (· ≫ ·) (D.map_right f Y) (D.map_left X g')) ?_
  exact (heq_of_eq (D.tensorator_hom X Y)).trans (Pasting.conj_eqToHom_heq _ _ _)

end

/-- Products and tensorators are those of their Gray category. -/
theorem grayData_grayCategory (D : GrayData.{w, v, u, u₀}) : D.grayCategory.grayData = D := by
  refine eq_of_heq_fields rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl (heq_of_eq ?_) (heq_of_eq ?_)
    ?_ ?_ ?_
  · funext a b c f f' X g
    exact D.map_left X g
  · funext a b c f g g' Y
    exact D.map_right f Y
  · iterate 9 refine Function.hfunext rfl fun _ _ h => ?_; cases h
    exact rmap₂_heq D _ _
  · iterate 9 refine Function.hfunext rfl fun _ _ h => ?_; cases h
    exact lmap₂_heq D _ _
  · iterate 9 refine Function.hfunext rfl fun _ _ h => ?_; cases h
    exact tens_heq D _ _

/-- **The two definitions of a Gray category agree**: the data and equations of Definition 3.4 of
Carqueville, Meusburger and Schaumann, the products with a 1-morphism on either side and the
tensorators, correspond one to one to cubical, strictly associative and unital compositions. -/
theorem bijective_grayCategory : Function.Bijective
    (GrayData.grayCategory : GrayData.{w, v, u, u₀} → GrayCategory.{w, v, u, u₀}) :=
  Function.bijective_iff_has_inverse.2 ⟨grayData, grayData_grayCategory, grayCategory_grayData⟩

end CategoryTheory.GrayCategory
