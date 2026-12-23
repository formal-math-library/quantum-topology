import Canon.CategoryTheory.Tricategory.Gray

/-!
# Gray categories from whiskerings and interchange cells

A Gray category is determined by strict 2-categories of morphisms, the Gray product with a fixed
1-morphism on either side as strict 2-functors, and interchange 2-isomorphisms between the two
ways of composing a 2-morphism in each argument. `DefectTQFT.GrayData` lists these data together
with the equations they have to satisfy, in the form in which a construction from diagrams
provides them: equalities between 2-morphisms are stated with `eqToHom`, and equalities between
cells of composites which are equal only after reassociating 1-morphisms with `HEq`.

## Main definitions

* `DefectTQFT.GrayData`: the data and their equations.
-/

universe w v u u₀

open CategoryTheory Bicategory

namespace DefectTQFT

set_option linter.checkUnivs false in
/-- Strict 2-categories of morphisms with a product of 1-morphisms, strictly functorial
whiskerings `rmap`, `lmap` of higher cells by 1-morphisms on either side, and interchange
2-isomorphisms `tens`, natural, compatible with composition in both arguments, and compatible
with the whiskerings. -/
structure GrayData where
  /-- The objects. -/
  Obj : Type u₀
  /-- The 2-category of morphisms between two objects. -/
  Hom : Obj → Obj → Type u
  [bicategory : ∀ a b, Bicategory.{w, v} (Hom a b)]
  [strict : ∀ a b, Bicategory.Strict (Hom a b)]
  /-- The identity 1-morphism of an object. -/
  id (a : Obj) : Hom a a
  /-- The product of composable 1-morphisms. -/
  obj {a b c : Obj} (f : Hom a b) (g : Hom b c) : Hom a c
  /-- The product of a 2-morphism with a 1-morphism on the right. -/
  rmap {a b c : Obj} {f f' : Hom a b} (X : f ⟶ f') (g : Hom b c) : obj f g ⟶ obj f' g
  /-- The product of a 2-morphism with a 1-morphism on the left. -/
  lmap {a b c : Obj} (f : Hom a b) {g g' : Hom b c} (Y : g ⟶ g') : obj f g ⟶ obj f g'
  /-- The product of a 3-morphism with a 1-morphism on the right. -/
  rmap₂ {a b c : Obj} {f f' : Hom a b} {X X' : f ⟶ f'} (η : X ⟶ X') (g : Hom b c) :
    rmap X g ⟶ rmap X' g
  /-- The product of a 3-morphism with a 1-morphism on the left. -/
  lmap₂ {a b c : Obj} (f : Hom a b) {g g' : Hom b c} {Y Y' : g ⟶ g'} (θ : Y ⟶ Y') :
    lmap f Y ⟶ lmap f Y'
  rmap_id {a b c : Obj} (f : Hom a b) (g : Hom b c) : rmap (𝟙 f) g = 𝟙 (obj f g)
  lmap_id {a b c : Obj} (f : Hom a b) (g : Hom b c) : lmap f (𝟙 g) = 𝟙 (obj f g)
  rmap_comp {a b c : Obj} {f f' f'' : Hom a b} (X : f ⟶ f') (X' : f' ⟶ f'') (g : Hom b c) :
    rmap (X ≫ X') g = rmap X g ≫ rmap X' g
  lmap_comp {a b c : Obj} (f : Hom a b) {g g' g'' : Hom b c} (Y : g ⟶ g') (Y' : g' ⟶ g'') :
    lmap f (Y ≫ Y') = lmap f Y ≫ lmap f Y'
  rmap₂_id {a b c : Obj} {f f' : Hom a b} (X : f ⟶ f') (g : Hom b c) :
    rmap₂ (𝟙 X) g = 𝟙 (rmap X g)
  lmap₂_id {a b c : Obj} (f : Hom a b) {g g' : Hom b c} (Y : g ⟶ g') :
    lmap₂ f (𝟙 Y) = 𝟙 (lmap f Y)
  rmap₂_comp {a b c : Obj} {f f' : Hom a b} {X X' X'' : f ⟶ f'} (η : X ⟶ X') (η' : X' ⟶ X'')
    (g : Hom b c) : rmap₂ (η ≫ η') g = rmap₂ η g ≫ rmap₂ η' g
  lmap₂_comp {a b c : Obj} (f : Hom a b) {g g' : Hom b c} {Y Y' Y'' : g ⟶ g'} (θ : Y ⟶ Y')
    (θ' : Y' ⟶ Y'') : lmap₂ f (θ ≫ θ') = lmap₂ f θ ≫ lmap₂ f θ'
  rmap₂_whiskerLeft {a b c : Obj} {f f' f'' : Hom a b} (X : f ⟶ f') {Z Z' : f' ⟶ f''}
    (η : Z ⟶ Z') (g : Hom b c) : rmap₂ (X ◁ η) g =
      eqToHom (rmap_comp X Z g) ≫ rmap X g ◁ rmap₂ η g ≫ eqToHom (rmap_comp X Z' g).symm
  rmap₂_whiskerRight {a b c : Obj} {f f' f'' : Hom a b} {X X' : f ⟶ f'} (η : X ⟶ X')
    (Z : f' ⟶ f'') (g : Hom b c) : rmap₂ (η ▷ Z) g =
      eqToHom (rmap_comp X Z g) ≫ rmap₂ η g ▷ rmap Z g ≫ eqToHom (rmap_comp X' Z g).symm
  lmap₂_whiskerLeft {a b c : Obj} (f : Hom a b) {g g' g'' : Hom b c} (Y : g ⟶ g')
    {Z Z' : g' ⟶ g''} (θ : Z ⟶ Z') : lmap₂ f (Y ◁ θ) =
      eqToHom (lmap_comp f Y Z) ≫ lmap f Y ◁ lmap₂ f θ ≫ eqToHom (lmap_comp f Y Z').symm
  lmap₂_whiskerRight {a b c : Obj} (f : Hom a b) {g g' g'' : Hom b c} {Y Y' : g ⟶ g'}
    (θ : Y ⟶ Y') (Z : g' ⟶ g'') : lmap₂ f (θ ▷ Z) =
      eqToHom (lmap_comp f Y Z) ≫ lmap₂ f θ ▷ lmap f Z ≫ eqToHom (lmap_comp f Y' Z).symm
  /-- The interchange of a 2-morphism in the first and one in the second argument. -/
  tens {a b c : Obj} {f f' : Hom a b} {g g' : Hom b c} (X : f ⟶ f') (Y : g ⟶ g') :
    rmap X g ≫ lmap f' Y ≅ lmap f Y ≫ rmap X g'
  tens_natural_left {a b c : Obj} {f f' : Hom a b} {g g' : Hom b c} {X X' : f ⟶ f'} (η : X ⟶ X')
    (Y : g ⟶ g') : rmap₂ η g ▷ lmap f' Y ≫ (tens X' Y).hom =
      (tens X Y).hom ≫ lmap f Y ◁ rmap₂ η g'
  tens_natural_right {a b c : Obj} {f f' : Hom a b} {g g' : Hom b c} (X : f ⟶ f') {Y Y' : g ⟶ g'}
    (θ : Y ⟶ Y') : rmap X g ◁ lmap₂ f' θ ≫ (tens X Y').hom =
      (tens X Y).hom ≫ lmap₂ f θ ▷ rmap X g'
  tens_id_left {a b c : Obj} (f : Hom a b) {g g' : Hom b c} (Y : g ⟶ g') :
    (tens (𝟙 f) Y).hom =
      eqToHom (by rw [rmap_id, rmap_id, Strict.id_comp, Strict.comp_id])
  tens_id_right {a b c : Obj} {f f' : Hom a b} (X : f ⟶ f') (g : Hom b c) :
    (tens X (𝟙 g)).hom =
      eqToHom (by rw [lmap_id, lmap_id, Strict.id_comp, Strict.comp_id])
  tens_comp_left {a b c : Obj} {f f' f'' : Hom a b} {g g' : Hom b c} (X : f ⟶ f')
    (X' : f' ⟶ f'') (Y : g ⟶ g') : (tens (X ≫ X') Y).hom =
      eqToHom (by rw [rmap_comp, Strict.assoc]) ≫ rmap X g ◁ (tens X' Y).hom ≫
        eqToHom (Strict.assoc _ _ _).symm ≫ (tens X Y).hom ▷ rmap X' g' ≫
          eqToHom (by rw [rmap_comp, Strict.assoc])
  tens_comp_right {a b c : Obj} {f f' : Hom a b} {g g' g'' : Hom b c} (X : f ⟶ f')
    (Y : g ⟶ g') (Y' : g' ⟶ g'') : (tens X (Y ≫ Y')).hom =
      eqToHom (by rw [lmap_comp, Strict.assoc]) ≫ (tens X Y).hom ▷ lmap f' Y' ≫
        eqToHom (Strict.assoc _ _ _) ≫ lmap f Y ◁ (tens X Y').hom ≫
          eqToHom (by rw [lmap_comp, Strict.assoc])
  obj_assoc {a b c d : Obj} (f : Hom a b) (g : Hom b c) (h : Hom c d) :
    obj (obj f g) h = obj f (obj g h)
  rmap_rmap {a b c d : Obj} {f f' : Hom a b} (X : f ⟶ f') (g : Hom b c) (h : Hom c d) :
    HEq (rmap (rmap X g) h) (rmap X (obj g h))
  rmap_lmap {a b c d : Obj} (f : Hom a b) {g g' : Hom b c} (Y : g ⟶ g') (h : Hom c d) :
    HEq (rmap (lmap f Y) h) (lmap f (rmap Y h))
  lmap_lmap {a b c d : Obj} (f : Hom a b) (g : Hom b c) {h h' : Hom c d} (Z : h ⟶ h') :
    HEq (lmap (obj f g) Z) (lmap f (lmap g Z))
  rmap₂_rmap₂ {a b c d : Obj} {f f' : Hom a b} {X X' : f ⟶ f'} (η : X ⟶ X') (g : Hom b c)
    (h : Hom c d) : HEq (rmap₂ (rmap₂ η g) h) (rmap₂ η (obj g h))
  rmap₂_lmap₂ {a b c d : Obj} (f : Hom a b) {g g' : Hom b c} {Y Y' : g ⟶ g'} (θ : Y ⟶ Y')
    (h : Hom c d) : HEq (rmap₂ (lmap₂ f θ) h) (lmap₂ f (rmap₂ θ h))
  lmap₂_lmap₂ {a b c d : Obj} (f : Hom a b) (g : Hom b c) {h h' : Hom c d} {Z Z' : h ⟶ h'}
    (θ : Z ⟶ Z') : HEq (lmap₂ (obj f g) θ) (lmap₂ f (lmap₂ g θ))
  tens_rmap_left {a b c d : Obj} {f f' : Hom a b} (X : f ⟶ f') (g : Hom b c) {h h' : Hom c d}
    (Z : h ⟶ h') : HEq (tens (rmap X g) Z).hom (tens X (lmap g Z)).hom
  tens_lmap_left {a b c d : Obj} (f : Hom a b) {g g' : Hom b c} (Y : g ⟶ g') {h h' : Hom c d}
    (Z : h ⟶ h') : HEq (tens (lmap f Y) Z).hom (lmap₂ f (tens Y Z).hom)
  tens_rmap_right {a b c d : Obj} {f f' : Hom a b} (X : f ⟶ f') {g g' : Hom b c} (Y : g ⟶ g')
    (h : Hom c d) : HEq (rmap₂ (tens X Y).hom h) (tens X (rmap Y h)).hom
  id_obj {a b : Obj} (f : Hom a b) : obj (id a) f = f
  obj_id {a b : Obj} (f : Hom a b) : obj f (id b) = f
  lmap_id_obj {a b : Obj} {f f' : Hom a b} (X : f ⟶ f') : HEq (lmap (id a) X) X
  rmap_obj_id {a b : Obj} {f f' : Hom a b} (X : f ⟶ f') : HEq (rmap X (id b)) X
  lmap₂_id_obj {a b : Obj} {f f' : Hom a b} {X X' : f ⟶ f'} (η : X ⟶ X') :
    HEq (lmap₂ (id a) η) η
  rmap₂_obj_id {a b : Obj} {f f' : Hom a b} {X X' : f ⟶ f'} (η : X ⟶ X') :
    HEq (rmap₂ η (id b)) η

/-- The 2-category of morphisms between two objects. -/
instance (G : GrayData.{w, v, u, u₀}) (a b : G.Obj) : Bicategory.{w, v} (G.Hom a b) :=
  G.bicategory a b

/-- The 2-category of morphisms is strict. -/
instance (G : GrayData.{w, v, u, u₀}) (a b : G.Obj) : Bicategory.Strict (G.Hom a b) :=
  G.strict a b

end DefectTQFT
