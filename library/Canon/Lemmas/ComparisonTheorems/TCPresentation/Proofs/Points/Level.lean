import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.Product

/-!
# Points of level diagrams

A point of a level diagram is a compatible family of points of its collages, one for every subset.
Points are restricted strictly along maps of subsets and of indices, and morphisms of level diagrams
send points to points.

## Main definitions

* `ComparisonTheorems.TCPresentation.Points.LevelPoint`: the category of points of a level diagram.
* `ComparisonTheorems.TCPresentation.Points.LevelPoint.restrict`: the restriction of points.
* `ComparisonTheorems.TCPresentation.Points.LevelPoint.push`: the image of points under a morphism of
  level diagrams.
-/

universe w

noncomputable section

open CategoryTheory Canon

namespace ComparisonTheorems.TCPresentation.Points

variable {k : Type w} [Field k] {n n' n'' : ℕ} {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R]

/-- A *point* of a level diagram: a point of every collage, with isomorphisms from the products of
objects to objects that respect all the structure. -/
structure LevelPoint (L : LevelData k n P) where
  /-- The point of the collage of a subset. -/
  point (S : Fin n → Bool) : CollagePoint (L.collage S)
  /-- The product of two objects. -/
  mulIso {T U W : Fin n → Bool} (s : IsColourSum T U W) {i j : P} (h : i ≤ j) :
    (L.prod s).obj h ((point T).cell i j h) ((point U).cell i j h) ≅ (point W).cell i j h
  /-- The unit object. -/
  oneIso {E : Fin n → Bool} (hE : IsColourEmpty E) {i j : P} (h : i ≤ j) :
    (L.one hE).cell i j h ≅ (point E).cell i j h
  mulIso_comp {T U W : Fin n → Bool} (s : IsColourSum T U W) {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    (((L.prod s).interchange h h' _ _ _ _).hom ≫ (L.prod s).map (h.trans h')
        ((point T).compIso h h').hom ((point U).compIso h h').hom) ≫ (mulIso s (h.trans h')).hom =
      (L.collage W).mulHom h h' (mulIso s h).hom (mulIso s h').hom ≫ ((point W).compIso h h').hom
  mulIso_unit {T U W : Fin n → Bool} (s : IsColourSum T U W) (i : P) :
    (((L.prod s).unitIso i).hom ≫ (L.prod s).map le_rfl
        ((point T).unitIso i).hom ((point U).unitIso i).hom) ≫ (mulIso s (le_refl i)).hom =
      ((point W).unitIso i).hom
  oneIso_comp {E : Fin n → Bool} (hE : IsColourEmpty E) {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    ((L.one hE).compIso h h').hom ≫ (oneIso hE (h.trans h')).hom =
      (L.collage E).mulHom h h' (oneIso hE h).hom (oneIso hE h').hom ≫
        ((point E).compIso h h').hom
  oneIso_unit {E : Fin n → Bool} (hE : IsColourEmpty E) (i : P) :
    ((L.one hE).unitIso i).hom ≫ (oneIso hE (le_refl i)).hom = ((point E).unitIso i).hom
  mulIso_α {T U V TU UV W : Fin n → Bool} (a : IsColourSum T U TU) (b : IsColourSum TU V W)
    (c : IsColourSum U V UV) (d : IsColourSum T UV W) {i j : P} (h : i ≤ j) :
    (L.prod b).map h (mulIso a h).hom (𝟙 ((point V).cell i j h)) ≫ (mulIso b h).hom =
      (L.α a b c d h _ _ _).hom ≫ (L.prod d).map h (𝟙 ((point T).cell i j h)) (mulIso c h).hom ≫
        (mulIso d h).hom
  mulIso_σ {T U W : Fin n → Bool} (a : IsColourSum T U W) (b : IsColourSum U T W) {i j : P}
    (h : i ≤ j) : (L.σ a b h _ _).hom ≫ (mulIso b h).hom = (mulIso a h).hom
  mulIso_υ {E S : Fin n → Bool} (hE : IsColourEmpty E) (a : IsColourSum E S S) {i j : P}
    (h : i ≤ j) : (L.prod a).map h (oneIso hE h).hom (𝟙 ((point S).cell i j h)) ≫ (mulIso a h).hom =
      (L.υ hE a h _).hom

namespace LevelPoint

variable {L L' L'' : LevelData k n P}

/-- A morphism of points of a level diagram. -/
@[ext]
structure Hom (x y : LevelPoint L) where
  /-- The morphism of the points of the collage of a subset. -/
  app (S : Fin n → Bool) : x.point S ⟶ y.point S
  mulIso_comm {T U W : Fin n → Bool} (s : IsColourSum T U W) {i j : P} (h : i ≤ j) :
    (x.mulIso s h).hom ≫ (app W).app i j h =
      (L.prod s).map h ((app T).app i j h) ((app U).app i j h) ≫ (y.mulIso s h).hom
  oneIso_comm {E : Fin n → Bool} (hE : IsColourEmpty E) {i j : P} (h : i ≤ j) :
    (x.oneIso hE h).hom ≫ (app E).app i j h = (y.oneIso hE h).hom

instance : Category (LevelPoint L) where
  Hom := Hom
  id x :=
    { app := fun S => 𝟙 (x.point S)
      mulIso_comm := fun s i j h => by
        rw [id_cellApp, id_cellApp, id_cellApp, CollageProduct.map_id, Category.id_comp,
          Category.comp_id]
      oneIso_comm := fun _ _ _ _ => Category.comp_id _ }
  comp f g :=
    { app := fun S => f.app S ≫ g.app S
      mulIso_comm := fun s i j h => by
        rw [comp_cellApp, comp_cellApp, comp_cellApp, ← CollageProduct.map_comp, ← Category.assoc,
          f.mulIso_comm, Category.assoc, g.mulIso_comm, Category.assoc]
      oneIso_comm := fun hE i j h => by
        rw [comp_cellApp, ← Category.assoc, f.oneIso_comm, g.oneIso_comm] }
  id_comp f := Hom.ext (funext fun _ => Category.id_comp _)
  comp_id f := Hom.ext (funext fun _ => Category.comp_id _)
  assoc f g h := Hom.ext (funext fun _ => Category.assoc _ _ _)

/-- Morphisms of points of level diagrams are equal if their components are. -/
@[ext]
theorem hom_ext {x y : LevelPoint L} {f g : x ⟶ y} (h : ∀ S, f.app S = g.app S) : f = g :=
  Hom.ext (funext h)

variable (L) in
/-- The restriction of the points of a level diagram along a map of subsets and a monotone map of
indices. -/
@[simps]
def restrict (φ : ColourMap n' n) (f : Q →o P) : LevelPoint L ⥤ LevelPoint (L.pullback φ f) where
  obj x :=
    { point := fun S => (x.point (φ.toFun S)).restrict f
      mulIso := fun s i j h => x.mulIso (φ.map_sum s) (f.monotone h)
      oneIso := fun hE i j h => x.oneIso (φ.map_empty hE) (f.monotone h)
      mulIso_comp := fun s i j l h h' => x.mulIso_comp (φ.map_sum s) (f.monotone h) (f.monotone h')
      mulIso_unit := fun s i => x.mulIso_unit (φ.map_sum s) (f i)
      oneIso_comp := fun hE i j l h h' =>
        x.oneIso_comp (φ.map_empty hE) (f.monotone h) (f.monotone h')
      oneIso_unit := fun hE i => x.oneIso_unit (φ.map_empty hE) (f i)
      mulIso_α := fun a b c d i j h =>
        x.mulIso_α (φ.map_sum a) (φ.map_sum b) (φ.map_sum c) (φ.map_sum d) (f.monotone h)
      mulIso_σ := fun a b i j h => x.mulIso_σ (φ.map_sum a) (φ.map_sum b) (f.monotone h)
      mulIso_υ := fun hE a i j h => x.mulIso_υ (φ.map_empty hE) (φ.map_sum a) (f.monotone h) }
  map u :=
    { app := fun S => (restrictPoints _ f).map (u.app (φ.toFun S))
      mulIso_comm := fun s i j h => u.mulIso_comm (φ.map_sum s) (f.monotone h)
      oneIso_comm := fun hE i j h => u.oneIso_comm (φ.map_empty hE) (f.monotone h) }

/-- The restriction along identities is the identity. -/
theorem restrict_id : restrict L (ColourMap.id n) OrderHom.id = 𝟭 (LevelPoint L) :=
  rfl

end LevelPoint

end ComparisonTheorems.TCPresentation.Points
