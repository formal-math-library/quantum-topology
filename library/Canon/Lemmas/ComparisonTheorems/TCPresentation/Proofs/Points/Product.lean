import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.Collage
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.Graded

/-!
# Products of points of collages

A product of collages sends a point of each of the two factors to a point of the product.

## Main definitions

* `ComparisonTheorems.TCPresentation.Points.prodPoint`: the product of two points.
* `ComparisonTheorems.TCPresentation.Points.levelTensor`: the points of a level diagram with their
  products.
-/

universe w

noncomputable section

open CategoryTheory Canon

namespace ComparisonTheorems.TCPresentation.Points

variable {k : Type w} [Field k] {P : Type} [Preorder P]

section Product

variable {A B C : Collage k P} (Φ : CollageProduct A B C)

/-- The product of a composite on the left with a morphism. -/
@[reassoc]
theorem prod_map_comp_left {i j : P} (h : i ≤ j) {X X' X'' : A.Cell i j h} (f : X ⟶ X')
    (f' : X' ⟶ X'') {Y Y' : B.Cell i j h} (g : Y ⟶ Y') :
    Φ.map h (f ≫ f') g = Φ.map h f (𝟙 Y) ≫ Φ.map h f' g := by
  rw [Φ.map_comp, Category.id_comp]

/-- The product of a morphism with a composite on the right. -/
@[reassoc]
theorem prod_map_comp_right {i j : P} (h : i ≤ j) {X X' : A.Cell i j h} (f : X ⟶ X')
    {Y Y' Y'' : B.Cell i j h} (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    Φ.map h f (g ≫ g') = Φ.map h (𝟙 X) g ≫ Φ.map h f g' := by
  rw [Φ.map_comp, Category.id_comp]

/-- The interchange of products and composites is natural. -/
@[reassoc]
theorem interchange_naturality {i j l : P} (h : i ≤ j) (h' : j ≤ l) {X₁ X₂ : A.Cell i j h}
    (f : X₁ ⟶ X₂) {Y₁ Y₂ : B.Cell i j h} (g : Y₁ ⟶ Y₂) {X₁' X₂' : A.Cell j l h'} (f' : X₁' ⟶ X₂')
    {Y₁' Y₂' : B.Cell j l h'} (g' : Y₁' ⟶ Y₂') :
    C.mulHom h h' (Φ.map h f g) (Φ.map h' f' g') ≫ (Φ.interchange h h' X₂ Y₂ X₂' Y₂').hom =
      (Φ.interchange h h' X₁ Y₁ X₁' Y₁').hom ≫
        Φ.map (h.trans h') (A.mulHom h h' f f') (B.mulHom h h' g g') :=
  Φ.interchange_naturality h h' f g f' g'

/-- The interchange of products and composites is associative. -/
@[reassoc]
theorem interchange_assoc {i j l p : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    (X : A.Cell i j h) (Y : B.Cell i j h) (X' : A.Cell j l h') (Y' : B.Cell j l h')
    (X'' : A.Cell l p h'') (Y'' : B.Cell l p h'') :
    C.mulHom (h.trans h') h'' (Φ.interchange h h' X Y X' Y').hom (𝟙 (Φ.obj h'' X'' Y'')) ≫
        (Φ.interchange (h.trans h') h'' (A.mul h h' X X') (B.mul h h' Y Y') X'' Y'').hom ≫
          Φ.map _ (A.assoc h h' h'' X X' X'').hom (B.assoc h h' h'' Y Y' Y'').hom =
      (C.assoc h h' h'' (Φ.obj h X Y) (Φ.obj h' X' Y') (Φ.obj h'' X'' Y'')).hom ≫
        C.mulHom h (h'.trans h'') (𝟙 (Φ.obj h X Y)) (Φ.interchange h' h'' X' Y' X'' Y'').hom ≫
          (Φ.interchange h (h'.trans h'') X Y (A.mul h' h'' X' X'') (B.mul h' h'' Y' Y'')).hom := by
  rw [C.mulHom_id_right, C.mulHom_id_left]
  exact Φ.interchange_assoc h h' h'' X Y X' Y' X'' Y''

/-- The product of two points. -/
def prodPoint (x : CollagePoint A) (y : CollagePoint B) : CollagePoint C where
  cell _ _ h := Φ.obj h (x.cell _ _ h) (y.cell _ _ h)
  compIso h h' := Φ.interchange h h' _ _ _ _ ≪≫ Φ.mapIso _ (x.compIso h h') (y.compIso h h')
  unitIso i := Φ.unitIso i ≪≫ Φ.mapIso _ (x.unitIso i) (y.unitIso i)
  compIso_assoc {i j l p} h h' h'' := by
    rw [← C.mulHom_id_right, ← C.mulHom_id_left]
    simp only [Iso.trans_hom, Φ.mapIso_hom]
    rw [mulHom_comp_left_assoc, ← Φ.map_id, interchange_naturality_assoc, Φ.map_comp, point_assoc,
      point_assoc, ← Φ.map_comp, ← Φ.map_comp, Φ.map_id, interchange_assoc_assoc,
      mulHom_comp_right_assoc, ← Φ.map_id, interchange_naturality_assoc]
  compIso_lu {i j} h := by
    rw [← C.mulHom_id_right]
    simp only [Iso.trans_hom, Φ.mapIso_hom]
    rw [mulHom_comp_left_assoc, ← Φ.map_id, interchange_naturality_assoc, Φ.map_comp, point_lu,
      point_lu, Φ.map_id, C.mulHom_id_right]
    exact Φ.interchange_lu h (x.cell _ _ h) (y.cell _ _ h)
  compIso_ru {i j} h := by
    rw [← C.mulHom_id_left]
    simp only [Iso.trans_hom, Φ.mapIso_hom]
    rw [mulHom_comp_right_assoc, ← Φ.map_id, interchange_naturality_assoc, Φ.map_comp, point_ru,
      point_ru, Φ.map_id, C.mulHom_id_left]
    exact Φ.interchange_ru h (x.cell _ _ h) (y.cell _ _ h)

/-- The product of two morphisms of points. -/
def prodPointMap {x x' : CollagePoint A} {y y' : CollagePoint B} (f : x ⟶ x') (g : y ⟶ y') :
    prodPoint Φ x y ⟶ prodPoint Φ x' y' where
  app _ _ h := Φ.map h (f.app _ _ h) (g.app _ _ h)
  comp_comm {i j l} h h' := by
    change ((Φ.interchange h h' _ _ _ _).hom ≫ Φ.map _ _ _) ≫ Φ.map _ _ _ =
      C.mulHom h h' (Φ.map h (f.app _ _ h) (g.app _ _ h)) (Φ.map h' (f.app _ _ h') (g.app _ _ h')) ≫
        (Φ.interchange h h' _ _ _ _).hom ≫ Φ.map _ _ _
    rw [interchange_naturality_assoc, Φ.map_comp, ← f.comp_comm, ← g.comp_comm,
      Category.assoc, Φ.map_comp]
  unit_comm i := by
    change ((Φ.unitIso i).hom ≫ Φ.map _ _ _) ≫ Φ.map _ _ _ = (Φ.unitIso i).hom ≫ Φ.map _ _ _
    rw [Category.assoc, Φ.map_comp, f.unit_comm, g.unit_comm]

end Product

/-! ### Points of level diagrams -/

variable {n : ℕ}

/-- The points of the collages of a level diagram, with their products. -/
def levelTensor (L : LevelData k n P) : ColourTensor fun S => CollagePoint (L.collage S) where
  obj s x y := prodPoint (L.prod s) x y
  map s _ _ _ _ f g := prodPointMap (L.prod s) f g
  map_id s x y := point_hom_ext fun _ _ h => (L.prod s).map_id h _ _
  map_comp s _ _ _ _ _ _ f f' g g' :=
    point_hom_ext fun _ _ h => ((L.prod s).map_comp h _ _ _ _).symm
  one hE := L.one hE
  α a b c d x y z := pointIso
    (fun _ _ h => L.α a b c d h (x.cell _ _ h) (y.cell _ _ h) (z.cell _ _ h))
    (fun h h' => by
      change (((L.prod b).interchange h h' _ _ _ _).hom ≫ (L.prod b).map _
          (((L.prod a).interchange h h' _ _ _ _).hom ≫
            (L.prod a).map _ (x.compIso h h').hom (y.compIso h h').hom) (z.compIso h h').hom) ≫
          (L.α a b c d _ _ _ _).hom =
        (L.collage _).mulHom h h' (L.α a b c d h (x.cell _ _ h) (y.cell _ _ h) (z.cell _ _ h)).hom
            (L.α a b c d h' (x.cell _ _ h') (y.cell _ _ h') (z.cell _ _ h')).hom ≫
          ((L.prod d).interchange h h' _ _ _ _).hom ≫ (L.prod d).map _ (x.compIso h h').hom
            (((L.prod c).interchange h h' _ _ _ _).hom ≫
              (L.prod c).map _ (y.compIso h h').hom (z.compIso h h').hom)
      have e := L.α_comp a b c d h h' (x.cell _ _ h) (y.cell _ _ h) (z.cell _ _ h)
        (x.cell _ _ h') (y.cell _ _ h') (z.cell _ _ h')
      rw [prod_map_comp_left, prod_map_comp_right, Category.assoc, Category.assoc,
        L.α_naturality, reassoc_of% e])
    fun i => by
      change (((L.prod b).unitIso i).hom ≫ (L.prod b).map _
          (((L.prod a).unitIso i).hom ≫ (L.prod a).map _ (x.unitIso i).hom (y.unitIso i).hom)
            (z.unitIso i).hom) ≫ (L.α a b c d _ _ _ _).hom =
        ((L.prod d).unitIso i).hom ≫ (L.prod d).map _ (x.unitIso i).hom
          (((L.prod c).unitIso i).hom ≫ (L.prod c).map _ (y.unitIso i).hom (z.unitIso i).hom)
      have e := L.α_unit a b c d i
      rw [prod_map_comp_left, prod_map_comp_right, Category.assoc, Category.assoc,
        L.α_naturality, reassoc_of% e]
  σ a b x y := pointIso (fun _ _ h => L.σ a b h (x.cell _ _ h) (y.cell _ _ h))
    (fun h h' => by
      change (((L.prod a).interchange h h' _ _ _ _).hom ≫
          (L.prod a).map _ (x.compIso h h').hom (y.compIso h h').hom) ≫ (L.σ a b _ _ _).hom =
        (L.collage _).mulHom h h' (L.σ a b h (x.cell _ _ h) (y.cell _ _ h)).hom
            (L.σ a b h' (x.cell _ _ h') (y.cell _ _ h')).hom ≫
          ((L.prod b).interchange h h' _ _ _ _).hom ≫
            (L.prod b).map _ (y.compIso h h').hom (x.compIso h h').hom
      have e := L.σ_comp a b h h' (x.cell _ _ h) (y.cell _ _ h) (x.cell _ _ h') (y.cell _ _ h')
      rw [Category.assoc, L.σ_naturality, reassoc_of% e])
    fun i => by
      change (((L.prod a).unitIso i).hom ≫ (L.prod a).map _ (x.unitIso i).hom (y.unitIso i).hom) ≫
          (L.σ a b _ _ _).hom =
        ((L.prod b).unitIso i).hom ≫ (L.prod b).map _ (y.unitIso i).hom (x.unitIso i).hom
      have e := L.σ_unit a b i
      rw [Category.assoc, L.σ_naturality, reassoc_of% e]
  υ hE a x := pointIso (fun _ _ h => L.υ hE a h (x.cell _ _ h))
    (fun h h' => by
      change (((L.prod a).interchange h h' _ _ _ _).hom ≫
          (L.prod a).map _ ((L.one hE).compIso h h').hom (x.compIso h h').hom) ≫
            (L.υ hE a _ _).hom =
        (L.collage _).mulHom h h'
          (L.υ hE a h (x.cell _ _ h)).hom (L.υ hE a h' (x.cell _ _ h')).hom ≫
            (x.compIso h h').hom
      have e := L.υ_comp hE a h h' (x.cell _ _ h) (x.cell _ _ h')
      rw [← Category.comp_id ((L.one hE).compIso h h').hom, prod_map_comp_left,
        Category.assoc, Category.assoc, L.υ_naturality, reassoc_of% e])
    fun i => by
      change (((L.prod a).unitIso i).hom ≫
          (L.prod a).map _ ((L.one hE).unitIso i).hom (x.unitIso i).hom) ≫ (L.υ hE a _ _).hom =
        (x.unitIso i).hom
      have e := L.υ_unit hE a i
      rw [← Category.comp_id ((L.one hE).unitIso i).hom, prod_map_comp_left,
        Category.assoc, Category.assoc, L.υ_naturality, reassoc_of% e]
  α_naturality a b c d _ _ f _ _ g _ _ e := point_hom_ext fun _ _ h =>
    L.α_naturality a b c d h (f.app _ _ h) (g.app _ _ h) (e.app _ _ h)
  σ_naturality a b _ _ f _ _ g := point_hom_ext fun _ _ h =>
    L.σ_naturality a b h (f.app _ _ h) (g.app _ _ h)
  υ_naturality hE a _ _ f := point_hom_ext fun _ _ h => L.υ_naturality hE a h (f.app _ _ h)
  pentagon a b c d e f g p q r x y z o := point_hom_ext fun _ _ h =>
    L.α_pentagon a b c d e f g p q r h (x.cell _ _ h) (y.cell _ _ h) (z.cell _ _ h) (o.cell _ _ h)
  hexagon a b c d e f g p q x y z := point_hom_ext fun _ _ h =>
    L.σ_hexagon a b c d e f g p q h (x.cell _ _ h) (y.cell _ _ h) (z.cell _ _ h)
  σ_σ a b x y := point_hom_ext fun _ _ h => L.σ_σ a b h (x.cell _ _ h) (y.cell _ _ h)
  α_υ hE a b c x y := point_hom_ext fun _ _ h => L.α_υ hE a b c h (x.cell _ _ h) (y.cell _ _ h)

end ComparisonTheorems.TCPresentation.Points
