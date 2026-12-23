import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.LevelString

/-!
# The category of points of a collage

A point of a collage is a cell for every pair `i ≤ j`, with invertible comparisons for composites
and units: a pseudofunctor from the preorder of the indices that is the identity on these.  The
points of a collage and their morphisms form a category, and they are restricted strictly along
monotone maps.

## Main definitions

* `ComparisonTheorems.TCPresentation.PointHom`: the morphisms of points.
* `ComparisonTheorems.TCPresentation.restrictPoints`: the restriction of points along a monotone map.
* `ComparisonTheorems.TCPresentation.cellFunctor`: the cell of a point at a pair of indices.
-/

universe w

open CategoryTheory Canon

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [Field k] {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R]
  {B : Collage k P}

/-- A morphism of points of a collage: a morphism of cells for every pair of indices, compatible
with the comparisons for composites and units. -/
@[ext]
structure PointHom (e e' : CollagePoint B) where
  /-- The morphism of cells. -/
  app (i j : P) (h : i ≤ j) : e.cell i j h ⟶ e'.cell i j h
  /-- It commutes with the comparisons for composites. -/
  comp_comm {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    (e.compIso h h').hom ≫ app i l (h.trans h') =
      B.mulHom h h' (app i j h) (app j l h') ≫ (e'.compIso h h').hom
  /-- It commutes with the comparisons for units. -/
  unit_comm (i : P) : (e.unitIso i).hom ≫ app i i le_rfl = (e'.unitIso i).hom

/-- The points of a collage form a category. -/
instance : Category (CollagePoint B) where
  Hom := PointHom
  id e := ⟨fun _ _ _ => 𝟙 _, fun h h' => by simp, fun _ => Category.comp_id _⟩
  comp u v := ⟨fun i j h => u.app i j h ≫ v.app i j h, fun h h' => by
    rw [← Category.assoc, u.comp_comm, Category.assoc, v.comp_comm, ← Category.assoc,
      B.mulHom_comp], fun i => by rw [← Category.assoc, u.unit_comm, v.unit_comm]⟩
  id_comp _ := PointHom.ext (funext fun _ => funext fun _ => funext fun _ => Category.id_comp _)
  comp_id _ := PointHom.ext (funext fun _ => funext fun _ => funext fun _ => Category.comp_id _)
  assoc _ _ _ := PointHom.ext (funext fun _ => funext fun _ => funext fun _ => Category.assoc _ _ _)

/-- Morphisms of points with the same cells are equal. -/
@[ext]
theorem point_hom_ext {e e' : CollagePoint B} {u v : e ⟶ e'}
    (h : ∀ (i j : P) (h : i ≤ j), u.app i j h = v.app i j h) : u = v :=
  PointHom.ext (funext fun i => funext fun j => funext fun l => h i j l)

/-- The identity of a point has the identities as its cells. -/
@[simp]
theorem id_cellApp (e : CollagePoint B) (i j : P) (h : i ≤ j) :
    PointHom.app (𝟙 e) i j h = 𝟙 (e.cell i j h) :=
  rfl

/-- The cells of a composite of morphisms of points are the composites of the cells. -/
@[simp, reassoc]
theorem comp_cellApp {e e' e'' : CollagePoint B} (u : e ⟶ e') (v : e' ⟶ e'') (i j : P)
    (h : i ≤ j) : (u ≫ v).app i j h = u.app i j h ≫ v.app i j h :=
  rfl

/-- Invertible morphisms of cells that form a morphism of points form an invertible one. -/
def pointIso {e e' : CollagePoint B} (u : ∀ (i j : P) (h : i ≤ j), e.cell i j h ≅ e'.cell i j h)
    (comp_comm : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l),
      (e.compIso h h').hom ≫ (u i l (h.trans h')).hom =
        B.mulHom h h' (u i j h).hom (u j l h').hom ≫ (e'.compIso h h').hom)
    (unit_comm : ∀ i, (e.unitIso i).hom ≫ (u i i le_rfl).hom = (e'.unitIso i).hom) : e ≅ e' where
  hom := ⟨fun i j h => (u i j h).hom, comp_comm, unit_comm⟩
  inv := ⟨fun i j h => (u i j h).inv, fun {i j l} h h' => by
      rw [Iso.comp_inv_eq, Category.assoc, comp_comm, ← Category.assoc, B.mulHom_comp]
      simp, fun i => by rw [Iso.comp_inv_eq, unit_comm]⟩
  hom_inv_id := point_hom_ext fun i j h => (u i j h).hom_inv_id
  inv_hom_id := point_hom_ext fun i j h => (u i j h).inv_hom_id

variable (B) in
/-- The cell of a point at a pair of indices. -/
@[simps]
def cellFunctor (i j : P) (h : i ≤ j) : CollagePoint B ⥤ B.Cell i j h where
  obj e := e.cell i j h
  map u := u.app i j h

variable (B) in
/-- The restriction of points along a monotone map. -/
@[simps]
def restrictPoints (f : Q →o P) : CollagePoint B ⥤ CollagePoint (B.restrict f) where
  obj e := e.restrict f
  map u := ⟨fun i j h => u.app (f i) (f j) (f.monotone h),
    fun h h' => u.comp_comm (f.monotone h) (f.monotone h'), fun i => u.unit_comm (f i)⟩

end ComparisonTheorems.TCPresentation
