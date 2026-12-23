import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.LabelHom

/-!
# Families of bisimplicial Segal spaces

A functor from a category of shapes to bisimplicial spaces which are Segal in both directions has
a homotopy bicategory at each shape and pseudofunctors along the maps of shapes.  Between named
objects these give functors of the categories of 1-morphisms, which compose as the maps of shapes
do and commute with composition.

In the exchange of handles of a higher-dimensional bordism category the shapes are the chains of
objects in one direction, and the two simplicial directions are the two last ones.

## Main definitions and results

* `CobordismGeneral.Exchange.IsSegalFamily`
* `CobordismGeneral.Exchange.ShapeBicat`, `shapeMap`: the bicategories and pseudofunctors.
* `CobordismGeneral.Exchange.imageHom`, `imageHomComp`, `imageHomCompNat`, `imageHomId`,
  `imageHomOfId`
* `CobordismGeneral.Exchange.labelFamily`: the labels of a target in two directions form such a
  family, with the pseudofunctors and functors `labelMap`, `labelHom` of its dualisable part.
-/

universe w v u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Exchange

variable {K : Type u} [Category.{v} K] {Y : K ⥤ SimplicialObject (SimplicialObject SSet.{w})}

/-- Every value of the family is a Segal space in both directions. -/
structure IsSegalFamily (Y : K ⥤ SimplicialObject (SimplicialObject SSet.{w})) : Prop where
  /-- The rows are Segal spaces. -/
  row : ∀ k a, IsSegalSpace ((Y.obj k).obj a)
  /-- The columns are Segal spaces. -/
  column : ∀ k b, IsSegalSpace (Y.obj k ⋙ (evaluation _ _).obj b)

variable (hY : IsSegalFamily Y)

include hY in
/-- The pinned value at a shape is marked. -/
theorem isMarked_shape (k : K) : IsMarked (pinnedMark (Y.obj k)) :=
  isMarked_pinned (hY.row k) (hY.column k)

/-- The homotopy bicategory of the value at a shape. -/
abbrev ShapeBicat (k : K) : Type w :=
  MarkedBicat (isMarked_shape hY k)

/-- The map of marked spaces of a map of shapes. -/
def shapeMarkMap {k k' : K} (g : k ⟶ k') :
    MarkMap (isMarked_shape hY k) (isMarked_shape hY k') :=
  pinnedMarkMap (Y.map g) (hY.row k) (hY.column k) (hY.row k') (hY.column k')

/-- The pseudofunctor of a map of shapes. -/
def shapeMap {k k' : K} (g : k ⟶ k') : Pseudofunctor (ShapeBicat hY k) (ShapeBicat hY k') :=
  (shapeMarkMap hY g).pseudofunctor

/-- If two maps of shapes exhibit the values as levelwise pairs, they are together an equivalence
on the 1-morphisms between two objects. -/
theorem isEquivalence_mapFunctor_shapes {k k₁ k₂ : K} (g₁ : k ⟶ k₁) (g₂ : k ⟶ k₂)
    (hg : ∀ a b, IsWeakEquivalence (lift (((Y.map g₁).app a).app b) (((Y.map g₂).app a).app b)))
    (x y : ShapeBicat hY k) :
    (((shapeMap hY g₁).pairing (shapeMap hY g₂)).mapFunctor x y).IsEquivalence :=
  isEquivalence_pairFunctor (Y.map g₁) (Y.map g₂) (hY.row k) (hY.column k) (hY.row k₁)
    (hY.column k₁) (hY.row k₂) (hY.column k₂) hg x y

/-- The functor of a map of shapes between named images of the objects. -/
def imageHom {k k' : K} (g : k ⟶ k') {x y : ShapeBicat hY k} {a b : ShapeBicat hY k'}
    (hx : (shapeMap hY g).obj x = a) (hy : (shapeMap hY g).obj y = b) : (x ⟶ y) ⥤ (a ⟶ b) := by
  subst hx hy
  exact (shapeMap hY g).mapFunctor x y

/-- The images of objects compose as the maps of shapes do. -/
theorem shapeMap_obj_comp {k k' k'' : K} {g : k ⟶ k'} {g' : k' ⟶ k''} {h : k ⟶ k''}
    (e : g ≫ g' = h) (x : ShapeBicat hY k) :
    (shapeMap hY h).obj x = (shapeMap hY g').obj ((shapeMap hY g).obj x) := by
  subst e
  refine congrArg MarkedBicat.mk ?_
  change mapPoint (Y.map (g ≫ g')) x.mark = _
  rw [Y.map_comp]
  rfl

/-- The identity of a shape fixes the objects. -/
theorem shapeMap_obj_id {k : K} (x : ShapeBicat hY k) : (shapeMap hY (𝟙 k)).obj x = x := by
  refine congrArg MarkedBicat.mk ?_
  change mapPoint (Y.map (𝟙 k)) x.mark = x.mark
  rw [Y.map_id]
  rfl

/-- The arrow of a cell between 1-morphisms. -/
abbrev shapeArrow {k : K} {x y : ShapeBicat hY k} {f f' : x ⟶ y} (η : f ⟶ f') :
    HoArrow ((pinned (Y.obj k)).obj (op ⦋1⦌)) :=
  HoPoint.arrow (hZ := (isMarked_shape hY k).isPinned.segal 1)
    (η : MarkedArr.point f ⟶ MarkedArr.point f')

/-- The edge of an image is the image of the edge. -/
theorem edge_imageHom {k k' : K} (g : k ⟶ k') {x y : ShapeBicat hY k} {a b : ShapeBicat hY k'}
    (hx : (shapeMap hY g).obj x = a) (hy : (shapeMap hY g).obj y = b) (f : x ⟶ y) :
    ((imageHom hY g hx hy).obj f).edge = mapPoint (pinnedMap (Y.map g)) f.edge := by
  subst hx hy
  rfl

/-- The arrow of an image is the image of the arrow. -/
theorem shapeArrow_imageHom {k k' : K} (g : k ⟶ k') {x y : ShapeBicat hY k}
    {a b : ShapeBicat hY k'} (hx : (shapeMap hY g).obj x = a) (hy : (shapeMap hY g).obj y = b)
    {f f' : x ⟶ y} (η : f ⟶ f') : shapeArrow hY ((imageHom hY g hx hy).map η) =
      (shapeArrow hY η).map ((pinnedMap (Y.map g)).app (op ⦋1⦌)) := by
  subst hx hy
  exact IsPinned.arrow_mapCell (isMarked_shape hY k).isPinned (isMarked_shape hY k').isPinned
    (pinnedMap (Y.map g)) (hx := rfl) (hy := rfl) η

/-- Cells with equal arrows are equal. -/
theorem heq_of_shapeArrow_eq {k : K} {x y : ShapeBicat hY k} {A B A' B' : x ⟶ y}
    (s : A ⟶ B) (t : A' ⟶ B') (hA : A = A') (hB : B = B')
    (h : shapeArrow hY s = shapeArrow hY t) : HEq s t := by
  subst hA hB
  exact heq_of_eq (HoPoint.arrow_injective h)

/-- The functors of maps of shapes compose as the maps do. -/
def imageHomComp {k k' k'' : K} {g : k ⟶ k'} {g' : k' ⟶ k''} {h : k ⟶ k''}
    (e : g ≫ g' = h) {x y : ShapeBicat hY k} {a b : ShapeBicat hY k'}
    {c d : ShapeBicat hY k''} (hx : (shapeMap hY g).obj x = a) (hy : (shapeMap hY g).obj y = b)
    (ha : (shapeMap hY g').obj a = c) (hb : (shapeMap hY g').obj b = d)
    (hxc : (shapeMap hY h).obj x = c) (hyd : (shapeMap hY h).obj y = d) :
    imageHom hY g hx hy ⋙ imageHom hY g' ha hb ≅ imageHom hY h hxc hyd :=
  eqToIso <| by
    have em : pinnedMap (Y.map h) = pinnedMap (Y.map g) ≫ pinnedMap (Y.map g') := by
      rw [← e, Y.map_comp, Bridge.pinnedMap_comp]
    have hobj : ∀ f : x ⟶ y, ((imageHom hY g hx hy ⋙ imageHom hY g' ha hb).obj f) =
        (imageHom hY h hxc hyd).obj f := fun f => MarkedArr.ext' <| by
      rw [Functor.comp_obj, edge_imageHom, edge_imageHom, edge_imageHom, em]
      rfl
    refine Functor.hext hobj fun f f' η => heq_of_shapeArrow_eq hY _ _ (hobj f) (hobj f') ?_
    rw [Functor.comp_map, shapeArrow_imageHom, shapeArrow_imageHom, shapeArrow_imageHom, em,
      NatTrans.comp_app, ← HoArrow.map_map]

/-- The functor of a map of shapes commutes with composition of 1-morphisms. -/
def imageHomCompNat {k k' : K} (g : k ⟶ k') {x y z : ShapeBicat hY k}
    {a b c : ShapeBicat hY k'} (hx : (shapeMap hY g).obj x = a)
    (hy : (shapeMap hY g).obj y = b) (hz : (shapeMap hY g).obj z = c) :
    Bicategory.compFunctor x y z ⋙ imageHom hY g hx hz ≅
      (imageHom hY g hx hy).prod (imageHom hY g hy hz) ⋙ Bicategory.compFunctor a b c := by
  subst hx hy hz
  exact (shapeMap hY g).mapCompNatIso x y z

/-- The functor of a map of shapes on an identity. -/
def imageHomId {k k' : K} (g : k ⟶ k') {x : ShapeBicat hY k} {a : ShapeBicat hY k'}
    (hx : (shapeMap hY g).obj x = a) : (imageHom hY g hx hx).obj (𝟙 x) ≅ 𝟙 a := by
  subst hx
  exact (shapeMap hY g).mapId x

/-- Identities of shapes give identity functors. -/
def imageHomOfId {k : K} (x y : ShapeBicat hY k) (hx : (shapeMap hY (𝟙 k)).obj x = x)
    (hy : (shapeMap hY (𝟙 k)).obj y = y) : imageHom hY (𝟙 k) hx hy ≅ 𝟭 (x ⟶ y) :=
  eqToIso <| by
    have e : pinnedMap (Y.map (𝟙 k)) = 𝟙 _ := by
      rw [Y.map_id]
      exact pinnedMap_id _
    have hobj : ∀ f : x ⟶ y, (imageHom hY (𝟙 k) hx hy).obj f = f := fun f =>
      MarkedArr.ext' <| by
        rw [edge_imageHom, e]
        rfl
    refine Functor.hext hobj fun f f' η => heq_of_shapeArrow_eq hY _ _ (hobj f) (hobj f') ?_
    rw [shapeArrow_imageHom, e]
    exact HoPoint.map_id_arrow_eq _

section Labels

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2}

/-- The cells of a target in two directions, as a family over its labels. -/
def labelFamily (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2) :
    SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{w}) where
  obj m := (C.obj m).cells 1
  map g := cellsMap 1 (C.map g)
  map_id m := by rw [C.map_id]; rfl
  map_comp f g := by rw [C.map_comp]; rfl

/-- The labels of a complete target form a Segal family. -/
theorem isSegalFamily_labelFamily (hC : IsSymmetricMonoidalComplete C) :
    IsSegalFamily (labelFamily C) :=
  ⟨isSegalSpace_cells_row hC, isSegalSpace_cells_column hC⟩

/-- The pseudofunctor of a map of labels is that of the map of shapes. -/
theorem shapeMap_labelFamily (hC : IsSymmetricMonoidalComplete C) {m m' : SegalGamma}
    (g : m ⟶ m') : shapeMap (isSegalFamily_labelFamily hC) g = labelMap hC g :=
  rfl

/-- The functor of a map of labels between named images is that of the map of shapes. -/
theorem imageHom_labelFamily (hC : IsSymmetricMonoidalComplete C) {m m' : SegalGamma}
    (g : m ⟶ m') {x y : LabelBicat hC m} {a b : LabelBicat hC m'}
    (hx : (labelMap hC g).obj x = a) (hy : (labelMap hC g).obj y = b) :
    imageHom (isSegalFamily_labelFamily hC) g hx hy = labelHom hC g hx hy := by
  subst hx hy
  rfl

end Labels

end CobordismGeneral.Exchange
