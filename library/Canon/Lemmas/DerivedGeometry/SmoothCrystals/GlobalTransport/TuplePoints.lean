import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.KFlatPullback
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Multilinear.Elementary
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.GlobalTransport.TupleTransport

/-!
# The crystal of a tuple of D-modules at points of its scheme

A point of a tuple of D-modules is a scheme with a map to the scheme of the tuple, and a map of
points is a map of tuples with a map of schemes that is compatible up to an infinitesimally close
one. Inverse images, glued by transport, make the inverse image of the tuple a functor of the
point to tuples of K-flat complexes of quasi-coherent sheaves.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.CrystalPoint P Q`: the category of points.
* `DerivedGeometry.SmoothCrystals.crystalTuples`: the functor.
* `toPoint_crystalMap`: its maps are transports along the units of inverse image.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite InfinityCat
open AlgebraicGeometry.Scheme (ComplexMultilinearMap KFlatTuple)

namespace DerivedGeometry.SmoothCrystals

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [CommRing k]

/-- A tuple of complexes of D-modules with a map to its scheme from a scheme with property `Q`. -/
structure CrystalPoint (P Q : ObjectProperty (Over (Spec (CommRingCat.of k)))) : Type (u + 1) where
  /-- The tuple. -/
  tuple : DModuleTuple P
  /-- The source of the point. -/
  source : Q.FullSubcategory
  /-- The point. -/
  point : source.obj ⟶ tuple.base.obj

namespace CrystalPoint

variable {P Q : ObjectProperty (Over (Spec (CommRingCat.of k)))}

/-- A map of points: the two composites are infinitesimally close. -/
@[ext]
structure Hom (z w : CrystalPoint P Q) where
  /-- The map of tuples. -/
  tuple : z.tuple ⟶ w.tuple
  /-- The map of sources. -/
  source : w.source.obj ⟶ z.source.obj
  close : InfinitesimallyClose (source ≫ z.point).left (w.point ≫ tuple.1.base).left

/-- The composite of maps of points. -/
theorem Hom.close_comp {z w v : CrystalPoint P Q} (F : Hom z w) (G : Hom w v) :
    InfinitesimallyClose ((G.source ≫ F.source) ≫ z.point).left
      (v.point ≫ (F.tuple ≫ G.tuple).1.base).left :=
  (F.close.comp_left G.source.left).trans (G.close.comp_right F.tuple.1.base.left)

/-- The identity of a point. -/
def Hom.id (z : CrystalPoint P Q) : Hom z z :=
  ⟨𝟙 z.tuple, 𝟙 z.source.obj, InfinitesimallyClose.refl _⟩

/-- The composite of maps of points. -/
def Hom.comp {z w v : CrystalPoint P Q} (F : Hom z w) (G : Hom w v) : Hom z v :=
  ⟨F.tuple ≫ G.tuple, G.source ≫ F.source, F.close_comp G⟩

section Laws

variable {z w v x : CrystalPoint P Q} (F : Hom z w) (G : Hom w v) (H : Hom v x)

/-- The map of tuples of a composite. -/
private theorem Hom.tuple_comp : (F.comp G).tuple = F.tuple ≫ G.tuple := rfl

/-- The map of sources of a composite. -/
private theorem Hom.source_comp : (F.comp G).source = G.source ≫ F.source := rfl

/-- Composition with the identity on the left. -/
private theorem Hom.id_comp : (Hom.id z).comp F = F :=
  Hom.ext (Category.id_comp F.tuple) (Category.comp_id F.source)

/-- Composition with the identity on the right. -/
private theorem Hom.comp_id : F.comp (Hom.id w) = F :=
  Hom.ext (Category.comp_id F.tuple) (Category.id_comp F.source)

/-- Composition is associative. -/
private theorem Hom.assoc : (F.comp G).comp H = F.comp (G.comp H) :=
  Hom.ext (by simp only [Hom.tuple_comp, Category.assoc])
    (by simp only [Hom.source_comp, Category.assoc])

end Laws

instance : Category.{u} (CrystalPoint P Q) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp := Hom.id_comp
  comp_id := Hom.comp_id
  assoc := Hom.assoc

/-- The tuple of an identity. -/
theorem id_tuple (z : CrystalPoint P Q) : Hom.tuple (z := z) (w := z) (𝟙 z) = 𝟙 z.tuple := rfl

/-- The tuple of a composite. -/
theorem comp_tuple {z w v : CrystalPoint P Q} (F : z ⟶ w) (G : w ⟶ v) :
    Hom.tuple (F ≫ G) = Hom.tuple F ≫ Hom.tuple G := rfl

variable (P Q) in
/-- The tuple of a point. -/
@[simps]
def toTuple : CrystalPoint P Q ⥤ DModuleTuple P where
  obj := CrystalPoint.tuple
  map := Hom.tuple
  map_id := id_tuple
  map_comp := comp_tuple

variable (P Q) in
/-- The source and the length of a point. -/
def toBase : CrystalPoint P Q ⥤ Q.FullSubcategoryᵒᵖ × FinPtd.{u + 1} where
  obj z := (op z.source, FinPtd.of z.tuple.arity)
  map F := (Quiver.Hom.op (ObjectProperty.homMk F.source), F.tuple.1.index)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inverse image of a complex of D-modules along a map of schemes, as a complex of sheaves of
modules. -/
@[reducible] def pulledBack {X Y : Over (Spec (CommRingCat.of k))} (p : Y ⟶ X)
    (K : (isKFlatDModuleComplex X).FullSubcategory) : CochainComplex Y.left.Modules ℤ :=
  ((Scheme.Modules.pullback p.left).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    ((forgetActionComplex X).obj K.obj)

variable (z : CrystalPoint P Q)

/-- The inverse images of the complexes of a tuple along a point, on all schemes over `k`. -/
abbrev crystalTop : KFlatTuple (⊤ : ObjectProperty (Over (Spec (CommRingCat.of k)))) :=
  ⟨⟨z.source.obj, trivial⟩, z.tuple.arity, fun i => ⟨pulledBack z.point (z.tuple.complex i),
      Scheme.isKFlatQuasicoherent_pullback z.point.left (z.tuple.complex i).property⟩⟩

/-- The units of inverse image. -/
def toPoint : underlyingTuple z.tuple ⟶ crystalTop z where
  base := z.point
  index := some
  map j :=
    letI := KFlatTuple.uniqueFiber j
    ComplexMultilinearMap.toPullback z.point.left
      fun i : {i : Fin z.tuple.arity // some i = some j} =>
        (forgetActionComplex z.tuple.base.obj).obj (z.tuple.complex i.1).obj

/-- The units of inverse image are universal. -/
theorem isUniversal_toPoint (j : Fin z.tuple.arity) : ((toPoint z).map j).IsUniversal :=
  letI := KFlatTuple.uniqueFiber j
  ComplexMultilinearMap.isUniversal_toPullback z.point.left
    fun i : {i : Fin z.tuple.arity // some i = some j} =>
      (forgetActionComplex z.tuple.base.obj).obj (z.tuple.complex i.1).obj

variable {z} {C : KFlatTuple (⊤ : ObjectProperty (Over (Spec (CommRingCat.of k))))}

/-- Maps out of a tuple over a point factor uniquely through the units. -/
theorem existsUnique_toPoint_comp (Ψ : underlyingTuple z.tuple ⟶ C)
    (φ : C.base.obj ⟶ z.source.obj) (hb : Ψ.base = φ ≫ z.point) :
    ∃! Φ : crystalTop z ⟶ C, Φ.base = φ ∧ toPoint z ≫ Φ = Ψ := by
  let p := KFlatTuple.proj.{u} (P := (⊤ : ObjectProperty (Over (Spec (CommRingCat.of k)))))
  have hu := KFlatTuple.isStronglyCocartesian_of_isUniversal (toPoint z) (isUniversal_toPoint z)
  let g : p.obj (crystalTop z) ⟶ p.obj C :=
    (Quiver.Hom.op (ObjectProperty.homMk φ), (Ψ.index : Fin z.tuple.arity → _))
  have e : p.map (toPoint z) ≫ g = p.map Ψ :=
    Prod.ext (Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ hb.symm)) rfl
  have : p.IsHomLift (p.map (toPoint z) ≫ g) Ψ := e ▸ IsHomLift.map p Ψ
  obtain ⟨Φ, ⟨hΦ, hfac⟩, huniq⟩ := hu.universal_property' g Ψ
  have hg := IsHomLift.eq_of_isHomLift p g Φ
  refine ⟨Φ, ⟨(congrArg (fun t : _ × _ => t.1.unop.hom) hg).symm, hfac⟩, ?_⟩
  rintro Φ' ⟨hb', h⟩
  have hg' : p.map Φ' = g := Prod.ext (Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ hb'))
    (congrArg KFlatTuple.Hom.index h)
  exact huniq Φ' ⟨hg' ▸ IsHomLift.map p Φ', h⟩

/-- Maps out of the inverse images are determined by their composites with the units. -/
theorem hom_ext {Φ Φ' : crystalTop z ⟶ C} (hb : Φ.base = Φ'.base)
    (h : toPoint z ≫ Φ = toPoint z ≫ Φ') : Φ = Φ' :=
  (existsUnique_toPoint_comp (toPoint z ≫ Φ') Φ'.base rfl).unique ⟨hb, h⟩ ⟨rfl, rfl⟩

variable [∀ X : P.FullSubcategory, Smooth X.obj.hom]
  [∀ X : P.FullSubcategory, IsSeparated X.obj.hom] {w v : CrystalPoint P Q}

/-- The units followed by a map of tuples, transported to the composite with the first point. -/
def transportedUnit (F : z ⟶ w) : underlyingTuple z.tuple ⟶ crystalTop w :=
  transportHom (underlyingHom F.tuple ≫ toPoint w) (F.source ≫ z.point) F.close

/-- The map of inverse images of a map of points. -/
def crystalMap (F : z ⟶ w) : crystalTop z ⟶ crystalTop w :=
  (existsUnique_toPoint_comp (transportedUnit F) F.source rfl).exists.choose

/-- The map of inverse images lies over the map of sources. -/
theorem crystalMap_base (F : z ⟶ w) : (crystalMap F).base = F.source :=
  (existsUnique_toPoint_comp (transportedUnit F) F.source rfl).exists.choose_spec.1

/-- The characterisation of the map of inverse images. -/
theorem toPoint_crystalMap (F : z ⟶ w) : toPoint z ≫ crystalMap F = transportedUnit F :=
  (existsUnique_toPoint_comp (transportedUnit F) F.source rfl).exists.choose_spec.2

/-- The positions of the map of inverse images are those of the map of tuples. -/
theorem crystalMap_index (F : z ⟶ w) : (crystalMap F).index = F.tuple.1.index := by
  refine (congrArg KFlatTuple.Hom.index (toPoint_crystalMap F)).trans ?_
  exact funext fun i => Option.bind_fun_some _

/-- The identity of a point gives the identity. -/
theorem crystalMap_id (z : CrystalPoint P Q) : crystalMap (𝟙 z) = 𝟙 (crystalTop z) := by
  refine hom_ext (crystalMap_base _) ?_
  rw [toPoint_crystalMap, Category.comp_id, transportedUnit]
  have e : underlyingHom (𝟙 z : z ⟶ z).tuple ≫ toPoint z = toPoint z :=
    Category.id_comp (toPoint z)
  refine (transportHom_self _ ?_ _).trans e
  exact (Category.id_comp z.point).trans (congrArg KFlatTuple.Hom.base e).symm

/-- Composites of maps of points give composites. -/
theorem crystalMap_comp [Algebra ℚ k] (F : z ⟶ w) (G : w ⟶ v) :
    crystalMap (F ≫ G) = crystalMap F ≫ crystalMap G := by
  refine hom_ext ?_ ?_
  · exact (crystalMap_base (F ≫ G)).trans
      (congrArg₂ (· ≫ ·) (crystalMap_base G) (crystalMap_base F)).symm
  rw [toPoint_crystalMap, ← Category.assoc, toPoint_crystalMap]
  have hb := crystalMap_base G
  have e : underlyingHom F.tuple ≫ toPoint w ≫ crystalMap G =
      underlyingHom F.tuple ≫ transportedUnit G := by rw [toPoint_crystalMap]
  rw [transportedUnit, transportedUnit, transportHom_comp]
  simp only [Category.assoc, e, transportedUnit, comp_transportHom, transportHom_transportHom]
  exact transportHom_congr
    (Category.assoc (underlyingHom F.tuple) (underlyingHom G.tuple) (toPoint v))
    (show (G.source ≫ F.source) ≫ z.point = (crystalMap G).base ≫ F.source ≫ z.point by
      rw [hb]; exact Category.assoc _ _ _)
    ((F.close.comp_left G.source.left).trans (G.close.comp_right F.tuple.1.base.left))

variable [Algebra ℚ k]

variable (P Q) in
/-- The inverse image of a tuple of D-modules, as a functor of its points. -/
def crystalTuples : CrystalPoint P Q ⥤ KFlatTuple Q where
  obj z := ⟨z.source, z.tuple.arity, (crystalTop z).complex⟩
  map F := ⟨(crystalMap F).base, (crystalMap F).index, (crystalMap F).map⟩
  map_id z := congrArg (fun Φ : crystalTop z ⟶ crystalTop z =>
    (⟨Φ.base, Φ.index, Φ.map⟩ :
      (⟨z.source, z.tuple.arity, (crystalTop z).complex⟩ : KFlatTuple Q) ⟶
        ⟨z.source, z.tuple.arity, (crystalTop z).complex⟩)) (crystalMap_id z)
  map_comp {z _ v} F G := congrArg (fun Φ : crystalTop z ⟶ crystalTop v =>
    (⟨Φ.base, Φ.index, Φ.map⟩ :
      (⟨z.source, z.tuple.arity, (crystalTop z).complex⟩ : KFlatTuple Q) ⟶
        ⟨v.source, v.tuple.arity, (crystalTop v).complex⟩)) (crystalMap_comp F G)

/-- The inverse images lie over the sources. -/
theorem crystalTuples_proj : crystalTuples P Q ⋙ KFlatTuple.proj = toBase P Q :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ F => by
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    exact Prod.ext (congrArg (fun b => Quiver.Hom.op (ObjectProperty.homMk b)) (crystalMap_base F))
      (crystalMap_index F)

end CrystalPoint

end DerivedGeometry.SmoothCrystals
