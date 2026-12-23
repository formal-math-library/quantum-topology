import Canon.Lemmas.DerivedGeometry.SmoothCrystals.GlobalTransport.Cocartesian
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImageTensor.Lifts
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.QCohComparison.CocartesianEdges

/-!
# The modules of the crystals at affine points

An affine point of a tuple of D-modules is a point of its scheme in an algebra, a map of affine
points being a map of points over a map of algebras.  The crystals at them, by global sections and
semifree replacement, give a family of modules over the resolved algebras and the positions, in
which coCartesian maps of tuples give coCartesian edges.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.IndexedCrystalPoint P S`, with `functorMk` and `crystal`;
* `DerivedGeometry.SmoothCrystals.AffineCrystalPoint P`: the case of spectra of algebras;
* `DerivedGeometry.SmoothCrystals.AffineCrystalPoint.family`, with `family_proj`;
* `DerivedGeometry.SmoothCrystals.AffineCrystalPoint.isCoCartesianEdge_family`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat SSet
open AlgebraicGeometry.Scheme (KFlatTuple)

noncomputable section

namespace DerivedGeometry.SmoothCrystals

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section

variable {k : Type u} [CommRing k] {P Q : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  {T : Type (u + 1)} [Category.{u} T]

/-- A tuple of D-modules with a point of its scheme in the source of an index. -/
structure IndexedCrystalPoint (P : ObjectProperty (Over (Spec (CommRingCat.of k))))
    (S : T ⥤ Q.FullSubcategoryᵒᵖ) : Type (u + 1) where
  /-- The tuple. -/
  tuple : DModuleTuple P
  /-- The index. -/
  index : T
  /-- The point. -/
  point : (S.obj index).unop.obj ⟶ tuple.base.obj

namespace IndexedCrystalPoint

variable {S : T ⥤ Q.FullSubcategoryᵒᵖ}

/-- The point with its source. -/
abbrev toPointObj (z : IndexedCrystalPoint P S) : CrystalPoint P Q :=
  ⟨z.tuple, (S.obj z.index).unop, z.point⟩

/-- A map of indexed points: a map of points over a map of indices. -/
@[ext]
structure Hom (z w : IndexedCrystalPoint P S) where
  /-- The map of points. -/
  point : toPointObj z ⟶ toPointObj w
  /-- The map of indices. -/
  index : z.index ⟶ w.index
  source_eq : point.source = (S.map index).unop.hom

instance : Category.{u} (IndexedCrystalPoint P S) where
  Hom := Hom
  id z := ⟨𝟙 (toPointObj z), 𝟙 z.index,
    ((congrArg (fun t => t.unop.hom) (S.map_id z.index)) :).symm⟩
  comp F G := ⟨F.point ≫ G.point, F.index ≫ G.index,
    (congrArg₂ (· ≫ ·) G.source_eq F.source_eq).trans
      ((congrArg (fun t => t.unop.hom) (S.map_comp F.index G.index)) :).symm⟩
  id_comp F := Hom.ext (Category.id_comp F.point) (Category.id_comp F.index)
  comp_id F := Hom.ext (Category.comp_id F.point) (Category.comp_id F.index)
  assoc F G H := Hom.ext (Category.assoc F.point G.point H.point) (Category.assoc _ _ _)

variable (P S)

/-- An indexed point as a point with its source. -/
def toCrystalPoint : IndexedCrystalPoint P S ⥤ CrystalPoint P Q where
  obj := toPointObj
  map θ := θ.point
  map_id _ := rfl
  map_comp _ _ := rfl

variable {P S} in
/-- Maps of indexed points are given by their maps of tuples and of indices. -/
theorem hom_ext {z w : IndexedCrystalPoint P S} {F G : z ⟶ w} (ht : F.point.tuple = G.point.tuple)
    (hi : F.index = G.index) : F = G :=
  Hom.ext (CrystalPoint.Hom.ext ht
    (F.source_eq.trans ((congrArg (fun φ => (S.map φ).unop.hom) hi).trans G.source_eq.symm))) hi

section

variable {P S} {J : Type*} [Category J] (L : J ⥤ DModuleTuple P) (R : J ⥤ T)
  (p : ∀ j, (S.obj (R.obj j)).unop.obj ⟶ (L.obj j).base.obj)
  (hp : ∀ {i j} (g : i ⟶ j), InfinitesimallyClose ((S.map (R.map g)).unop.hom ≫ p i).left
    (p j ≫ (L.map g).1.base).left)

/-- The indexed point at an object of the source. -/
def functorObj (j : J) : IndexedCrystalPoint P S := ⟨L.obj j, R.obj j, p j⟩

/-- The map of indexed points at a map of the source. -/
def functorMap {i j : J} (g : i ⟶ j) : functorObj L R p i ⟶ functorObj L R p j :=
  ⟨⟨L.map g, (S.map (R.map g)).unop.hom, hp g⟩, R.map g, rfl⟩

-- the tuples are compared as objects, so that no composite of maps of tuples is unfolded
/-- The map at an identity. -/
theorem functorMap_id (j : J) : functorMap L R p hp (𝟙 j) = 𝟙 (functorObj L R p j) :=
  hom_ext ((L.map_id j).trans (eq_of_heq (congr_arg_heq (fun X : DModuleTuple P => 𝟙 X)
    (rfl : L.obj j = (functorObj L R p j).tuple)))) (R.map_id j)

/-- The map at a composite. -/
theorem functorMap_comp {i j l : J} (g : i ⟶ j) (h : j ⟶ l) :
    functorMap L R p hp (g ≫ h) = functorMap L R p hp g ≫ functorMap L R p hp h :=
  hom_ext ((L.map_comp g h).trans (eq_of_heq (heq_comp
    (rfl : L.obj i = (functorObj L R p i).tuple) (rfl : L.obj j = (functorObj L R p j).tuple)
    (rfl : L.obj l = (functorObj L R p l).tuple) (HEq.refl (L.map g)) (HEq.refl (L.map h)))))
    (R.map_comp g h)

/-- A functor to indexed points, from its tuples, indices and points. -/
def functorMk : J ⥤ IndexedCrystalPoint P S where
  obj := functorObj L R p
  map := functorMap L R p hp
  map_id := functorMap_id L R p hp
  map_comp := functorMap_comp L R p hp

/-- The map of tuples of the functor is that of the functor to tuples. -/
theorem functorMk_map_tuple {i j : J} (g : i ⟶ j) :
    ((functorMk L R p hp).map g).point.tuple = L.map g :=
  rfl

/-- The map of indices of the functor is that of the functor to indices. -/
theorem functorMk_map_index {i j : J} (g : i ⟶ j) :
    ((functorMk L R p hp).map g).index = R.map g :=
  rfl

end

/-- The index and the length of an indexed point. -/
def base : IndexedCrystalPoint P S ⥤ T × FinPtd.{u + 1} where
  obj z := (z.index, FinPtd.of z.tuple.arity)
  map θ := (θ.index, θ.point.tuple.1.index)
  map_id _ := rfl
  map_comp _ _ := rfl

variable [∀ X : P.FullSubcategory, Smooth X.obj.hom]
  [∀ X : P.FullSubcategory, IsSeparated X.obj.hom] [Algebra ℚ k]

/-- The crystal at an indexed point. -/
abbrev crystal : IndexedCrystalPoint P S ⥤ KFlatTuple Q :=
  toCrystalPoint P S ⋙ CrystalPoint.crystalTuples P Q

/-- The crystals lie over the sources and the positions. -/
theorem crystal_proj :
    crystal P S ⋙ KFlatTuple.proj = base P S ⋙ S.prod (𝟭 FinPtd.{u + 1}) :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ θ => heq_of_eq
    (((Functor.congr_hom (CrystalPoint.crystalTuples_proj (P := P) (Q := Q))
      ((toCrystalPoint P S).map θ)).trans ((Category.id_comp _).trans (Category.comp_id _))).trans
      (Prod.ext (congrArg (fun b => Quiver.Hom.op (ObjectProperty.homMk b)) θ.source_eq) rfl))

end IndexedCrystalPoint

/-- Tuples of D-modules with points of their schemes in algebras. -/
abbrev AffineCrystalPoint (P : ObjectProperty (Over (Spec (CommRingCat.of k)))) : Type (u + 1) :=
  IndexedCrystalPoint P (affineSchemes k)

end

namespace AffineCrystalPoint

variable {k : Type u} [Field k] [CharZero k]
  (P : ObjectProperty (Over (Spec (CommRingCat.of k))))
  [∀ X : P.FullSubcategory, Smooth X.obj.hom] [∀ X : P.FullSubcategory, IsSeparated X.obj.hom]

/-- **The modules of the crystals at affine points.** -/
def family : nerve (AffineCrystalPoint P) ⟶ moduleFamily k :=
  affineFamily (IndexedCrystalPoint.crystal P (affineSchemes k))
    (IndexedCrystalPoint.base P (affineSchemes k)) (IndexedCrystalPoint.crystal_proj P _)

/-- The family lies over the resolved algebras and the positions. -/
theorem family_proj :
    family P ≫ moduleFamilyProj k =
      nerveMap (IndexedCrystalPoint.base P (affineSchemes k)) ≫ (affinePairs k).hom ≫
        resolvedPoints k ▷ NFin.{u + 1} :=
  affineFamily_proj _ _ _

variable {P}

/-- **A coCartesian map of tuples of D-modules gives a coCartesian edge**, along any map of
points. -/
theorem isCoCartesianEdge_family {z w : AffineCrystalPoint P} (θ : z ⟶ w)
    (hθ : (DModuleTuple.proj.{u} (P := P)).IsStronglyCocartesian
      ((DModuleTuple.proj.{u} (P := P)).map θ.point.tuple) θ.point.tuple) :
    IsCoCartesianEdge (moduleFamilyProj k)
      ((family P).app (op ⦋1⦌) (ComposableArrows.mk₁ θ)) := by
  have hF := DModuleTuple.isStronglyCocartesian_forget (P := P)
    (fun X hX => (inferInstance : Smooth (⟨X, hX⟩ : P.FullSubcategory).obj.hom)) θ.point.tuple
  exact @isCoCartesianEdge_affineFamily_of_isStronglyCocartesian _ _ _ _ _
    (IndexedCrystalPoint.crystal P (affineSchemes k)) (IndexedCrystalPoint.base P (affineSchemes k))
    (IndexedCrystalPoint.crystal_proj P _) _ _ θ
    (CrystalPoint.isStronglyCocartesian_crystalTuples_map
      ((IndexedCrystalPoint.toCrystalPoint P (affineSchemes k)).map θ) hF)

end AffineCrystalPoint

end DerivedGeometry.SmoothCrystals

end
