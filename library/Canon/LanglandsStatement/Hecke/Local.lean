import Canon.DerivedGeometry.ClassicalStack
import Canon.LanglandsStatement.SatakeFunctor.ChainPoint
import Canon.Lemmas.ClassicalLanglands.TorsorPullIso

/-!
# The local Hecke stack

For a finite set `ι`, a point over an algebra `R` of the local Hecke stack of a group scheme `G` is
a tuple `x` of `R`-points of the curve, two `G`-torsors on the disc around `x` and an isomorphism
between their restrictions to the punctured disc.

## Main definitions

* `LanglandsStatement.tupleDisc`: the disc around a tuple, with some of its points punctured.
* `LanglandsStatement.LocalHeckePoint`: the category of points of the local Hecke stack.
* `LanglandsStatement.localHeckeStack`: the local Hecke stack as a prestack in groupoids.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite ClassicalLanglands

namespace LanglandsStatement

variable {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G] {ι : Type}
  [Finite ι]

/-- The disc around a tuple of points over an algebra, away from the graphs of the points with
labels in a set. -/
@[reducible] def tupleDisc {R : CommAlgCat.{u} k} (x : ι → (testScheme R ⟶ X)) (s : Set ι) :
    PuncturedDiscData X where
  algebra := R
  points := (Set.univ.toFinite.image x).toFinset
  punctured := (s.toFinite.image x).toFinset
  punctured_subset := by simp

/-- The discs of a tuple and of its inverse image along a map of algebras, with more punctures. -/
def tupleDiscHom {R R' : CommAlgCat.{u} k} {x : ι → (testScheme R ⟶ X)}
    {x' : ι → (testScheme R' ⟶ X)} (f : R ⟶ R') (h : ∀ i, x' i = testHom f ≫ x i) {s s' : Set ι}
    (hs : s ⊆ s') : tupleDisc x s ⟶ tupleDisc x' s' where
  map := f
  exists_eq q hq := by
    obtain ⟨i, -, rfl⟩ := (Set.Finite.mem_toFinset _).1 hq
    exact ⟨x i, by simp, (h i).symm⟩
  mem_punctured p hp := by
    obtain ⟨i, hi, rfl⟩ := (Set.Finite.mem_toFinset _).1 hp
    exact Or.inl ((Set.Finite.mem_toFinset _).2 ⟨i, hs hi, h i⟩)

variable [IsProper X.hom]

/-- The scheme of the disc around a tuple, away from some of its points. -/
abbrev tupleDiscScheme {R : CommAlgCat.{u} k} (x : ι → (testScheme R ⟶ X)) (s : Set ι) :
    Over (Spec (CommRingCat.of k)) :=
  testScheme (PuncturedDiscData.functionsFunctor.obj (tupleDisc x s))

/-- The map from the disc around the inverse image of a tuple to that around the tuple. -/
abbrev tupleDiscMap {R R' : CommAlgCat.{u} k} {x : ι → (testScheme R ⟶ X)}
    {x' : ι → (testScheme R' ⟶ X)} (f : R ⟶ R') (h : ∀ i, x' i = testHom f ≫ x i) (s : Set ι) :
    tupleDiscScheme x' s ⟶ tupleDiscScheme x s :=
  functionsTestHom X (tupleDiscHom f h subset_rfl)

/-- The inclusion of the punctured disc around a tuple in the disc. -/
abbrev tuplePuncture {R : CommAlgCat.{u} k} (x : ι → (testScheme R ⟶ X)) :
    tupleDiscScheme x Set.univ ⟶ tupleDiscScheme x ∅ :=
  functionsTestHom X (tupleDiscHom (𝟙 R)
    (fun i => by rw [PuncturedDiscData.testHom_id, Category.id_comp]) (Set.subset_univ ∅))

/-- The inclusions of the punctured discs commute with inverse images of tuples. -/
theorem tupleDiscMap_puncture {R R' : CommAlgCat.{u} k} {x : ι → (testScheme R ⟶ X)}
    {x' : ι → (testScheme R' ⟶ X)} (f : R ⟶ R') (h : ∀ i, x' i = testHom f ≫ x i) :
    tupleDiscMap f h Set.univ ≫ tuplePuncture x = tuplePuncture x' ≫ tupleDiscMap f h ∅ :=
  (ChainPoint.functionsTestHom_comp _ _ (tupleDiscHom f h (Set.subset_univ ∅))
    (Category.id_comp f)).trans
      (ChainPoint.functionsTestHom_comp _ _ _ (Category.comp_id f)).symm

theorem tupleDiscMap_id {R : CommAlgCat.{u} k} {x : ι → (testScheme R ⟶ X)}
    (h : ∀ i, x i = testHom (𝟙 R) ≫ x i) (s : Set ι) : tupleDiscMap (𝟙 R) h s = 𝟙 _ := by
  rw [tupleDiscMap, functionsTestHom,
    show tupleDiscHom (𝟙 R) h (subset_refl s) = 𝟙 _ from PuncturedDiscData.Hom.ext rfl,
    CategoryTheory.Functor.map_id, PuncturedDiscData.testHom_id]

theorem tupleDiscMap_comp {R R' R'' : CommAlgCat.{u} k} {x : ι → (testScheme R ⟶ X)}
    {x' : ι → (testScheme R' ⟶ X)} {x'' : ι → (testScheme R'' ⟶ X)} (f : R ⟶ R') (g : R' ⟶ R'')
    {e : R ⟶ R''} (he : f ≫ g = e) (h : ∀ i, x' i = testHom f ≫ x i)
    (h' : ∀ i, x'' i = testHom g ≫ x' i) (h'' : ∀ i, x'' i = testHom e ≫ x i) (s : Set ι) :
    tupleDiscMap g h' s ≫ tupleDiscMap f h s = tupleDiscMap e h'' s :=
  ChainPoint.functionsTestHom_comp _ _ _ he

variable (X G ι)

/-- An `R`-point of the local Hecke stack: an `ι`-tuple of `R`-points of `X`, two `G`-torsors on the
disc around it and an isomorphism of their restrictions to the punctured disc.

See more: gaitsgory-outline-gl2 p.28 -/
structure LocalHeckePoint : Type (u + 1) where
  /-- The algebra over which the point is defined. -/
  algebra : CommAlgCat.{u} k
  /-- The tuple of points of the curve. -/
  points : ι → (testScheme algebra ⟶ X)
  /-- The torsor before the modification. -/
  source : SchemeTorsor G (tupleDiscScheme points ∅)
  /-- The modified torsor. -/
  target : SchemeTorsor G (tupleDiscScheme points ∅)
  /-- The modification: an isomorphism on the punctured disc. -/
  modification : source.pullback (tuplePuncture points) ≅ target.pullback (tuplePuncture points)

namespace LocalHeckePoint

variable {X G ι}

set_option genInjectivity false in
/-- A morphism of points of the local Hecke stack over a map of algebras: the points correspond,
and there are cartesian maps of the two torsors along which the modification of the target is the
inverse image of that of the source. -/
structure Hom (A C : LocalHeckePoint X G ι) where
  /-- The map of algebras. -/
  map : A.algebra ⟶ C.algebra
  /-- The points of the target are the composed ones. -/
  points_eq : ∀ i, C.points i = testHom map ≫ A.points i
  /-- The map of the torsors before the modification. -/
  source : SchemeTorsor.MapOver (tupleDiscMap map points_eq ∅) C.source A.source
  /-- The map of the modified torsors. -/
  target : SchemeTorsor.MapOver (tupleDiscMap map points_eq ∅) C.target A.target
  /-- The maps are compatible with the modifications. -/
  modification_eq : C.modification = source.pullIso target (tupleDiscMap map points_eq Set.univ)
    (tupleDiscMap_puncture map points_eq) A.modification

/-- A morphism is determined by its three maps. -/
theorem Hom.ext {A C : LocalHeckePoint X G ι} {m n : Hom A C} (h : m.map = n.map)
    (hs : m.source.hom = n.source.hom) (ht : m.target.hom = n.target.hom) : m = n := by
  obtain ⟨f, pf, S, T, w⟩ := m
  obtain ⟨f', pf', S', T', w'⟩ := n
  obtain rfl : f = f' := h
  obtain rfl : S = S' := SchemeTorsor.MapOver.ext hs
  obtain rfl : T = T' := SchemeTorsor.MapOver.ext ht
  rfl

/-- Morphisms over one map of algebras with the same maps of torsors agree. -/
theorem Hom.mk_congr {A C : LocalHeckePoint X G ι} {f : A.algebra ⟶ C.algebra}
    {h h' : ∀ i, C.points i = testHom f ≫ A.points i}
    {S S' : SchemeTorsor.MapOver (tupleDiscMap f h ∅) C.source A.source}
    {T T' : SchemeTorsor.MapOver (tupleDiscMap f h ∅) C.target A.target} {w w'} (hS : S = S')
    (hT : T = T') : Hom.mk f h S T w = Hom.mk f h' S' T' w' := by
  subst hS hT
  rfl

/-- The identity morphism of a point. -/
def Hom.id (A : LocalHeckePoint X G ι) : Hom A A where
  map := 𝟙 A.algebra
  points_eq i := by rw [PuncturedDiscData.testHom_id, Category.id_comp]
  source := .idMap A.source (tupleDiscMap_id _ _)
  target := .idMap A.target (tupleDiscMap_id _ _)
  modification_eq := (SchemeTorsor.MapOver.pullIso_idMap _ (tupleDiscMap_id _ _) _ _).symm

/-- Composition of morphisms of points. -/
def Hom.comp {A C D : LocalHeckePoint X G ι} (m : Hom A C) (n : Hom C D) : Hom A D where
  map := m.map ≫ n.map
  points_eq i := by
    rw [n.points_eq, m.points_eq, PuncturedDiscData.testHom_comp, Category.assoc]
  source := n.source.compOver m.source (tupleDiscMap_comp _ _ rfl _ _ _ _)
  target := n.target.compOver m.target (tupleDiscMap_comp _ _ rfl _ _ _ _)
  modification_eq := by
    rw [n.modification_eq, m.modification_eq]
    exact (SchemeTorsor.MapOver.pullIso_compOver n.source n.target m.source m.target _ _ _
      (tupleDiscMap_comp _ _ rfl _ _ _ _) _ _ _ _).symm

instance category : Category.{u} (LocalHeckePoint X G ι) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.id_comp _) (Category.id_comp _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _).symm
    (Category.assoc _ _ _).symm

variable (X G ι)

/-- The algebra under a point of the local Hecke stack. -/
def toAlgebra : LocalHeckePoint X G ι ⥤ CommAlgCat.{u} k where
  obj A := A.algebra
  map m := m.map
  map_id _ := rfl
  map_comp _ _ := rfl

variable {X G ι}

/-- The point obtained by pushing a point forward along a map of algebras: the composed tuple,
the inverse images of the torsors and the restricted modification. -/
def push (A : LocalHeckePoint X G ι) {R : CommAlgCat.{u} k} (f : A.algebra ⟶ R) :
    LocalHeckePoint X G ι where
  algebra := R
  points i := testHom f ≫ A.points i
  source := A.source.pullback (tupleDiscMap f (fun _ => rfl) ∅)
  target := A.target.pullback (tupleDiscMap f (fun _ => rfl) ∅)
  modification :=
    (SchemeTorsor.MapOver.ofPullback A.source (tupleDiscMap f (fun _ => rfl) ∅)).pullIso
      (SchemeTorsor.MapOver.ofPullback A.target (tupleDiscMap f (fun _ => rfl) ∅))
      (tupleDiscMap f (fun _ => rfl) Set.univ) (tupleDiscMap_puncture f fun _ => rfl)
      A.modification

/-- The morphism from a point to its push forward. -/
def toPush (A : LocalHeckePoint X G ι) {R : CommAlgCat.{u} k} (f : A.algebra ⟶ R) :
    A ⟶ A.push f where
  map := f
  points_eq _ := rfl
  source := .ofPullback _ _
  target := .ofPullback _ _
  modification_eq := rfl

theorem exists_lift (A : LocalHeckePoint X G ι) {R : CommAlgCat.{u} k} (f : A.algebra ⟶ R) :
    ∃ (C : LocalHeckePoint X G ι) (m : A ⟶ C), (toAlgebra X G ι).IsHomLift f m :=
  ⟨A.push f, A.toPush f, IsHomLift.map (toAlgebra X G ι) (A.toPush f)⟩

theorem isStronglyCocartesian {A C : LocalHeckePoint X G ι} (m : A ⟶ C) :
    (toAlgebra X G ι).IsStronglyCocartesian ((toAlgebra X G ι).map m) m :=
  DerivedGeometry.ClassicalPrestack.isStronglyCocartesian_of_unique _ m
    fun {D} (g : C.algebra ⟶ D.algebra) n h => by
    replace h : n.map = m.map ≫ g := h
    have hp : ∀ i, D.points i = testHom g ≫ C.points i := fun i => by
      rw [n.points_eq, m.points_eq, h, PuncturedDiscData.testHom_comp, Category.assoc]
    have hw : ∀ s, tupleDiscMap g hp s ≫ tupleDiscMap m.map m.points_eq s =
        tupleDiscMap n.map n.points_eq s := tupleDiscMap_comp _ _ h.symm _ _ _
    let χs := m.source.lift n.source _ (hw ∅)
    let χt := m.target.lift n.target _ (hw ∅)
    have hs : χs.compOver m.source (hw ∅) = n.source :=
      SchemeTorsor.MapOver.ext (SchemeTorsor.MapOver.lift_hom_fst _ _ _ _)
    have ht : χt.compOver m.target (hw ∅) = n.target :=
      SchemeTorsor.MapOver.ext (SchemeTorsor.MapOver.lift_hom_fst _ _ _ _)
    refine ⟨⟨g, hp, χs, χt, ?_⟩, ⟨rfl, ?_⟩, ?_⟩
    · rw [m.modification_eq, n.modification_eq, ← hs, ← ht]
      exact SchemeTorsor.MapOver.pullIso_compOver χs χt m.source m.target _ _ _ (hw _) _ _ _ _
    · exact Hom.ext h.symm (SchemeTorsor.MapOver.lift_hom_fst m.source n.source _ (hw ∅))
        (SchemeTorsor.MapOver.lift_hom_fst m.target n.target _ (hw ∅))
    · rintro χ ⟨hχ, hc⟩
      obtain rfl : χ.map = g := hχ
      refine Hom.ext rfl (m.source.isPullback.hom_ext ?_ ?_) (m.target.isPullback.hom_ext ?_ ?_)
      · exact (congrArg (fun z => z.source.hom) hc).trans
          (SchemeTorsor.MapOver.lift_hom_fst m.source n.source _ (hw ∅)).symm
      · exact χ.source.isPullback.w.trans χs.isPullback.w.symm
      · exact (congrArg (fun z => z.target.hom) hc).trans
          (SchemeTorsor.MapOver.lift_hom_fst m.target n.target _ (hw ∅)).symm
      · exact χ.target.isPullback.w.trans χt.isPullback.w.symm

end LocalHeckePoint

/-- The local Hecke stack of `G` at `ι`-tuples of points of the curve: the pairs of bundles on the
disc around the tuple with an isomorphism off the tuple.

See more: gaitsgory-outline-gl2 p.28
Convention: the disc is the affine scheme of functions on the formal neighbourhood of the graphs. -/
def localHeckeStack : DerivedGeometry.ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (LocalHeckePoint.toAlgebra X G ι)
  exists_lift A _ f := LocalHeckePoint.exists_lift A f
  isStronglyCocartesian m := LocalHeckePoint.isStronglyCocartesian m

end LanglandsStatement

end
