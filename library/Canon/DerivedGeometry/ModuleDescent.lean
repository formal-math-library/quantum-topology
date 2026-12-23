import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.DerivedGeometry.SliceTriangle
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Descent data of modules along an atlas

A scheme or stack `Y` is given by its functor of points: the left fibration `q : Y ⟶ B` of its
points over their rings, which are read as ordinary rings through `π : B ⟶ N(CommAlgCat k)`.  For
points `u i` of `Y` let `U` be the disjoint union of their affine schemes.  A descent datum along
`U ⟶ Y` is a quasi-coherent module on `U`, that is, one over the ring of each `u i`, with an
isomorphism of its two pullbacks to `U ×_Y U` that satisfies the cocycle condition on
`U ×_Y U ×_Y U`.  An isomorphism of modules on `U ×_Y U` is given at all points, naturally.

## Main definitions

* `DerivedGeometry.overlap u i j`, `DerivedGeometry.tripleOverlap u i j l`: the summands of
  `U ×_Y U` and `U ×_Y U ×_Y U`.
* `DerivedGeometry.ModuleDescentDatum π q u`: the category of descent data.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {B Y : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
  (q : Y ⟶ B) {ι : Type (u + 1)} (u : ι → Y _⦋0⦌)

/-- The map to `Y` from the affine of `u i`. -/
noncomputable abbrev atlasMap (i : ι) :
    InfinityCat.altSlice (const (u i) : Δ[0] ⟶ Y) ⟶ Y :=
  InfinityCat.altSlice.forget (const (u i))

/-- The points over `z` of the affine of `u i`. -/
abbrev PointOver (i : ι) (z : Y _⦋0⦌) : Type (u + 1) :=
  {x : (InfinityCat.altSlice (const (u i) : Δ[0] ⟶ Y)) _⦋0⦌ // (atlasMap u i).app _ x = z}

/-- The map of rings carried by a point over `z` of the affine of `u i`. -/
noncomputable def projectionMap {i : ι} {z : Y _⦋0⦌} (x : PointOver u i z) :
    pointRing π q (u i) →+* pointRing π q z :=
  (pointMap π q (SSet.Edge.mk (slicePointEdge x.1).edge (slicePointEdge x.1).src_eq
    ((slicePointEdge x.1).tgt_eq.trans x.2))).hom.toRingHom

/-- Along a map of points of the affine of `u i` the maps of rings commute. -/
theorem projectionMap_comp {i : ι} {z z' : Y _⦋0⦌} {x : PointOver u i z} {x' : PointOver u i z'}
    (e : SSet.Edge x.1 x'.1) (E : SSet.Edge z z') (h : (e.map (atlasMap u i)).edge = E.edge) :
    projectionMap π q u x' = (pointMap π q E).hom.toRingHom.comp (projectionMap π q u x) := by
  obtain ⟨x, rfl⟩ := x
  obtain ⟨x', rfl⟩ := x'
  obtain rfl : E = e.map (atlasMap u i) := SSet.Edge.ext h.symm
  exact RingHom.ext fun r ↦
    (congrArg (fun φ ↦ φ.hom r) (homEquiv_map_slicePointEdge (q ≫ π) e)).symm

/-- The fibre product over `Y` of the affines of `u i` and `u j`, the summand `(i, j)` of
`U ×_Y U`: a simplex of `Y` with simplices of the two affines over it. -/
def overlap (i j : ι) : (Y ⊗ InfinityCat.altSlice (const (u i) : Δ[0] ⟶ Y) ⊗
    InfinityCat.altSlice (const (u j) : Δ[0] ⟶ Y)).Subcomplex where
  obj _ := {w | (atlasMap u i).app _ w.2.1 = w.1 ∧ (atlasMap u j).app _ w.2.2 = w.1}
  map {n m} φ w hw := by
    change (atlasMap u i).app m ((InfinityCat.altSlice _).map φ w.2.1) = Y.map φ w.1 ∧
      (atlasMap u j).app m ((InfinityCat.altSlice _).map φ w.2.2) = Y.map φ w.1
    rw [NatTrans.naturality_apply (atlasMap u i) φ, NatTrans.naturality_apply (atlasMap u j) φ]
    exact ⟨congrArg (Y.map φ) hw.1, congrArg (Y.map φ) hw.2⟩

/-- The summand `(i, j, l)` of `U ×_Y U ×_Y U`. -/
def tripleOverlap (i j l : ι) : (Y ⊗ InfinityCat.altSlice (const (u i) : Δ[0] ⟶ Y) ⊗
    InfinityCat.altSlice (const (u j) : Δ[0] ⟶ Y) ⊗
      InfinityCat.altSlice (const (u l) : Δ[0] ⟶ Y)).Subcomplex where
  obj _ := {w | (atlasMap u i).app _ w.2.1 = w.1 ∧ (atlasMap u j).app _ w.2.2.1 = w.1 ∧
    (atlasMap u l).app _ w.2.2.2 = w.1}
  map {n m} φ w hw := by
    change (atlasMap u i).app m ((InfinityCat.altSlice _).map φ w.2.1) = Y.map φ w.1 ∧
      (atlasMap u j).app m ((InfinityCat.altSlice _).map φ w.2.2.1) = Y.map φ w.1 ∧
      (atlasMap u l).app m ((InfinityCat.altSlice _).map φ w.2.2.2) = Y.map φ w.1
    rw [NatTrans.naturality_apply (atlasMap u i) φ, NatTrans.naturality_apply (atlasMap u j) φ,
      NatTrans.naturality_apply (atlasMap u l) φ]
    exact ⟨congrArg (Y.map φ) hw.1, congrArg (Y.map φ) hw.2.1, congrArg (Y.map φ) hw.2.2⟩

variable {u}

/-- The first component of a point of the fibre product. -/
def overlap.fst {i j : ι} (w : (overlap u i j : SSet.{u + 1}) _⦋0⦌) : PointOver u i w.1.1 :=
  ⟨w.1.2.1, w.2.1⟩

/-- The second component of a point of the fibre product. -/
def overlap.snd {i j : ι} (w : (overlap u i j : SSet.{u + 1}) _⦋0⦌) : PointOver u j w.1.1 :=
  ⟨w.1.2.2, w.2.2⟩

/-- The map in `Y` below a map of points of the fibre product. -/
noncomputable def overlap.edge {i j : ι} {w w' : (overlap u i j : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge w w') : SSet.Edge w.1.1 w'.1.1 :=
  e.map ((overlap u i j).ι ≫ CartesianMonoidalCategory.fst _ _)

/-- Along a map of points of the fibre product the maps of rings of the first components
commute. -/
theorem overlap.projectionMap_fst {i j : ι} {w w' : (overlap u i j : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge w w') : projectionMap π q u (overlap.fst w') =
      (pointMap π q (overlap.edge e)).hom.toRingHom.comp (projectionMap π q u (overlap.fst w)) :=
  projectionMap_comp π q u (x := overlap.fst w) (x' := overlap.fst w')
    (e.map ((overlap u i j).ι ≫ CartesianMonoidalCategory.snd _ _ ≫
      CartesianMonoidalCategory.fst _ _)) (overlap.edge e) e.edge.2.1

/-- Along a map of points of the fibre product the maps of rings of the second components
commute. -/
theorem overlap.projectionMap_snd {i j : ι} {w w' : (overlap u i j : SSet.{u + 1}) _⦋0⦌}
    (e : SSet.Edge w w') : projectionMap π q u (overlap.snd w') =
      (pointMap π q (overlap.edge e)).hom.toRingHom.comp (projectionMap π q u (overlap.snd w)) :=
  projectionMap_comp π q u (x := overlap.snd w) (x' := overlap.snd w')
    (e.map ((overlap u i j).ι ≫ CartesianMonoidalCategory.snd _ _ ≫
      CartesianMonoidalCategory.snd _ _)) (overlap.edge e) e.edge.2.2

/-- For `f' = g ∘ f` the map `S ⊗ M ⟶ S' ⊗ M`, linear over `g`, between the extensions of `M`
along `f` and `f'`. -/
noncomputable def extendScalarsMap {R S S' : Type u} [CommRing R] [CommRing S] [CommRing S']
    {f : R →+* S} {g : S →+* S'} {f' : R →+* S'} (h : f' = g.comp f) (M : ModuleCat.{u} R) :
    (ModuleCat.extendScalars f).obj M ⟶
      (ModuleCat.restrictScalars g).obj ((ModuleCat.extendScalars f').obj M) :=
  ((ModuleCat.extendRestrictScalarsAdj f).homEquiv _ _).symm
    ((ModuleCat.extendRestrictScalarsAdj f').unit.app M ≫
      (ModuleCat.restrictScalarsComp'App f g f' h ((ModuleCat.extendScalars f').obj M)).hom)

/-- The projection of a point of `U ×_Y U ×_Y U` to its first two components. -/
abbrev tripleOverlap.p₁₂ {i j l : ι} (w : (tripleOverlap u i j l : SSet.{u + 1}) _⦋0⦌) :
    (overlap u i j : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(w.1.1, w.1.2.1, w.1.2.2.1), w.2.1, w.2.2.1⟩

/-- The projection of a point of `U ×_Y U ×_Y U` to its first and third components. -/
abbrev tripleOverlap.p₁₃ {i j l : ι} (w : (tripleOverlap u i j l : SSet.{u + 1}) _⦋0⦌) :
    (overlap u i l : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(w.1.1, w.1.2.1, w.1.2.2.2), w.2.1, w.2.2.2⟩

/-- The projection of a point of `U ×_Y U ×_Y U` to its last two components. -/
abbrev tripleOverlap.p₂₃ {i j l : ι} (w : (tripleOverlap u i j l : SSet.{u + 1}) _⦋0⦌) :
    (overlap u j l : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(w.1.1, w.1.2.2), w.2.2⟩

/-- The points of a prestack form a left fibration over their algebras. -/
instance (Y : Prestack k) : Fact (leftFibrations Y.proj) :=
  ⟨Y.property⟩

variable (u) in
/-- A *descent datum of modules* along the map `U ⟶ Y` to a scheme or stack `Y`, with functor of
points `q`, from the disjoint union `U` of the affine schemes of the points `u i`: a quasi-coherent
module on `U`, that is, a module over the ring of each `u i`, with an isomorphism of its two
pullbacks to `U ×_Y U` that satisfies the cocycle condition on `U ×_Y U ×_Y U`.

Original citation: Poonen (2017), Rational points on varieties, p.113.
See more: Stacks Project, Tag 023B; Anschütz, Lecture notes on étale cohomology, Section 7
See more: gaitsgory-rozenblyum-vol1 p.185
Convention: S is Y, given by its functor of points q; S' is U, the disjoint union of the affine schemes of the u i. U → Y need not be fpqc, which the notion does not use. The modules are over the ordinary rings read through π, and an isomorphism on S'' is given at all of its points, natural in maps of points. -/
structure ModuleDescentDatum [Fact (leftFibrations q)] : Type (u + 1) where
  /-- The module on the affine of `u i`. -/
  obj : ∀ i, ModuleCat.{u} (pointRing π q (u i))
  /-- The isomorphism of the two pullbacks to `U ×_Y U`, at its points. -/
  glue : ∀ (i j : ι) (w : (overlap u i j : SSet.{u + 1}) _⦋0⦌),
    (ModuleCat.extendScalars (projectionMap π q u (overlap.fst w))).obj (obj i) ≅
      (ModuleCat.extendScalars (projectionMap π q u (overlap.snd w))).obj (obj j)
  /-- The isomorphism is natural in maps of points of `U ×_Y U`. -/
  natural : ∀ (i j : ι) (w w' : (overlap u i j : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge w w'),
    (glue i j w).hom ≫ extendScalarsMap (overlap.projectionMap_snd π q e) (obj j) =
      extendScalarsMap (overlap.projectionMap_fst π q e) (obj i) ≫
        (ModuleCat.restrictScalars _).map (glue i j w').hom
  /-- The cocycle condition on `U ×_Y U ×_Y U`. -/
  cocycle : ∀ (i j l : ι) (w : (tripleOverlap u i j l : SSet.{u + 1}) _⦋0⦌),
    (glue i l (tripleOverlap.p₁₃ w)).hom =
      (glue i j (tripleOverlap.p₁₂ w)).hom ≫ (glue j l (tripleOverlap.p₂₃ w)).hom

namespace ModuleDescentDatum

variable {π q} [Fact (leftFibrations q)]

/-- The isomorphism at the point `(x, y)` of `U ×_Y U` over `z`. -/
abbrev iso (D : ModuleDescentDatum π q u) (i j : ι) (z : Y _⦋0⦌) (x : PointOver u i z)
    (y : PointOver u j z) :
    (ModuleCat.extendScalars (projectionMap π q u x)).obj (D.obj i) ≅
      (ModuleCat.extendScalars (projectionMap π q u y)).obj (D.obj j) :=
  D.glue i j ⟨(z, x.1, y.1), x.2, y.2⟩

/-- A map of descent data: linear maps on the affines of the `u i` that commute with the
isomorphisms on `U ×_Y U`.

Original citation: Poonen (2017), Rational points on varieties, p.113.
See more: Stacks Project, Tag 023B; Anschütz, Lecture notes on étale cohomology, Section 7 -/
@[ext]
structure Hom (M N : ModuleDescentDatum π q u) : Type (u + 1) where
  /-- The map on the affine of `u i`. -/
  hom : ∀ i, M.obj i ⟶ N.obj i
  /-- The two pullbacks of the map to `U ×_Y U` commute with the isomorphisms. -/
  comm : ∀ (i j : ι) (w : (overlap u i j : SSet.{u + 1}) _⦋0⦌),
    (ModuleCat.extendScalars (projectionMap π q u (overlap.fst w))).map (hom i) ≫
        (N.glue i j w).hom =
      (M.glue i j w).hom ≫
        (ModuleCat.extendScalars (projectionMap π q u (overlap.snd w))).map (hom j)

/-- Descent data of modules form a category. -/
noncomputable instance category : Category.{u + 1} (ModuleDescentDatum π q u) where
  Hom := Hom
  id M :=
    { hom := fun _ ↦ 𝟙 _
      comm := fun i j w ↦ by simp }
  comp f g :=
    { hom := fun i ↦ f.hom i ≫ g.hom i
      comm := fun i j w ↦ by
        rw [Functor.map_comp, Functor.map_comp, Category.assoc, g.comm, ← Category.assoc, f.comm,
          Category.assoc] }
  id_comp f := Hom.ext (funext fun _ ↦ Category.id_comp _)
  comp_id f := Hom.ext (funext fun _ ↦ Category.comp_id _)
  assoc f g h := Hom.ext (funext fun _ ↦ Category.assoc _ _ _)

end ModuleDescentDatum

end DerivedGeometry
