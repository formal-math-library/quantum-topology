import Canon.DerivedGeometry.ModuleDescent
import Canon.Lemmas.DerivedGeometry.SliceLegs
import Canon.Lemmas.InfinityCat.ElementsOver

/-!
# Points of affines in the nerve of a category

For a category `J` of points with rings `G : J ⥤ CommAlgCat k`, the points of the affine of an
object `a` over `Z` are the maps `a ⟶ Z` of `J`.

## Main definitions and results

* `DerivedGeometry.pointHom`: the map of a point; `pointHom_injective`, `exists_pointHom` and
  `projectionMap_nerveMap`.
* `DerivedGeometry.exists_pointEdge`: maps of points are commutative triangles.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace DerivedGeometry

instance (X : SSet.{u}) : Fact (leftFibrations (𝟙 X)) :=
  ⟨leftHornInclusions.rlp.id_mem X⟩

/-- A set-valued functor of points is a left fibration. -/
instance {C : Type (u + 1)} [Category.{u} C] (F : C ⥤ Type (u + 1)) :
    Fact (leftFibrations (nerveMap (CategoryOfElements.π F))) :=
  ⟨leftFibrations_nerveMap_π F⟩

variable {k : Type u} [CommRing k] {J : Type (u + 1)} [Category.{u} J] (G : J ⥤ CommAlgCat.{u} k)
  {ι : Type (u + 1)} (a : ι → J)

/-- Objects of a category, as points of its nerve. -/
abbrev nervePoint (i : ι) : (nerve J) _⦋0⦌ := nerveEquiv.symm (a i)

variable {a} {i : ι} {z z' : (nerve J) _⦋0⦌}

/-- The edge of a point of an affine. -/
abbrev pointEdge (x : PointOver (nervePoint a) i z) : SSet.Edge (nervePoint a i) z :=
  SSet.Edge.mk (slicePointEdge x.1).edge (slicePointEdge x.1).src_eq
    ((slicePointEdge x.1).tgt_eq.trans x.2)

/-- The map of a point of an affine. -/
def pointHom (x : PointOver (nervePoint a) i z) : a i ⟶ nerveEquiv z :=
  nerve.homEquiv (pointEdge x)

theorem pointMap_nerveMap (E : SSet.Edge z z') :
    pointMap (𝟙 _) (nerveMap G) E = G.map (nerve.homEquiv E) := by
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective z
  obtain ⟨z', rfl⟩ := nerveEquiv.symm.surjective z'
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective E
  rw [nerve.homEquiv_edgeMk]
  exact nerve.homEquiv_edgeMk_map_nerveMap f G

/-- The map of rings of a point is that of its map. -/
theorem projectionMap_nerveMap (x : PointOver (nervePoint a) i z) :
    projectionMap (𝟙 _) (nerveMap G) (nervePoint a) x = (G.map (pointHom x)).hom.toRingHom :=
  congrArg (fun f : G.obj (a i) ⟶ G.obj (nerveEquiv z) => f.hom.toRingHom)
    (pointMap_nerveMap G (pointEdge x))

/-- Points with one map are equal. -/
theorem pointHom_injective {x y : PointOver (nervePoint a) i z} (h : pointHom x = pointHom y) :
    x = y :=
  Subtype.ext ((existsUnique_slicePoint (pointEdge x)).unique rfl
    (congrArg SSet.Edge.edge (nerve.homEquiv.injective h)).symm)

/-- Every map out of an object is that of a point. -/
theorem exists_pointHom {Z : J} (f : a i ⟶ Z) :
    ∃ x : PointOver (nervePoint a) i (nerveEquiv.symm Z), pointHom x = f := by
  obtain ⟨x, hx, -⟩ := existsUnique_slicePoint (nerve.edgeMk f)
  refine ⟨⟨x, forget_eq_of_slicePointEdge _ hx⟩, ?_⟩
  exact (congrArg nerve.homEquiv (SSet.Edge.ext hx)).trans (nerve.homEquiv_edgeMk f)

/-- A map of points of an affine is a commutative triangle. -/
theorem pointHom_comp {x : PointOver (nervePoint a) i z} {x' : PointOver (nervePoint a) i z'}
    (e : SSet.Edge x.1 x'.1) (E : SSet.Edge z z')
    (h : (e.map (atlasMap (nervePoint a) i)).edge = E.edge) :
    pointHom x ≫ nerve.homEquiv E = pointHom x' := by
  obtain ⟨x, rfl⟩ := x
  obtain ⟨x', rfl⟩ := x'
  obtain rfl : E = e.map (atlasMap (nervePoint a) i) := SSet.Edge.ext h.symm
  exact homEquiv_map_slicePointEdge (𝟙 _) e

/-- Every commutative triangle is a map of points. -/
theorem exists_pointEdge {Z Z' : J} (t : Z ⟶ Z')
    (x : PointOver (nervePoint a) i (nerveEquiv.symm Z))
    (x' : PointOver (nervePoint a) i (nerveEquiv.symm Z')) (h : pointHom x ≫ t = pointHom x') :
    ∃ e : SSet.Edge x.1 x'.1, (e.map (atlasMap (nervePoint a) i)).edge = (nerve.edgeMk t).edge := by
  have hx {Z : J} (x : PointOver (nervePoint a) i (nerveEquiv.symm Z)) :
      pointEdge x = nerve.edgeMk (pointHom x) :=
    nerve.homEquiv.injective (nerve.homEquiv_edgeMk _).symm
  obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff (pointHom x) t (pointHom x')).2 h
  exact exists_edge_slicePoint c (congrArg SSet.Edge.edge (hx x)) (congrArg SSet.Edge.edge (hx x'))

end DerivedGeometry
