import Canon.AlgebraicTopology.Quasicategory.Comma
import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.QCoh

/-!
# Values of quasi-coherent sheaves and maps out of an object

A quasi-coherent sheaf on a prestack `Y` has a module at every dg point of `Y`, compatibly with
base change.  For a family of objects of an infinity-category the maps out of one object form a left
fibration; for the modules of a sheaf on the point that object is the ground ring.

## Main definitions

* `DerivedGeometry.Prestack.values s`: the modules of a sheaf `s` on a prestack at its dg points.
* `DerivedGeometry.mapsFromGround σ`: the maps from the object `1` to the objects of a family `σ`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

namespace DerivedGeometry

/-- For a simplicial set `C` with a vertex `1` and a map `σ : B ⟶ C`, the comma object `1 ↓ σ` over
`B`: over `b` lie the maps from `1` to `σ b`.  This is the fibre product of `B` and the slice under
`1`.  If `C` is an infinity-category it is the left fibration whose fibre over `b` is the space of
these maps.  For the modules over the dg algebras the vertex `1` is the ground ring `k`.

See more: gaitsgory-rozenblyum-vol1 p.43; lurie-htt p.259
Convention: this is the slice `C_{1/}` over `σ`, the fibre product `C_{1/} ×_C B` (HTT 4.1.3.1), and the slice itself if `σ` is the identity; the slice is the fat one `C^{1/}`, equivalent to `C_{1/}`, which makes the product the comma object of `1` and `σ`; `B` and `C` may be any simplicial sets. Maps of complexes of k-modules into a module over an algebra A are read as maps of modules over maps of algebras k → A, which restrict the scalars; as k is initial these form one space. -/
noncomputable def mapsFromGround {B C : SSet.{u}} [One (C _⦋0⦌)] (σ : B ⟶ C) : Over B :=
  Over.mk (comma.toProd (SSet.const 1 : Δ[0] ⟶ C) σ ≫ snd _ _)

namespace Prestack

variable {k : Type u} [CommRing k]

/-- The dg points of the point are the dg algebras, so a map to the former is also read as a map to
the latter. -/
noncomputable instance {X : SSet.{u + 1}} :
    CoeTail (X ⟶ (dgPoints (point k) : SSet.{u + 1})) (X ⟶ DGAlgebra k) :=
  ⟨fun f => f ≫ dgPoints.algebra (point k)⟩

/-- The object `1` of the modules over the dg points of the point: the ground ring `k` as a module
over itself. -/
noncomputable instance : One ((modulesOverPoints (point k) : SSet.{u + 1}) _⦋0⦌) :=
  ⟨⟨(⟨((toAnimated k).app _ (algebraVertex ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩),
        algebraVertex ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩), rfl⟩,
      (unitObject ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩).1.1),
    ((InfinityCat.vertex_mem_fibre_iff _ _ _).1 (unitObject _).1.2).symm,
    (InfinityCat.vertex_mem_fibre_iff _ _ _).2
      ((InfinityCat.vertex_mem_fibre_iff (modProj _) _ _).1 (unitObject _).2)⟩⟩

/-- A quasi-coherent sheaf, as a map from the dg points to the family of modules, has single modules
over the algebras of the points. -/
theorem homVertexEquiv_symm_comp_moduleFamilyProj [Algebra ℚ k] {Y : Prestack k}
    (s : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    (InfinityCat.homVertexEquiv _ _).symm s.1.1.1 ≫ moduleFamilyProj k =
      lift (dgPoints.algebra Y) (SSet.const (InfinityCat.NFin.pt.{u + 1} 1)) := by
  have hs : s.1.1.2 = InfinityCat.NFin.pt.{u + 1} 1 :=
    (InfinityCat.vertex_mem_fibre_iff _ _ _).1 s.2
  refine (congrArg (InfinityCat.homVertexEquiv _ _).symm s.1.2.1).trans ?_
  rw [← hs]
  rfl

/-- The modules of a quasi-coherent sheaf `s` on a prestack `Y`: a dg point `y` goes to the module
of `s` at `y`, over the algebra of `y`, and a map of points to the identification of the module at
its end with the base change of that at its start.

See more: gaitsgory-rozenblyum-vol1 p.181
Convention: a sheaf is a coCartesian section of the modules over the dg points, so it is read as that section; on the point the section is, by base change from the initial algebra k, fixed by its complex of k-modules. -/
noncomputable def values [Algebra ℚ k] {Y : Prestack k} (s : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    (dgPoints Y : SSet.{u + 1}) ⟶ modulesOverPoints Y :=
  Subcomplex.lift (lift (𝟙 _) ((InfinityCat.homVertexEquiv _ _).symm s.1.1.1)) (by
    have h := homVertexEquiv_symm_comp_moduleFamilyProj s
    rintro d _ ⟨x, rfl⟩
    exact ⟨(ConcreteCategory.congr_hom (NatTrans.congr_app (h =≫ fst _ _) d) x).symm,
      InfinityCat.range_le_fibre _ _ _ (h =≫ snd _ _) d ⟨x, rfl⟩⟩)

end Prestack

end DerivedGeometry
