/-
Planes centred at given interior points of an oriented surface.
-/
import Canon.Lemmas.FactorizationHomology.BoundarylessPlanes
import Canon.Lemmas.FactorizationHomology.SurfaceFactor

/-!
# Planes around interior points

* `FactorizationHomology.Surface.exists_hom_plane_origin`: an interior point is the origin of an
  embedded plane inside any given neighbourhood.
* `FactorizationHomology.Surface.exists_hom_planes_origin`: finitely many interior points are
  the origins of embedded planes with disjoint images.
* `FactorizationHomology.Surface.exists_restrict_planes`: the union of finitely many disjointly
  embedded planes is an open subsurface covered by the planes.
-/

universe u

open CategoryTheory Set TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology.Surface

/-- An interior point is the origin of an embedded plane in any given neighbourhood. -/
theorem exists_hom_plane_origin {M : Surface.{u} false} {x : M}
    (hx : ¬ M.corners.IsBoundaryPoint x) {O : Set M} (hO : IsOpen O) (hxO : x ∈ O) :
    ∃ f : Surface.plane.{u} false ⟶ M, Hom.toContinuousMap f (ModelDisk.ofPlane 0) = x ∧
      range (Hom.toContinuousMap f) ⊆ O := by
  let U : Opens M := ⟨M.corners.interior M ∩ O,
    (M.corners.isOpen_interior (n := ∞) (by simp)).inter hO⟩
  have : BoundarylessManifold (M.restrict U).corners (M.restrict U) :=
    ⟨fun p => ((M.restrict U).corners.isInteriorPoint_iff_not_isBoundaryPoint p).2 fun h =>
      (M.corners.isInteriorPoint_iff_not_isBoundaryPoint _).1 p.2.1
        ((Hom.isBoundaryPoint_iff (M.ofRestrict U) p).2 h)⟩
  obtain ⟨f, y, hy⟩ := exists_hom_plane_mem_range (M := M.restrict U)
    ⟨x, (M.corners.isInteriorPoint_iff_not_isBoundaryPoint x).2 hx, hxO⟩
  let j : Surface.plane.{u} false ⟶ Surface.plane.{u} false := planeProdHom false
    (IncreasingMap.arctanBox (ModelDisk.toPlane y 0) one_pos)
    (IncreasingMap.arctanBox (ModelDisk.toPlane y 1) one_pos)
  have h0 : Hom.toContinuousMap j (ModelDisk.ofPlane 0) = y := by
    refine (toContinuousMap_planeProdHom false _ _ _).trans ?_
    refine (congrArg ModelDisk.ofPlane ?_).trans (ModelDisk.ofPlane_toPlane y)
    ext i
    fin_cases i <;> simp [PlaneMap.prod, IncreasingMap.arctanBox, ModelDisk.toPlane_ofPlane]
  refine ⟨j ≫ f ≫ M.ofRestrict U, ?_, ?_⟩
  · exact (congrArg (fun z => Hom.toContinuousMap (M.ofRestrict U) (Hom.toContinuousMap f z))
      h0).trans (congrArg Subtype.val hy)
  · rintro _ ⟨z, rfl⟩
    exact (Hom.toContinuousMap f (Hom.toContinuousMap j z)).2.2

/-- Finitely many interior points are the origins of embedded planes with disjoint images. -/
theorem exists_hom_planes_origin (M : Surface.{u} false) (F : Finset M)
    (hF : ∀ p ∈ F, ¬ M.corners.IsBoundaryPoint p) :
    ∃ f : F → (Surface.plane.{u} false ⟶ M),
      (∀ p : F, Hom.toContinuousMap (f p) (ModelDisk.ofPlane 0) = p.1) ∧
        Pairwise fun p q : F => Disjoint (range (Hom.toContinuousMap (f p)))
          (range (Hom.toContinuousMap (f q))) := by
  obtain ⟨W, hW, hWd⟩ := F.finite_toSet.t2_separation
  choose f hf hfr using fun p : F =>
    exists_hom_plane_origin (hF p.1 p.2) (hW p.1).2 (hW p.1).1
  exact ⟨f, hf, fun p q hne =>
    (hWd p.2 q.2 fun h => hne (Subtype.ext h)).mono (hfr p) (hfr q)⟩

/-- The union of disjointly embedded planes is an open subsurface, and the planes embed in it
with disjoint images that cover it. -/
theorem exists_restrict_planes {M : Surface.{u} false} {ι : Type*}
    (f : ι → (Surface.plane.{u} false ⟶ M))
    (hd : Pairwise fun i j => Disjoint (range (Hom.toContinuousMap (f i)))
      (range (Hom.toContinuousMap (f j)))) :
    ∃ (U : Opens M) (g : ι → (Surface.plane.{u} false ⟶ M.restrict U)),
      (∀ i x, (Hom.toContinuousMap (g i) x).1 = Hom.toContinuousMap (f i) x) ∧
        (Pairwise fun i j => Disjoint (range (Hom.toContinuousMap (g i)))
          (range (Hom.toContinuousMap (g j)))) ∧
          ⋃ i, range (Hom.toContinuousMap (g i)) = univ := by
  let U : Opens M := ⟨⋃ i, range (Hom.toContinuousMap (f i)),
    isOpen_iUnion fun i => (Hom.isOpenEmbedding (f i)).isOpen_range⟩
  choose g hg using fun i => exists_comp_eq_of_range_subset (M.ofRestrict U) (f i) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨_, mem_iUnion.2 ⟨i, x, rfl⟩⟩, rfl⟩)
  have hv : ∀ i x, (Hom.toContinuousMap (g i) x).1 = Hom.toContinuousMap (f i) x := fun i x =>
    congrArg (fun h => Hom.toContinuousMap h x) (hg i)
  refine ⟨U, g, hv, fun i j hij => disjoint_left.2 ?_, eq_univ_of_forall fun x => ?_⟩
  · rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    exact disjoint_left.1 (hd hij) ⟨a, rfl⟩
      ⟨b, (hv j b).symm.trans ((congrArg Subtype.val hb).trans (hv i a))⟩
  · obtain ⟨i, a, ha⟩ := mem_iUnion.1 x.2
    exact mem_iUnion.2 ⟨i, a, Subtype.ext ((hv i a).trans ha)⟩

end FactorizationHomology.Surface

end
