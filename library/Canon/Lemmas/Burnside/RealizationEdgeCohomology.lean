/-
The maps of a spatial refinement on the cube act on the cohomology of the wedges of spheres by
the pull-backs of the correspondences.
-/
import Canon.Lemmas.Burnside.CubeConstant
import Canon.Lemmas.Burnside.RealizationOneCohomology
import Canon.Lemmas.RelativeCohomology.Pointed

/-!
# The maps of a spatial refinement in cohomology

Let `F` be a functor on the cube category `2^n` with values in the Burnside category and `R` a
`k`-dimensional spatial refinement of `F`.  The space of `R` at a vertex `v` is the wedge of
`k`-dimensional spheres over the set `F(v)`, so its cohomology in degree `k`, relative to the
base point and with coefficients in a finite module `M` over a commutative ring, is the module
of functions on `F(v)` with values in `M`.  The
map of `R` along a morphism `v ⟶ w` is a disjoint box map that refines the correspondence of
the morphism, so it acts on these groups by the pull-back of functions along that
correspondence.

## Main results

* `Burnside.SpatialRefinement.exists_linearEquiv_cohomology_wedge_coneFun_sphere`: there are
  isomorphisms, one for every vertex, of the cohomology of the wedge over `F(v)` with the
  functions on `F(v)`, under which the map of `R` along every morphism `v ⟶ w` is the
  pull-back along the correspondence `F(v ⟶ w)`.
-/

universe w v u

open CategoryTheory AlgebraicTopology

namespace Burnside

namespace SpatialRefinement

variable (S : Type w) [CommRing S] (M : Type v) [AddCommGroup M] [Module S M] [Module.Finite S M]

/-- **The maps of a spatial refinement on the cube in cohomology.**  There are isomorphisms,
one for every vertex `v` of the cube, of the cohomology in degree `k` of the wedge of
`k`-dimensional spheres over `F(v)`, relative to its base point and with coefficients in a finite
module `M`, with the functions on `F(v)` with values in `M`, under which the map of the
refinement from the wedge over `F(v)` to the wedge over `F(w)`, for every morphism `v ⟶ w`,
pulls classes back as the correspondence `F(v ⟶ w)` pulls functions back: the function at
`x ∈ F(v)` is the sum over the elements of the correspondence with source `x` of the values at
their targets.  The function of a class is zero at `x` exactly when the class restricts to
zero on the sphere of `x`. -/
theorem exists_linearEquiv_cohomology_wedge_coneFun_sphere {n k : ℕ}
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}
    (R : SpatialRefinement F k) :
    ∃ E : ∀ v : Cube n, relativeCohomology S (BoxMap.Wedge (F.obj ⟨v⟩).carrier k) M
        {BoxMap.Wedge.base} k ≃ₗ[S] ((F.obj ⟨v⟩).carrier → M),
      (∀ (v : Cube n) (y : relativeCohomology S (BoxMap.Wedge (F.obj ⟨v⟩).carrier k) M
          {BoxMap.Wedge.base} k) (x : (F.obj ⟨v⟩).carrier),
        E v y x = 0 ↔ relativeCohomology.map S M k (BoxMap.Wedge.incl k x)
          (BoxMap.Wedge.mapsTo_incl k x) y = 0) ∧
      ∀ {v w : Cube n} (f : (⟨v⟩ : LocallyDiscrete (Cube n)) ⟶ ⟨w⟩)
        (y : relativeCohomology S (BoxMap.Wedge (F.obj ⟨w⟩).carrier k) M
          {BoxMap.Wedge.base} k),
        E v (relativeCohomology.pointedMap S M k (Cube.coneFun R.diagram w v)
          (Cube.coneFun_base R.diagram w v) y) = (F.map f).pullback S M (E w y) := by
  obtain ⟨E, hE0, hE⟩ := BoxMap.exists_linearEquiv_relativeCohomology_wedge_sphere.{u} S M k
  have hfin : ∀ v : Cube n, Finite (F.obj ⟨v⟩).carrier := fun v => (F.obj ⟨v⟩).finite
  refine ⟨fun v => E (F.obj ⟨v⟩).carrier, fun v y x => hE0 _ y x, ?_⟩
  intro v w f y
  -- a map of the refinement that is the box map of a collection labelled by a correspondence
  have key : ∀ (g : (⟨v⟩ : LocallyDiscrete (Cube n)) ⟶ ⟨w⟩)
      (cfg : BoxMap.Config k (F.map g).source),
      (∀ a, Cube.coneFun R.diagram w v a =
        BoxMap.induced (F.map g).source (F.map g).target cfg a) →
      E (F.obj ⟨v⟩).carrier (relativeCohomology.pointedMap S M k (Cube.coneFun R.diagram w v)
        (Cube.coneFun_base R.diagram w v) y) =
          (F.map g).pullback S M (E (F.obj ⟨w⟩).carrier y) := by
    intro g cfg h
    have hmap : relativeCohomology.pointedMap S M k (Cube.coneFun R.diagram w v)
        (Cube.coneFun_base R.diagram w v) =
        relativeCohomology.map S M k
          (BoxMap.induced (F.map g).source (F.map g).target cfg)
          (BoxMap.mapsTo_induced (F.map g).source (F.map g).target cfg) :=
      relativeCohomology.map_congr S M k _ _ (ContinuousMap.ext h)
    rw [hmap]
    exact funext fun x => hE (F.map g).source (F.map g).target cfg y x
  have hg : (composePath f.as.toPath).toLoc = f := by
    obtain ⟨f⟩ := f
    exact congrArg Quiver.Hom.toLoc (Subsingleton.elim _ _)
  have h := key (composePath f.as.toPath).toLoc (R.boxes f.as.toPath fun j => j.elim0) fun a =>
    (Cube.coneFun_of_hom R.diagram f.as (fun j => j.elim0) a).trans
      (R.map_eq f.as.toPath (fun j => j.elim0) a)
  rwa [hg] at h

end SpatialRefinement

end Burnside
