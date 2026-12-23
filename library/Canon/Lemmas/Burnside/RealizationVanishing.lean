/-
The cohomology of the parts over one vertex of the realisation of a spatial refinement.
-/
import Canon.Lemmas.BoxMap.WedgeCofibred
import Canon.Lemmas.BoxMap.WedgeWellPointed
import Canon.Lemmas.Burnside.CubeConstantCohomology
import Canon.Lemmas.Burnside.CubeConstantVanishing
import Canon.Lemmas.Burnside.CubePlusOrder
import Canon.Lemmas.Burnside.CubeRestrictTop

/-!
# The parts over one vertex of the realisation of a spatial refinement

Let `R` be a spatial refinement, by wedges of spheres of dimension `k`, of a diagram `F` on the
cube category `2^n` in the Burnside category.  The part of its realisation over a vertex `v`
with `m` coordinates `1` is an `m`-fold suspension of the wedge of spheres at `v`, so its
cohomology relative to the base point, with coefficients in a module over a commutative
ring, is concentrated in the degree `k + m`.  This file proves the vanishing in the other
degrees: the maps of the morphisms to `v` compare the part
over `v` with the same part of the identity diagram of the wedge at `v`, and there the parts
over the edges are contractible, so the connecting homomorphisms of the edges below `v` carry
the vanishing from the wedge of spheres itself.

## Main results

* `Burnside.SpatialRefinement.subsingleton_restrictCohomology_singleton`: the cohomology
  of the part over a vertex `v` vanishes outside the degree `k` plus the number of
  coordinates `1` of `v`.
-/

universe w v u

open CategoryTheory HomotopyCoherentDiagram Topology AlgebraicTopology

namespace Burnside

namespace SpatialRefinement

variable (S : Type w) [CommRing S] (M : Type v) [AddCommGroup M] [Module S M]
  {n : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}} {k : ℕ}

/-- **The cohomology of the part over one vertex of the realisation of a spatial refinement is
concentrated in one degree.**  For a spatial refinement by wedges of spheres of dimension `k`,
the cohomology of the part of the realisation over a vertex `v`, relative to the base point and
with coefficients in a module, vanishes in every degree other than `k` plus the number of
coordinates `1` of `v`. -/
theorem subsingleton_restrictCohomology_singleton (R : SpatialRefinement F k) (v : Cube n)
    (i : ℕ) (hi : i ≠ k + v.weight) :
    Subsingleton (CubePlus.restrictCohomology S M R.diagram {v} (Cube.isConvex_singleton v) i) := by
  have := compactSpace_wedge F k v
  have h := CubePlus.subsingleton_restrictCohomology_constDiagram_singleton S M
    (Y := BoxMap.Wedge (F.obj ⟨v⟩).carrier k) BoxMap.Wedge.cofibred_singleton_base k
    (fun m hm => BoxMap.Wedge.subsingleton_relativeCohomology_of_ne S M _ hm) v i hi
  exact (CubePlus.bijective_restrictCohomologyOfStrictMap_coneStrictMapOn S M R.diagram v
    i).2.subsingleton

end SpatialRefinement

end Burnside
