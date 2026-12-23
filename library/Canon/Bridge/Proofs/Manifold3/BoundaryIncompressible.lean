/-
Boundary-incompressible surfaces in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold3.TwoSided
import Canon.Lemmas.Manifold3.BoundaryIncompressible
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible

/-!
# Boundary incompressibility in the two parts of the library

An arc whose end points slide in the boundary during a homotopy is homotopic with fixed end points
to a path in the boundary, so the two forms of boundary incompressibility are the same condition
on arcs.

## Main results

* `Manifold3.IsBoundaryIncompressible.toOther`,
  `Canon.IsBoundaryIncompressible.toManifold3`: the two directions.
-/

open Set Topology

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- A boundary incompressible surface is boundary incompressible in the other part of the library. -/
theorem IsBoundaryIncompressible.toOther (h : IsBoundaryIncompressible S)
    (hM : TopManifold.IsTopologicalManifold 3 M) (hS : Canon.IsProperlyEmbeddedSurface S) :
    Canon.IsBoundaryIncompressible S := by
  have := hM.t2Space
  have hb := TopManifold.boundary_eq_other_of_other hS.isSurface
  refine ⟨hS, fun a b ha hb' α hinj ⟨β, hβ, hαβ⟩ => ?_⟩
  obtain ⟨β', hβ', hh⟩ := h.exists_homotopic_of_injective α hinj (hb.symm ▸ ha) (hb.symm ▸ hb')
    ⟨β, range_subset_iff.2 (hM.boundary_eq_other.symm ▸ hβ), hαβ⟩
  exact ⟨β', fun t => hb ▸ hβ' t, hh⟩

end Manifold3

namespace Canon

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- A surface that is boundary incompressible in the other part of the library is boundary incompressible. -/
theorem IsBoundaryIncompressible.toManifold3 (h : IsBoundaryIncompressible S)
    (hM : TopManifold.IsTopologicalManifold 3 M) : Manifold3.IsBoundaryIncompressible S := by
  have hb := TopManifold.boundary_eq_other_of_other h.properlyEmbedded.isSurface
  refine Manifold3.isBoundaryIncompressible_iff_forall_path.2
    fun x y α hα hx hy ⟨β, hβ, hαβ⟩ => ?_
  obtain ⟨β', hβ', hh⟩ := h.exists_boundary_path x y (hb ▸ hx) (hb ▸ hy) α hα.injective
    ⟨β, fun t => hM.boundary_eq_other ▸ hβ ⟨t, rfl⟩, hαβ⟩
  exact ⟨β', fun t => hb.symm ▸ hβ' t, hh⟩

end Canon
