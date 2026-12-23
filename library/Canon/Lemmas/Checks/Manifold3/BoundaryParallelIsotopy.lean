/-
Surfaces that can be moved onto a parallel copy of the boundary.
-/
import Canon.Lemmas.Manifold3.BoundaryParallel

/-!
# Surfaces that can be moved onto a parallel copy of the boundary

Purcell tests by an isotopy whether a surface is boundary-parallel: the surface should end up in the
boundary of the 3-manifold.  A closed surface in the interior never gets there by an isotopy of the
manifold; it comes to lie on a parallel copy of a part of the boundary, and then it is
boundary-parallel.

## Main results

* `Checks.isBoundaryParallel_of_image_eq_range`
-/

open Set Topology

namespace Checks

open Manifold3

variable {M : Type*} [TopologicalSpace M]

/-- **A surface in the interior that an isotopy of the manifold carries onto a parallel copy of a
part of the boundary is boundary-parallel.**  Here `g` is the end of the isotopy, `B` the part of
the boundary, and `c` a collar of `B`, whose far level is the parallel copy. -/
theorem isBoundaryParallel_of_image_eq_range {S B : Set M}
    (hS : Disjoint S (TopManifold.boundary 3 M)) (hB : B ⊆ TopManifold.boundary 3 M)
    {c : B × unitInterval → M} (hc : IsEmbedding c) (h0 : ∀ b : B, c (b, 0) = b) (g : M ≃ₜ M)
    (hg : g '' S = range fun b => c (b, 1)) : IsBoundaryParallel S := by
  rw [← isBoundaryParallel_image_iff g]
  have h1 : IsEmbedding fun b : B => c (b, 1) := hc.comp (isEmbedding_prodMkLeft 1)
  let e : (g '' S : Set M) ≃ₜ B := (Homeomorph.setCongr hg).trans h1.toHomeomorph.symm
  have he : ∀ s : (g '' S : Set M), c (e s, 1) = s := fun s =>
    congrArg Subtype.val (h1.toHomeomorph.apply_symm_apply (Homeomorph.setCongr hg s))
  refine ⟨fun p => c (e p.1, unitInterval.symm p.2),
    hc.comp (e.isEmbedding.prodMap unitInterval.symmHomeomorph.isEmbedding),
    fun s => by simp [he], fun s => by simpa [h0] using hB (e s).2, fun s hs => ?_⟩
  obtain ⟨x, hx, hxs⟩ := s.2
  rw [← hxs, ← TopManifold.image_boundary g] at hs
  exact absurd (g.injective.mem_set_image.1 hs) (hS.notMem_of_mem_left hx)

end Checks
