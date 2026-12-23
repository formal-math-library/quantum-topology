/-
Spanning discs of the other part of the library are essential discs.
-/
import Canon.Manifold3.EssentialDisc
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Manifold3.ProperSurface
import Canon.Other.Proofs.Manifold.NormalSurface
import Mathlib.Analysis.Convex.Contractible

/-!
# Spanning discs in the two parts of the library

A properly embedded surface of the other part of the library that is compact is a properly embedded surface
here, the boundaries of manifolds being the same.  A spanning disc, whose rim is not null-homotopic
in the boundary, is an essential disc: a rim that bounded a disc in the boundary would factor
through a contractible space.

## Main results

* `Canon.IsProperlyEmbeddedSurface.isProperSurface`
* `Canon.IsSpanningDisc.isEssentialDisc`
-/

open Set Topology Metric

namespace Canon

variable {M : Type*} [TopologicalSpace M]

/-- A compact properly embedded surface in a 3-manifold of the other part of the library is a properly
embedded surface in this one. -/
theorem IsProperlyEmbeddedSurface.isProperSurface {S : Set M}
    (hS : IsProperlyEmbeddedSurface S) (hM : IsTopologicalManifoldWithBoundary 3 M)
    (hc : IsCompact S) : Manifold3.IsProperSurface S := by
  refine ⟨hc, hS.isSurface.t2Space, hS.isSurface.exists_chart, ?_⟩
  rw [TopManifold.boundary_eq_other_of_other hM,
    TopManifold.boundary_eq_other_of_other hS.isSurface]
  ext x
  refine ⟨fun hx => ?_, fun hx => (hS.boundary_eq.subset ⟨x, hx, rfl⟩).2⟩
  obtain ⟨y, hy, hyx⟩ := hS.boundary_eq.superset ⟨x.2, hx⟩
  rwa [← Subtype.ext hyx]

/-- A non-trivial simple closed curve bounds no disc. -/
theorem IsNontrivialSimpleClosedCurve.not_boundsDisk {C : Set M}
    (hC : IsNontrivialSimpleClosedCurve C) : ¬ Surface.BoundsDisk C := by
  rintro ⟨f, hf, hfC⟩
  obtain ⟨c, -, hrange, hnull⟩ := hC
  have hmem : ∀ u : Circle, c u ∈ range f := fun u =>
    image_subset_range f _ (hfC.symm ▸ hrange ▸ mem_range_self u)
  let g : C(Circle, closedBall (0 : ℂ) 1) :=
    ⟨fun u => hf.toHomeomorph.symm ⟨c u, hmem u⟩,
      hf.toHomeomorph.symm.continuous.comp (c.continuous.subtype_mk _)⟩
  have hfac : c = (⟨f, hf.continuous⟩ : C(closedBall (0 : ℂ) 1, M)).comp g := by
    ext u
    exact (congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨c u, hmem u⟩)).symm
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨p, hp⟩ := id_nullhomotopic (closedBall (0 : ℂ) 1)
  have hg : g.Nullhomotopic :=
    ⟨p, by simpa using hp.comp (ContinuousMap.Homotopic.refl g)⟩
  exact hnull (hfac ▸ hg.comp_right (⟨f, hf.continuous⟩ : C(closedBall (0 : ℂ) 1, M)))

/-- A spanning disc is an essential disc. -/
theorem IsSpanningDisc.isEssentialDisc {D : Set M} (hD : IsSpanningDisc D) :
    Manifold3.IsEssentialDisc D := by
  obtain ⟨⟨hM, hc⟩, hS, ⟨φ⟩, hrim⟩ := hD
  have hDc : IsCompact D := hS.isClosed.isCompact
  refine ⟨Manifold3.isProperDisc_iff_isProperSurface.mpr
    ⟨hS.isProperSurface hM hDc, ⟨φ.symm⟩⟩, ?_⟩
  rw [TopManifold.boundary_eq_other_of_other hM]
  exact hrim.not_boundsDisk

end Canon
