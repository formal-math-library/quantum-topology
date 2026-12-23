/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.Core
import Canon.Bridge.Proofs.Surface.DiscOfLoop
import Canon.Lemmas.MarkedSurface.BandGraph.EssentialLoopCurve

/-!
# Irreducible closed curves are essential

A simple closed curve in the interior of a surface with all marked points on the boundary that is
an irreducible diagram is not null-homotopic: otherwise it would bound a disc without marked
points, whose removal an irreducible diagram does not allow.

## Main results

* `MarkedSurface.TriangulatedModel.isEssentialLoopCurve_of_isIrreducible`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

variable [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*} {T : ι → Arc (𝓡∂ 2) M}

/-- **An irreducible closed curve of a model is an essential loop.** -/
theorem TriangulatedModel.isEssentialLoopCurve_of_isIrreducible {R : Realisation o T}
    (m : TriangulatedModel R) (hb : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S)
    {D : Canon.MarkedSurface.CurveDiagram m.X} (hn : D.numCurves = 1) (hD : D.IsCrossingless)
    (i : Fin D.numCurves) (hi : D.isArc i = false)
    (hirr : IsIrreducible (↑M : Set S) (m.h '' D.image)) :
    IsEssentialLoopCurve (𝓡∂ 2) M (m.h '' D.image) := by
  have hmem : ∀ x : m.X.carrier, x ∈ m.X.marked ↔ m.h x ∈ M := fun x => by
    rw [← Finset.mem_coe, ← Finset.mem_coe, ← m.image_marked, m.h.injective.mem_set_image]
  have hdom : Canon.MarkedSurface.paramDomain (D.isArc i) = univ := by rw [hi]; rfl
  have hinn : Canon.MarkedSurface.innerDomain (D.isArc i) = univ := by rw [hi]; rfl
  have hper : Function.Periodic (D.curve i) 1 := D.isTransverse.1 i hi
  have hc : Continuous (D.curve i) := by
    rw [← continuousOn_univ, ← hdom]
    exact D.isTransverse.continuousOn i
  let g : AddCircle (1 : ℝ) → m.X.carrier := hper.lift
  have hg : ∀ t : ℝ, g (t : AddCircle (1 : ℝ)) = D.curve i t := hper.lift_coe
  have hgc : Continuous g :=
    (QuotientAddGroup.isQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ))).continuous_iff.2 hc
  have hgi : Function.Injective g := fun x y e => by
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
    rw [hg, hg] at e
    obtain ⟨-, k, hk⟩ := hD i i s (hinn ▸ mem_univ s) t (hinn ▸ mem_univ t) e
    refine QuotientAddGroup.eq.2 ⟨k, ?_⟩
    show k • (1 : ℝ) = -s + t
    rw [hk, zsmul_one]
    ring
  set q := (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm
  let f : C(Circle, S) := ⟨m.h ∘ g ∘ q, m.h.continuous.comp (hgc.comp q.continuous)⟩
  have hfi : Function.Injective f := m.h.injective.comp (hgi.comp q.injective)
  have hrg : range g = D.image := by
    rw [show D.image = D.component i from Subset.antisymm (iUnion_subset fun k => by
        rw [show k = i from Fin.ext (by omega)]) (subset_iUnion D.component i),
      Canon.MarkedSurface.CurveDiagram.component, hdom, image_univ]
    exact ((QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℝ))).range_comp g).symm.trans
      (congrArg range (funext hg))
  have hfr : range f = m.h '' D.image := by
    show range (m.h ∘ g ∘ q) = _
    rw [range_comp, q.surjective.range_comp, hrg]
  have hin : ∀ z, f z ∉ M ∧ f z ∉ (𝓡∂ 2).boundary S := fun z => by
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (q z)
    have e : f z = m.h (D.curve i t) := by
      show m.h (g (q z)) = _
      rw [← ht, hg]
    obtain ⟨hint, hM⟩ := D.isTransverse.2.2.2.2.1 i t (hinn ▸ mem_univ t)
    refine ⟨e ▸ fun h => hM ((hmem _).2 h), e ▸ fun h => ?_⟩
    rw [← Canon.manifoldBoundary_eq_boundary, ← Canon.image_manifoldBoundary m.h,
      m.h.injective.mem_set_image, Canon.manifoldBoundary_eq_boundary] at h
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hint h
  rw [← hfr]
  refine .of_not_nullhomotopic f hfi hin fun hnull => ?_
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    IsEmbedding.subtypeVal.isInducing.secondCountableTopology
  have hS : Canon.IsTopologicalManifoldWithBoundary 2 S :=
    ⟨inferInstance, ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S,
      fun p => ⟨chartAt _ p, mem_chart_source _ p⟩⟩
  obtain ⟨e, he, hec⟩ := Manifold3.boundsDisk_range_of_nullhomotopic hS hfi hnull
  refine hirr.2.2.1 ∅ ⟨range e, range f, ⟨e, he, rfl, hec⟩, by rw [hfr, empty_union], by simp,
    eq_empty_of_forall_notMem ?_, empty_inter _⟩
  rintro _ ⟨⟨z, rfl⟩, hM⟩
  rcases (mem_closedBall_zero_iff.1 z.2).eq_or_lt with h | h
  · obtain ⟨w, hw⟩ := hec.subset (mem_image_of_mem e h)
    exact (hin w).1 (hw ▸ hM)
  · exact notMem_boundary_of_mem_ball he.continuous he.injective h (hb _ hM)

end MarkedSurface

end
