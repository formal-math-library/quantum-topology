/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.ReplaceOriented
import Canon.Lemmas.Manifold.LocalCycleConstancy

/-!
# Systems without free faces are oriented by one tetrahedron

The chain of a system without free faces is a cycle.  On a connected manifold without boundary it
represents an orientation everywhere as soon as it does so at one point, so such a system is
oriented when one of its tetrahedra meets the orientation with its sign at one inner point where
it is smooth.

## Main results

* `DefectTQFT.TetraSystem.isOriented_of_preservesAt`: orientation from one point.
* `DefectTQFT.TetraSystem.IsRegular.isOriented`: regular systems without free faces are oriented.
-/

open Set Function AlgebraicTopology Module RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.TetraSystem

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [ConnectedSpace M] {A : Set M}

/-- **A system without free faces is oriented by one tetrahedron.** -/
theorem isOriented_of_preservesAt {T : TetraSystem M A} {o : Manifold.Orientation (𝓡∂ 3) M}
    (hbd : (𝓡∂ 3).boundary M = ∅) (hfree : ∀ a, T.mate a ≠ none) {t : Fin T.card}
    {p : ℝ × ℝ × ℝ} (hp : p ∈ DualModel.openTetrahedron)
    (hd : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 3) ∞ (T.chart t) p)
    (h : (if T.positive t then Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
      else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        o (T.chart t) p) :
    T.IsOriented o := by
  have : BoundarylessManifold (𝓡∂ 3) M :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty hbd
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hzero : singularChainBoundary M 3 T.chain = 0 := by
    rw [boundary_chain, Finset.filter_false_of_mem fun a _ => hfree a, Finset.sum_empty]
  have hcell : Manifold.IsLocalCycleAt o (Finsupp.single (SingularSimplex.ofMap (T.cell t))
      (if T.positive t then (-1 : ℤ) else 1)) (T.chart t p) := by
    cases ht : T.positive t <;> simp only [ht, Bool.false_eq_true, if_false, if_true] at h ⊢
    · have hc := (T.isLocalCycleAt_cell t hp hd (o := -o)
        (Manifold.Orientation.PreservesAt.of_neg_left h)).neg_of_toFun_eq_neg (o' := o)
          (neg_neg (o.toFun _)).symm
      rwa [← Finsupp.single_neg, neg_neg] at hc
    · exact T.isLocalCycleAt_cell t hp hd h
  refine Manifold.isFundamentalCycle_iff.2
    ⟨hn, by rw [hzero]; exact Submodule.zero_mem _, fun x _ => ?_⟩
  refine Manifold.IsLocalCycleAt.of_isPreconnected hn isOpen_univ isPreconnected_univ
    (fun y _ => BoundarylessManifold.isInteriorPoint) ?_ (mem_univ _) (mem_univ x)
    (hcell.of_homologousRel (T.homologousRel_chain t hp).symm)
  rw [hzero]
  exact Submodule.zero_mem _

/-- **A regular system without free faces** in a connected bordism without boundary is
oriented. -/
theorem IsRegular.isOriented {P Q : BordismB.ClosedOrientedManifold 2} {W : BordismB P Q}
    [ConnectedSpace W.carrier]
    {T : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)} (hT : T.IsRegular)
    (hbd : (𝓡∂ (2 + 1)).boundary W.carrier = ∅) (hfree : ∀ a, T.mate a ≠ none) :
    T.IsOriented W.orientation := by
  obtain ⟨x⟩ := (inferInstance : Nonempty W.carrier)
  obtain ⟨t, -, -⟩ := T.cell_surjective x
  have hmem : DualModel.leg 0 0 ∈ DualModel.openTetrahedron :=
    DualModel.leg_mem_openTetrahedron 0 ⟨le_rfl, zero_lt_one⟩
  obtain ⟨hd, h⟩ := hT.chart_regular t (DualModel.leg 0 0)
    (Or.inr (mem_iUnion.2 ⟨0, 0, ⟨le_rfl, zero_lt_one⟩, rfl⟩))
  exact isOriented_of_preservesAt hbd hfree hmem hd h

end DefectTQFT.TetraSystem

end
