/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.Union
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegularOriented

/-!
# The orientation of a system with a part

The chain of a system with free faces on the boundary is a cycle relative to it, so one point
with the local class of the orientation orients it on a connected interior.  At an inner point of
a tetrahedron of a part the chain is that tetrahedron carried by the map of the part.

## Main results

* `FieldTheoryResults.RimSystem.isOriented_of_isLocalCycleAt`: one point orients a connected interior.
* `FieldTheoryResults.RimSystem.IsPart.homologousRel_chain`: the chain at a point of a part.
-/

open Function Set AlgebraicTopology Module RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RimSystem

open DefectTQFT DefectTQFT.TetraSystem

variable {W : Type} [TopologicalSpace W] {B : Set W}

/-- **One point orients a connected interior**: the free faces lie on the boundary and the chain
is a local cycle of the orientation at one interior point. -/
theorem isOriented_of_isLocalCycleAt [ChartedSpace (EuclideanHalfSpace 3) W]
    [IsManifold (𝓡∂ 3) ∞ W] [T2Space W] {U : TetraSystem W B}
    {o : Manifold.Orientation (𝓡∂ 3) W} (hB : B = (𝓡∂ 3).boundary W)
    (hconn : IsPreconnected ((𝓡∂ 3).interior W)) {x : W} (hx : x ∈ (𝓡∂ 3).interior W)
    (h : Manifold.IsLocalCycleAt o U.chain x) : U.IsOriented o := by
  have hbd := U.boundary_chain_mem (hB ▸ (𝓡∂ 3).isClosed_boundary (by simp : (∞ : ℕ∞ω) ≠ 0))
  refine Manifold.isFundamentalCycle_iff.2 ⟨finrank_euclideanSpace_fin, hB ▸ hbd, fun z hz => ?_⟩
  refine Manifold.IsLocalCycleAt.of_isPreconnected finrank_euclideanSpace_fin
    ((𝓡∂ 3).isOpen_interior (by simp : (∞ : ℕ∞ω) ≠ 0)) hconn (fun _ hw => hw) ?_ hx hz h
  refine singularChainsIn_mono (fun w hw hwi => ?_) 2 hbd
  rw [← (𝓡∂ 3).compl_boundary, mem_compl_iff] at hwi
  exact hwi (hB ▸ hw)

/-- At an inner point of a tetrahedron of a part the chain is that tetrahedron, carried along. -/
theorem IsPart.homologousRel_chain {W₁ : Type} [TopologicalSpace W₁] {B₁ : Set W₁}
    {T : TetraSystem W₁ B₁} {U : TetraSystem W B} {i : C(W₁, W)} {ι : Fin T.card → Fin U.card}
    (h : IsPart T U i ι) (t : Fin T.card) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ DualModel.openTetrahedron) :
    HomologousRel {i (T.chart t p)}ᶜ U.chain
      (Finsupp.single (SingularSimplex.ofMap (i.comp (T.cell t)))
        (if T.positive t then (-1 : ℤ) else 1)) := by
  have hchart : U.chart (ι t) p = i (T.chart t p) := by
    rw [U.chart_of_mem (openTetrahedron_mem_stdSimplex hp),
      T.chart_of_mem (openTetrahedron_mem_stdSimplex hp), h.cell_eq]
  have hcell : U.cell (ι t) = i.comp (T.cell t) := ContinuousMap.ext fun y => h.cell_eq t y
  have := U.homologousRel_chain (ι t) hp
  rwa [hchart, hcell, h.positive_eq] at this

end FieldTheoryResults.RimSystem

end
