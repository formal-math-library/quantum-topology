/-
Zero-framed tubes and null-homologous parallels.
-/
import Canon.Lemmas.CWComplex.CellularComparison
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Knot.EssentialDiscLongitude
import Canon.Lemmas.SingularHomology.LoopChain

/-!
# The parallel of a zero-framed tube bounds

The preferred longitude of a component `K` of a link is the curve `S¹ × {1}` on the boundary of a
neighbourhood `S¹ × D²` of `K` that is homologous to zero in the complement of `K`.  So it is the
parallel of a tube `T` with `Knot.Tube.IsZeroFramed T`, where the homology of the complement is
singular homology: the parallel, as a singular `1`-cycle, is the boundary of a `2`-chain.

## Main definition and statement

* `Checks.ZeroFramedTube.parallelCurve`
* `Checks.ZeroFramedTube.isZeroFramed_iff_exists_boundary`
-/

open scoped Manifold
open AlgebraicTopology FundamentalGroup Knot

namespace Checks.ZeroFramedTube

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The parallel of the `i`-th component, the curve `S¹ × {1}` on the boundary of the solid torus
`S¹ × D²`, as a closed curve in the complement of the component. -/
noncomputable def parallelCurve (T : Tube L) (i : Fin n) : C(Circle, ↥(Set.range (L i))ᶜ) :=
  (T.torusCoord i).comp ⟨fun z => (z, 1), by fun_prop⟩

/-- The parallel runs through the points `T i (t, 1)`. -/
theorem coe_parallelCurve_exp (T : Tube L) (i : Fin n) (t : ℝ) :
    (parallelCurve T i (Circle.exp t) : M) = T i (t, 1) :=
  T.apply_arg_exp i t 1

/-- In a path connected Hausdorff 3-manifold, the 3-sphere for instance, a tube is zero-framed
exactly when the parallel of each component is the boundary of a singular chain in the complement
of that component. -/
theorem isZeroFramed_iff_exists_boundary [T2Space M] [PathConnectedSpace M] (T : Tube L) :
    T.IsZeroFramed ↔ ∀ i, ∃ w : singularChain ↥(Set.range (L i))ᶜ 2,
      singularChainBoundary _ 2 w = loopChain (parallelCurve T i) := by
  refine forall_congr' fun i => ?_
  have : PathConnectedSpace ↥(Set.range (L i))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_compl_range i)
  have hrep : RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk (T.parallelLoop i)))
      (parallelCurve T i) :=
    representsLoop_fromPath _ _ fun t => Subtype.ext (coe_parallelCurve_exp T i _)
  have hcyc : IsCycle ℤ (singularChainComplexB ℤ ↥(Set.range (L i))ᶜ) 1
      ((singularChainLinearEquivFinsupp ℤ _ 1).symm (loopChain (parallelCurve T i))) := by
    rw [isCycle_succ_iff, ← singularChainLinearEquivFinsupp_symm_singularChainBoundary,
      singularChainBoundary_loopChain, map_zero]
  have h1 := Hurewicz.loopClass_eq_iff (coeffEquiv.{0} ℤ) (T.framingBase i)
    (fromPath (Path.Homotopic.Quotient.mk (T.parallelLoop i))) 1
  rw [ofMul_one, map_zero, map_one, ← cycleClass_loopChain hrep] at h1
  refine (h1.symm.trans (cycleClass_eq_zero_iff ℤ 1 _ hcyc)).trans
    ⟨fun ⟨w, hw⟩ => ⟨singularChainLinearEquivFinsupp ℤ _ 2 w, ?_⟩,
      fun ⟨w, hw⟩ => ⟨(singularChainLinearEquivFinsupp ℤ _ 2).symm w, ?_⟩⟩
  · apply (singularChainLinearEquivFinsupp ℤ _ 1).symm.injective
    rw [singularChainLinearEquivFinsupp_symm_singularChainBoundary, LinearEquiv.symm_apply_apply,
      hw]
  · rw [← singularChainLinearEquivFinsupp_symm_singularChainBoundary, hw]

end Checks.ZeroFramedTube
