/-
The target of the state sum, in integral singular (co)chains.
-/
import Canon.AlgebraicTopology.CochainCup
import Canon.AlgebraicTopology.SingularCohomology.Kronecker
import Canon.Lemmas.HandleCalculus.SquareFree.Target
import Canon.Lemmas.SingularCohomology.Kronecker
import Canon.Lemmas.SingularHomology.CoefficientChain
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Lemmas.SingularHomology.RelativeFunctor

/-!
# The target of the state sum

* `BordismB.HandleCalculus.SquareFree.exists_squareFreeTarget`: a π-finite space with a mod 2
  cocycle of degree
  two with exact square, non-zero on an integral cycle of a two-sphere in it.
-/

open CategoryTheory Simplicial Opposite
open AlgebraicTopology

noncomputable section

namespace BordismB.HandleCalculus.SquareFree

/-- **The target.** -/
theorem exists_squareFreeTarget :
    ∃ (T : Type) (_ : TopologicalSpace T), Topology.HasFiniteTotalHomotopy T ∧
      ∃ (x : singularCochain T (ZMod 2) 2) (u : singularCochain T (ZMod 2) 3),
        x ∈ singularCocyclesB ℤ T (ZMod 2) 2 ∧
        singularCoboundary ℤ T (ZMod 2) 3 u = cochainCup (LinearMap.mul ℤ (ZMod 2)) 2 2 x x ∧
        ∃ (a : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, T))
          (z : (singularChainComplexB ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).cycles 2),
          singularChainEval ℤ 2 (singularCochainMap ℤ (ZMod 2) 2 a x)
            (((singularChainComplexB ℤ
              (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).iCycles 2).hom z) ≠ 0 := by
  obtain ⟨T, _, hT, x, u, hx, hu, a, σ, κ, hface, hne⟩ :=
    HandleCalculus.SquareFree.exists_target
  refine ⟨T, _, hT, x, u, LinearMap.mem_ker.2 hx, hu, a, ?_⟩
  let c := singularChainComplexB.ofSimplex ℤ 2 σ - singularChainComplexB.ofSimplex ℤ 2 κ
  have hc : ((singularChainComplexB ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).d 2
      ((ComplexShape.down ℕ).next 2)).hom c = 0 := by
    rw [ChainComplex.next_nat_succ, map_sub, singularChainComplexB.d_ofSimplex,
      singularChainComplexB.d_ofSimplex, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun i _ => by rw [hface i, sub_self]
  obtain ⟨z, hz⟩ := HomologicalComplex.exists_iCycles_eq_of_d_eq_zero _ 2 c hc
  refine ⟨z, ?_⟩
  rw [hz, map_sub, singularChainComplexB.ofSimplex_eq_singularSimplexChain,
    singularChainComplexB.ofSimplex_eq_singularSimplexChain,
    singularChainEval_singularSimplexChain, singularChainEval_singularSimplexChain]
  exact sub_ne_zero.2 hne

end BordismB.HandleCalculus.SquareFree
