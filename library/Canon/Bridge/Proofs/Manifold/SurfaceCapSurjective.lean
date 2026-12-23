/-
Poincaré duality in the middle degree of a closed oriented surface, surjectivity.
-/
import Canon.Bridge.Proofs.AlgebraicTopology.MapChain
import Canon.Bridge.Proofs.AlgebraicTopology.RelativeChainOther
import Canon.Bridge.Proofs.Manifold.FundamentalCycle
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.HomologyIntersectionForm
import Canon.Lemmas.SingularHomology.SurfaceClass
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.LocalGenerator
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapDualityClosed

/-!
# Cap classes on a closed oriented surface

Every first homology class of a closed oriented surface is the cap product of a fundamental cycle
with a cocycle.  The proof carries chains to maps of the standard simplex, where capping by front
faces is known to be acyclic, and returns to back faces by the reversal of vertices.

## Main results

* `Manifold.IsFundamentalCycle.exists_isCapClass_surface`
-/

open CategoryTheory Simplicial Opposite Finsupp AlgebraicTopology
open scoped Manifold

noncomputable section

namespace Manifold

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) 1 M]
  {o : Orientation (𝓡 2) M}

/-- A cocycle of a manifold without boundary is a relative cocycle. -/
theorem mem_relativeCocycles_boundary_of_mem {α : singularCochain M ℤ 1}
    (hα : α ∈ singularCocyclesB ℤ M ℤ 1) :
    α ∈ relativeCocycles ℤ M ℤ ((𝓡 2).boundary M) 1 := by
  refine ⟨mem_relativeCochains_iff_forall.2 fun s hs => ?_, hα⟩
  have h := hs (stdSimplex.vertex 0)
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
  exact h.elim

/-- **Surjectivity of duality on a surface.** On a closed oriented surface every class of first
homology is the cap product of a fundamental cycle with a cocycle. -/
theorem IsFundamentalCycle.exists_isCapClass_surface {μ : singularChain M (1 + 1)}
    (hμ : IsFundamentalCycle o μ)
    (x : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))) :
    ∃ α : relativeCocycles ℤ M ℤ ((𝓡 2).boundary M) 1,
      IsHomologyIntersectionForm.IsCapClass μ α.1 x := by
  have : IsManifold (𝓡 (0 + 2)) 1 M := ‹_›
  obtain ⟨hμW, hac⟩ := (IsFundamentalCycle.toOther hμ).isAcyclicOn_capTheory (m := 0) ℤ
  have hμb : singularChainBoundary M (1 + 1) μ = 0 := hμ.boundary_eq_zero
  have hμ0 : (Canon.EdgeTwist.trivial M ℤ).boundary 1
      (Canon.scalarChain ℤ (1 + 1) (otherChainEquiv M (1 + 1) μ)) = 0 := by
    rw [← mapChain_eq_scalarChain, ← mapChain_boundary, hμb, map_zero]
  obtain ⟨d, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi ((singularChainComplexB ℤ M).homologyπ 1)) x
  set z := singularChainLinearEquivFinsupp ℤ M 1 (((singularChainComplexB ℤ M).iCycles 1).hom d)
  have hz : singularChainBoundary M 1 z = 0 := by
    refine (LinearMap.congr_fun
      (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := M) 0) _).trans ?_
    refine (congrArg (singularChainLinearEquivFinsupp ℤ M 0) ?_).trans (map_zero _)
    exact congrArg (fun f => f.hom d) ((singularChainComplexB ℤ M).iCycles_d 1 0)
  -- a cocycle whose front cap product is homologous to the opposite cycle
  obtain ⟨φ, hφ, u, hu⟩ := Canon.EdgeTwist.exists_cap_sub_eq_boundary (k := 1) (j := 0) hμ0 hac
    (show 1 + (0 + 1) = 1 + 1 from rfl)
    (Canon.manifoldBoundary_eq_empty_iff.2 Canon.manifoldInterior_eq_univ_of_chartedSpace)
    (z := mapChain 1 (-z)) (by rw [← mapChain_boundary, map_neg, hz, neg_zero, map_zero])
  rw [← mapChain_eq_scalarChain] at hu
  set α : singularCochain M ℤ 1 := fun s => φ (SingularSimplex.toMap s)
  have hα : α ∈ singularCocyclesB ℤ M ℤ 1 := by
    refine mem_singularCocycles_iff.2 (funext fun s => ?_)
    have h := congrFun (coboundary_comp_ofMap (R := ℤ) α) (SingularSimplex.toMap s)
    simp only [α, SingularSimplex.toMap_ofMap, SingularSimplex.ofMap_toMap] at h
    rw [← h, hφ]
    rfl
  obtain ⟨ψ, hψ⟩ := mem_singularCoboundaries_succ_iff.1 (reversal_sub_mem_singularCoboundaries hα)
  have hrev : (fun σ => reversal 1 α (SingularSimplex.ofMap σ)) =
      φ + (Canon.EdgeTwist.trivial M ℤ).coboundary 0 fun σ => ψ (SingularSimplex.ofMap σ) := by
    rw [coboundary_comp_ofMap, hψ]
    funext σ
    simp [α]
  have hb := (Canon.EdgeTwist.trivial M ℤ).boundary_cap (k := 0) (m := 1)
    (fun σ => ψ (SingularSimplex.ofMap σ)) (mapChain (1 + 1) μ)
  rw [Canon.EdgeTwist.trivial_inv,
    show (Canon.EdgeTwist.trivial M ℤ).boundary (0 + 1) (mapChain (1 + 1) μ) = 0 by
      rw [← mapChain_boundary, hμb, map_zero],
    map_zero, pow_zero, one_smul, zero_sub] at hb
  obtain ⟨A, hA⟩ : ∃ A, singularChainBoundary M 2 A =
      frontCapChain 1 1 (1 + 1) (reversal 1 α) μ + z := by
    refine ⟨(mapChain 2).symm (u - (Canon.EdgeTwist.trivial M ℤ).cap
      (show 0 + (1 + 1) = 0 + 1 + 1 from rfl) (fun σ => ψ (SingularSimplex.ofMap σ))
        (mapChain (1 + 1) μ)), (mapChain 1).injective ?_⟩
    rw [mapChain_boundary, LinearEquiv.apply_symm_apply, map_sub, hu, hb, map_add,
      mapChain_frontCapChain rfl, hrev, map_add, LinearMap.add_apply, map_neg]
    abel
  have hf : singularChainBoundary M 1 (frontCapChain 1 1 (1 + 1) (reversal 1 α) μ) = 0 := by
    have h := congrArg (singularChainBoundary M 1) hA
    rw [singularChainBoundary_singularChainBoundary, map_add, hz, add_zero] at h
    exact h.symm
  obtain ⟨v, hv⟩ := exists_boundary_eq_capChain_sub_frontCap 0 1 1 rfl hα hμb hf
  have hcap : singularChainBoundary M 1 (capChain 1 1 (1 + 1) α μ) = 0 :=
    singularChainBoundary_capChain_eq_zero 1 1 (1 + 1) rfl α hα μ hμb
  refine ⟨⟨α, mem_relativeCocycles_boundary_of_mem hα⟩,
    (IsHomologyIntersectionForm.isCapClass_iff (mem_relativeCocycles_boundary_of_mem hα)
      hμ.2.1).2 ?_⟩
  refine Eq.trans ?_ ((cycleClass_symm_eq_iff z _ hz hcap).2 ⟨-(v - A), ?_⟩)
  · rw [LinearEquiv.symm_apply_apply, (cycleClass_iCycles _ 1 d).2]
  · rw [map_neg, map_sub, hv, hA]
    simp only [zero_add, one_mul, pow_one, neg_smul, one_smul]
    abel

end Manifold

end
