import Canon.Bridge.Proofs.Manifold.FundamentalCycleHalfSpace
import Canon.Lemmas.Manifold.HomologyIntersectionForm

/-!
# Uniqueness of fundamental cycles modulo the boundary, and the intersection form

On a compact oriented manifold modelled on the half-space two fundamental cycles differ by a
boundary and a chain in the boundary of the manifold.  So such a manifold of even dimension has
exactly one intersection form on middle homology as soon as all middle classes are cap classes
of relative cocycles.

## Main results

* `Manifold.IsFundamentalCycle.exists_boundary_eq_sub_sub_halfSpace`
* `Manifold.existsUnique_isHomologyIntersectionForm_halfSpace`
-/

open scoped Manifold
open AlgebraicTopology

noncomputable section

namespace Manifold

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]

omit [T2Space M] in
/-- A compact manifold modelled on the half-space is second countable. -/
theorem secondCountableTopology_of_halfSpace (n : ℕ) [NeZero n]
    [ChartedSpace (EuclideanHalfSpace n) M] : SecondCountableTopology M :=
  have : SecondCountableTopology (EuclideanHalfSpace n) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0})
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace n) M

/-- **Two fundamental cycles differ by a boundary and a chain in the boundary of the
manifold.** -/
theorem IsFundamentalCycle.exists_boundary_eq_sub_sub_halfSpace {m : ℕ}
    [ChartedSpace (EuclideanHalfSpace (m + 2)) M] [IsManifold (𝓡∂ (m + 2)) 1 M]
    {o : Orientation (𝓡∂ (m + 2)) M} {μ μ' : singularChain M (m + 2)}
    (hμ : IsFundamentalCycle o μ) (hμ' : IsFundamentalCycle o μ') :
    ∃ v ∈ singularChainsIn M ((𝓡∂ (m + 2)).boundary M) (m + 2),
      ∃ w : singularChain M (m + 2 + 1),
        singularChainBoundary M (m + 2 + 1) w = μ - μ' - v := by
  have := secondCountableTopology_of_halfSpace (M := M) (m + 2)
  obtain ⟨w, hw⟩ := hμ.toOther.exists_sub_boundary_mem_within hμ'.toOther
  set w' := (otherChainEquiv M (m + 2 + 1)).symm w
  let b : singularChain M (m + 2) := singularChainBoundary M (m + 2 + 1) w'
  refine ⟨μ - μ' - b, ?_, w', (sub_sub_cancel (μ - μ') b).symm⟩
  rw [← otherChainEquiv_mem_chainsWithin_iff, map_sub, map_sub]
  convert hw using 2
  exact (otherChainEquiv_boundary w').trans (congrArg (Canon.singularBoundary M (m + 2))
    ((otherChainEquiv M (m + 2 + 1)).apply_symm_apply w))

/-- **A compact oriented four-manifold with boundary whose second homology classes are all cap
classes of relative cocycles with each fundamental cycle has exactly one intersection form.** -/
theorem existsUnique_isHomologyIntersectionForm_halfSpace
    [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) 1 M]
    (o : Orientation (𝓡∂ 4) M)
    (hsurj : ∀ μ : singularChain M (2 + 2), IsFundamentalCycle o μ →
      ∀ x, ∃ α : relativeCocycles ℤ M ℤ ((𝓡∂ 4).boundary M) 2,
        IsHomologyIntersectionForm.IsCapClass μ α.1 x) :
    ∃! Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)), IsHomologyIntersectionForm o Q := by
  have := secondCountableTopology_of_halfSpace (M := M) 4
  obtain ⟨μ, hμ⟩ := exists_isFundamentalCycle_halfSpace (m := 2) o
  exact existsUnique_isHomologyIntersectionForm
    (fun μ μ' h h' => IsFundamentalCycle.exists_boundary_eq_sub_sub_halfSpace (m := 2) h h')
    hμ (hsurj μ hμ)

end Manifold
