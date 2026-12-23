import Canon.AlgebraicTopology.BettiNumber
import Canon.EulerStructure.MaximalAbelianTorsion
import Canon.GroupRing.Filtration
import Canon.Manifold.Orientation
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The maximal abelian torsion of a 3-manifold: statements

Let `M` be an orientable 3-manifold, compact and connected, with boundary a union of tori,
possibly none.  The maximal abelian torsion `τ(M, e, ω) ∈ Q(H₁(M))` lies in `ℤ[H₁(M)]` when
`b₁(M) ≥ 2`, in `(ℤ[H₁(M)])₁` when `b₁(M) = 1` and `∂M ≠ ∅`, and in `(ℤ[H₁(M)])₂` when
`b₁(M) = 1` and `∂M = ∅` (Turaev, Lemma 7.3.1).

A 3-manifold is a type with Mathlib's structure of a smooth manifold modelled on the closed
half-space `EuclideanHalfSpace 3`; its boundary is `(𝓡∂ 3).boundary M`, and the torus is
`Circle × Circle`.
-/

universe u

open scoped Manifold

/-- **Integrality of the maximal abelian torsion** (Turaev, Lemma 7.3.1).  Let `M` be a compact
connected orientable 3-manifold each of whose boundary components is a torus (there may be none),
with a finite CW structure, let `e` be an Euler structure and `ω` a homology orientation of `M`,
and let `H = H₁(M)`.  Then the maximal abelian torsion `τ(M, e, ω)` is a well defined element
`q` of `Q(H)`, and

1. if `b₁(M) ≥ 2`, then `q` lies in the image of `ℤ[H]`;
2. if `b₁(M) = 1` and the boundary of `M` is not empty, then `q ∈ (ℤ[H])₁`;
3. if `b₁(M) = 1` and the boundary of `M` is empty, then `q ∈ (ℤ[H])₂`.

Catalogue: qt-lem-integrality-of-the-maximal-abelian-torsion
First proved or stated (we believe): Turaev (1976), Reidemeister torsion and the Alexander polynomial; Turaev (1997), Torsion invariants of Spin^c-structures on 3-manifolds. -/
theorem Topology.CWComplex.isMaximalAbelianTorsion_mem_fractionFiltration
    {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hbd : ∀ x : (𝓡∂ 3).boundary M, Nonempty (connectedComponent x ≃ₜ Circle × Circle))
    [cw : Topology.CWComplex (Set.univ : Set M)]
    [fin : Topology.CWComplex.Finite (Set.univ : Set M)]
    (e : Topology.CWComplex.EulerStructure M) (ω : AlgebraicTopology.HomologyOrientation M) :
    ∃ q : FractionRing (MonoidAlgebra ℤ (Multiplicative
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))),
      (∀ q', Topology.CWComplex.IsMaximalAbelianTorsion e ω q' ↔ q' = q) ∧
      (2 ≤ AlgebraicTopology.bettiNumber 1 M →
        q ∈ (algebraMap (MonoidAlgebra ℤ (Multiplicative
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))))
          (FractionRing (MonoidAlgebra ℤ (Multiplicative
            (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
              (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))))).range) ∧
      (AlgebraicTopology.bettiNumber 1 M = 1 → ((𝓡∂ 3).boundary M).Nonempty →
        q ∈ GroupRing.fractionFiltration (Multiplicative
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) 1) ∧
      (AlgebraicTopology.bettiNumber 1 M = 1 → (𝓡∂ 3).boundary M = ∅ →
        q ∈ GroupRing.fractionFiltration (Multiplicative
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) 2) :=
  sorry
