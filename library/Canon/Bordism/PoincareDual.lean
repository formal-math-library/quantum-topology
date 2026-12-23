import Canon.AlgebraicTopology.CochainCup
import Canon.AlgebraicTopology.SingularChainComplex
import Canon.AlgebraicTopology.SingularCohomology.Kronecker
import Canon.Bordism.Basic
import Canon.Manifold.FundamentalCycle

/-!
# The Poincaré dual of a cohomology class of a closed oriented manifold

Let `M` be a closed oriented manifold of dimension `n`, with fundamental class
`[M] ∈ H_n(M; ℤ)`.  The Poincaré dual `PD(γ) ∈ H_{n-p}(M; ℤ)` of a cohomology class
`γ ∈ H^p(M; ℤ)` is the cap product `γ ∩ [M]`: the class of the cycle `α ∩ μ`, for a cocycle `α`
representing `γ` and a fundamental cycle `μ` of `M`.

## Main definitions

* `BordismB.ClosedOrientedManifold.IsPoincareDual M γ y`: the homology class `y` is the Poincaré
  dual of the cohomology class `γ` of the closed oriented manifold `M`.

## Implementation notes

The cap product of a cocycle `α` with a chain `μ` is given by its values: it is the chain on
which every cochain `φ` takes the value of the cup product `φ ∪ α` on `μ`.  The dual is given by
a relation, as a fundamental cycle and a cocycle are chosen in forming it; for each class `γ`
exactly one class `y` satisfies the relation (`Canon.Lemmas.Bordism.PoincareDual`).
-/

open CategoryTheory AlgebraicTopology

namespace BordismB

/-- The homology class `y ∈ H_q(M; ℤ)` is the **Poincaré dual** `PD(γ)` of the cohomology class
`γ ∈ H^p(M; ℤ)` of the closed oriented manifold `M` of dimension `n = q + p`: the cap product
`γ ∩ [M]` of `γ` with the fundamental class of `M`.  In full, there are a fundamental cycle `μ`
of `M`, a singular cocycle `α` representing `γ` and a singular cycle `c` representing `y` such
that `c` is the cap product `α ∩ μ`: every integral `q`-cochain `φ` takes on `c` the value of
the cup product `φ ∪ α` on `μ`.

See more: thurston-gt3m-notes p.142
Convention: integer coefficients; the cap product is the one adjoint to the cup product on the right, ⟨φ, γ ∩ μ⟩ = ⟨φ ∪ γ, μ⟩ for the fundamental class μ, which evaluates a cocycle on back faces; a relation, satisfied by exactly one class for each γ; the dimension n is written q + p. -/
def ClosedOrientedManifold.IsPoincareDual {q p : ℕ} (M : ClosedOrientedManifold (q + p))
    (γ : singularCohomologyB ℤ M.carrier ℤ p)
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M.carrier)) : Prop :=
  ∃ (μ : singularChain M.carrier (q + p)) (α : singularCocyclesB ℤ M.carrier ℤ p)
    (c : (singularChainComplexB ℤ M.carrier).cycles q),
    Manifold.IsFundamentalCycle M.orientation μ ∧ Submodule.Quotient.mk α = γ ∧
      (∀ φ : singularCochain M.carrier ℤ q,
        singularChainEval ℤ q φ (((singularChainComplexB ℤ M.carrier).iCycles q).hom c) =
          Finsupp.linearCombination ℤ
            (cochainCup (LinearMap.mul ℤ ℤ) q p φ (α : singularCochain M.carrier ℤ p)) μ) ∧
      ((singularChainComplexB ℤ M.carrier).homologyπ q).hom c = y

end BordismB
