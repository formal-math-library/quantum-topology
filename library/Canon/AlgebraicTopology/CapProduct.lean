/-
The cap product of an integral cohomology class with a homology class.
-/
import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.AlgebraicTopology.SingularCohomology
import Canon.Lemmas.AlgebraicTopology.CapClass

/-!
# The cap product in singular homology

The cap product `H^q(X) × H_{p+q}(X) → H_p(X)` with integer coefficients sends the classes of a
cocycle `α` and of a cycle `μ` to the class of the cycle `α ∩ μ`.

## Main definitions

* `AlgebraicTopology.IsCapProduct γ w y`: the class `y` is the cap product `γ ∩ w`.
-/

open CategoryTheory

universe u

namespace AlgebraicTopology

/-- The homology class `y ∈ H_p(X; ℤ)` is the **cap product** `γ ∩ w` of the cohomology class
`γ ∈ H^q(X; ℤ)` with the homology class `w ∈ H_{p+q}(X; ℤ)`: it is the class of the cap product
`α ∩ μ` of a cocycle `α` representing `γ` and a cycle `μ` representing `w`, where a simplex goes
to its front `p`-face weighted by the value of `α` on its back `q`-face.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.75.
See more: Sossinsky, Topology-2, 10.3
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.76.
See more: Cohen, Bundles, Homotopy, and Manifolds; Powell, Algebraic Topology IV, Lemma 29.8; Boardman,
Graded Algebra
Convention: integer coefficients and a relation, satisfied by exactly one class y for given γ and w; cochains evaluate on back faces. -/
def IsCapProduct {X : Type u} [TopologicalSpace X] {p q : ℕ} (γ : singularCohomologyB ℤ X ℤ q)
    (w : (singularHomologyB ℤ (p + q)).obj (TopCat.of X))
    (y : (singularHomologyB ℤ p).obj (TopCat.of X)) : Prop :=
  ∃ (α : singularCocyclesB ℤ X ℤ q) (c : (singularChainComplexB ℤ X).cycles (p + q)),
    Submodule.Quotient.mk α = γ ∧ ((singularChainComplexB ℤ X).homologyπ (p + q)).hom c = w ∧
    y = cycleClass ℤ (singularChainComplexB ℤ X) p
      ((singularChainLinearEquivFinsupp ℤ X p).symm
        (capChain p q (p + q) (α : singularCochain X ℤ q)
          (singularChainLinearEquivFinsupp ℤ X (p + q)
            (((singularChainComplexB ℤ X).iCycles (p + q)).hom c))))

end AlgebraicTopology
