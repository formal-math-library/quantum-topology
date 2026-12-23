/-
The cup product pairing of a closed oriented manifold and direct sums of subspaces of the
first cohomology of a disjoint union.
-/
import Canon.Bordism.DisjointUnion
import Canon.Manifold.FundamentalCycle
import Canon.AlgebraicTopology.CochainCup
import Canon.AlgebraicTopology.SingularCohomology

/-!
# The cup product pairing of a closed oriented manifold

A closed oriented manifold `M` of dimension `p + q` carries the pairing
`(a, b) ↦ ⟨a ∪ b, [M]⟩` of its cohomology of degree `p` with its cohomology of degree `q`.  In
dimension `2k` and for `p = q = k` it is a bilinear form on the cohomology of degree `k`, which
over the integers induces the intersection form on the cohomology modulo torsion.
For a surface, and real coefficients, it is an alternating non-degenerate form on
the first cohomology, and the Lagrangian subspaces for it are the additional structure put on
surfaces by Walker, Turaev and Blanchet, Costantino, Geer and Patureau-Mirand in order to
resolve the framing anomaly of the quantum invariants of 3-manifolds.

Homology classes of a closed oriented surface are replaced here by their Poincaré dual cohomology
classes: the first real homology with the intersection form is the first real cohomology with the
form `(a, b) ↦ ⟨a ∪ b, [S]⟩`.

## Main definitions

* `BordismB.ClosedOrientedManifold.IsCupPairing M R β`: `β` is the pairing
  `(a, b) ↦ ⟨a ∪ b, [M]⟩` of `H^p(M; R)` with `H^q(M; R)`, for `M` of dimension `p + q`.
* `BordismB.sumLagrangian L L'`: the direct sum of two subspaces, in the cohomology of a disjoint
  union.
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

namespace BordismB

/-- The bilinear map `β` on the cohomology of degrees `p` and `q`, with coefficients in the
commutative ring `R`, of the closed oriented manifold `M` of dimension `p + q` is its **cup
product pairing** `(a, b) ↦ ⟨a ∪ b, [M]⟩`: there is a fundamental cycle `z` of `M` such that the
value of `β` on the classes of a singular `p`-cocycle `φ` and a singular `q`-cocycle `ψ` is the
value on `z` of the cup product of the cochains `φ` and `ψ`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.85.
See more: Miller, Lectures on Algebraic Topology, Theorem 38.8; Friedman, Singular intersection homology
Convention: coefficients in any commutative ring, the usual choice being the integers; a relation: the pairing is given by its values on cocycles and on a fundamental cycle. -/
def ClosedOrientedManifold.IsCupPairing {p q : ℕ} (M : ClosedOrientedManifold (p + q))
    (R : Type*) [CommRing R]
    (β : singularCohomologyB R M.carrier R p →ₗ[R] singularCohomologyB R M.carrier R q →ₗ[R] R) :
    Prop :=
  ∃ z : singularChain M.carrier (p + q), Manifold.IsFundamentalCycle M.orientation z ∧
    ∀ (φ : singularCocyclesB R M.carrier R p) (ψ : singularCocyclesB R M.carrier R q),
      β (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) p q φ.1 ψ.1) z

/-- The subspace of the first real cohomology of a disjoint union `M ⊔ M'` given by subspaces
`L` and `L'` for the two pieces: the classes whose restriction to `M` lies in `L` and whose
restriction to `M'` lies in `L'`.  This is the direct sum `L ⊕ L'`. -/
def sumLagrangian {m : ℕ} {M M' : ClosedOrientedManifold m}
    (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1))
    (L' : Submodule ℝ (singularCohomologyB ℝ M'.carrier ℝ 1)) :
    Submodule ℝ (singularCohomologyB ℝ (M.sum M').carrier ℝ 1) :=
  L.comap (singularCohomologyB.map ℝ ℝ 1
      (⟨Sum.inl, continuous_inl⟩ : C(M.carrier, (M.sum M').carrier))) ⊓
    L'.comap (singularCohomologyB.map ℝ ℝ 1
      (⟨Sum.inr, continuous_inr⟩ : C(M'.carrier, (M.sum M').carrier)))

end BordismB
