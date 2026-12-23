/-
The intersection form of a closed oriented manifold of even dimension, on its integral cohomology
of the middle degree modulo torsion.
-/
import Canon.Bordism.Lagrangian
import Canon.TopManifold.Closed
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# The intersection form on the middle cohomology modulo torsion

Let `M` be a closed topological manifold of dimension `2k`.  An orientation of `M` is given by its
fundamental class: a class of `H_{2k}(M; ℤ)` whose restriction to the local homology at each
point is a generator.  The pairing `(a, b) ↦ ⟨a ∪ b, [M]⟩` of classes in `H^k(M; ℤ)` is integer
valued, so it descends to the free quotient by the torsion subgroup; the resulting bilinear form
is the intersection form of `M`.  No smooth structure is involved.

## Main definitions

* `TopManifold.IsFundamentalCycle z`: the integral singular cycle `z` restricts to a generator of
  the local homology at every point.
* `TopManifold.IsIntersectionForm hM z hz Q`: the bilinear form `Q` on `H^k(M; ℤ) / T` is the
  intersection form of the closed manifold `M` oriented by `z`.
-/

open AlgebraicTopology

namespace TopManifold

/-- The integral chain `z` is a **fundamental cycle** of the space `M` in degree `n`: it has no
boundary, and at every point `x` it generates the local homology `H_n(M, M ∖ {x}; ℤ)`, that is,
each chain `c` with boundary off `x` differs from a multiple `m • z` by a boundary and a chain
off `x`.  For a closed manifold of dimension `n` the local homology groups are infinite cyclic,
so such a cycle is the same as an orientation together with a representative of its fundamental
class. -/
def IsFundamentalCycle {M : Type} [TopologicalSpace M] {n : ℕ} (z : singularChain M n) : Prop :=
  singularChainBoundary M n z = 0 ∧
    ∀ (x : M) (c : singularChain M n),
      singularChainBoundary M n c ∈ singularChainsIn M {x}ᶜ (n - 1) →
        ∃ (m : ℤ) (w : singularChain M (n + 1)) (u : singularChain M n),
          u ∈ singularChainsIn M {x}ᶜ n ∧
            singularChainBoundary M (n + 1) w = c - m • z - u

/-- Let `M` be a closed topological manifold of dimension `2k`, oriented by the fundamental
cycle `z`, and let `T` be the torsion subgroup of `H^k(M; ℤ)`.  The bilinear form `Q` on
`H^k(M; ℤ) / T` is the **intersection form** of `M` when `Q([a], [b]) = ⟨a ∪ b, [M]⟩` for all
classes `a` and `b`, that is, when its value on the classes of two cocycles is the value on `z`
of their cup product.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.85.
See more: Miller, Lectures on Algebraic Topology, Theorem 38.8; Cannas da Silva, Symplectic Geometry,
arXiv:math/0505366; May, A Concise Course in Algebraic Topology
Convention: the orientation is given by a fundamental cycle representing `[M]`; a relation saying that `Q` is the intersection form. -/
def IsIntersectionForm {k : ℕ} {M : Type} [TopologicalSpace M]
    (_hM : IsClosedManifold (k + k) M) (z : singularChain M (k + k)) (_hz : IsFundamentalCycle z)
    (Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ M ℤ k ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ M ℤ k))) : Prop :=
  ∀ φ ψ : singularCocyclesB ℤ M ℤ k,
    Q (Submodule.Quotient.mk (Submodule.Quotient.mk φ))
        (Submodule.Quotient.mk (Submodule.Quotient.mk ψ)) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) k k φ.1 ψ.1) z

end TopManifold
