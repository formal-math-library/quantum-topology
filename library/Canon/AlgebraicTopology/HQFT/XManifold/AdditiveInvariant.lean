import Canon.AlgebraicTopology.HQFT.Basic

universe u v

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

namespace XCobordism

/-- An integer-valued additive invariant of `(n+1)`-dimensional X-cobordisms: invariant under
X-homeomorphisms and under homotopies of the characteristic map (fixing base points), and
additive under gluing and under disjoint union.  The source names only gluing.  Disjoint unions are
added because the source uses these invariants to rescale a theory, and the rescaled assignment
respects disjoint unions only if the invariant is additive under them.
See more: Turaev, HQFTs in dimension 2 and group algebras, §1.4, unnumbered.
Catalogue: qt-def-additive-invariant-of-x-cobordisms. -/
structure IsAdditiveInvariant (ρ : XCobordism.{u} X x n → ℤ) : Prop where
  xHomeomorph : ∀ W W', W.XHomeomorph W' → ρ W = ρ W'
  homotopy : ∀ (W : XCobordism.{u} X x n) (g : C(W.W, X))
    (h₀ : ∀ p ∈ W.base₀.basepoints, g (W.incl₀ p) = x)
    (h₁ : ∀ p ∈ W.base₁.basepoints, g (W.incl₁ p) = x), W.charMap.HomotopicRel g W.basepoints →
    ρ { W with charMap := g, charMap_basepoint₀ := h₀, charMap_basepoint₁ := h₁ } = ρ W
  additive : ∀ W₀ W₁ W f, Gluing W₀ W₁ W f → ρ W = ρ W₀ + ρ W₁
  disjointUnion : ∀ W₁ W₂ W, DisjointUnion W₁ W₂ W → ρ W = ρ W₁ + ρ W₂

end XCobordism

end HQFT
