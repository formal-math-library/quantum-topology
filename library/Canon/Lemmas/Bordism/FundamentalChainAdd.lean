/-
A fundamental chain of a bordism plus a boundary is a fundamental chain.
-/
import Canon.Bordism.FundamentalChain
import Canon.Lemmas.FiniteGauge.Amplitude

/-!
# Fundamental chains that differ by a boundary

Adding the boundary of a chain to a fundamental chain of a bordism gives a fundamental chain
between the same cycles of the ends, and the chain is a chain from the first to the second.

## Main definitions

* `BordismB.FundamentalChain.addBoundary y a`: the fundamental chain `y + ∂a`.
* `BordismB.FundamentalChain.chainBetweenAddBoundary y a`: the chain `a`, from `y` to `y + ∂a`.
-/

open AlgebraicTopology

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N} {y₀ : FundamentalCycle M}
  {y₁ : FundamentalCycle N}

/-- The fundamental chain `y + ∂a`, for a fundamental chain `y` of a bordism and a singular
chain `a` one dimension higher. -/
def FundamentalChain.addBoundary (y : W.FundamentalChain y₀ y₁)
    (a : singularChain W.carrier (m + 2)) : W.FundamentalChain y₀ y₁ where
  chain := HAdd.hAdd (β := singularChain W.carrier (m + 1)) y.chain
    (singularChainBoundary W.carrier (m + 2) a)
  boundary_eq := by
    have h : singularChainBoundary W.carrier (m + 1)
        (HAdd.hAdd (β := singularChain W.carrier (m + 1)) y.chain
          (singularChainBoundary W.carrier (m + 2) a)) =
        singularChainBoundary W.carrier (m + 1) y.chain := by
      rw [map_add, singularChainBoundary_singularChainBoundary, add_zero]
    exact h.trans y.boundary_eq
  isFundamentalCycle := y.isFundamentalCycle.add_boundary a rfl

/-- The chain of the fundamental chain `y + ∂a`. -/
@[simp]
theorem FundamentalChain.addBoundary_chain (y : W.FundamentalChain y₀ y₁)
    (a : singularChain W.carrier (m + 2)) :
    (y.addBoundary a).chain = HAdd.hAdd (β := singularChain W.carrier (m + 1)) y.chain
      (singularChainBoundary W.carrier (m + 2) a) :=
  rfl

/-- The chain `a`, as a chain from the fundamental chain `y` to the fundamental chain
`y + ∂a`. -/
def FundamentalChain.chainBetweenAddBoundary (y : W.FundamentalChain y₀ y₁)
    (a : singularChain W.carrier (m + 2)) : ChainBetween y.chain (y.addBoundary a).chain where
  chain := a
  boundary_eq := (add_sub_cancel_left _ _).symm

/-- The chain of `y.chainBetweenAddBoundary a` is `a`. -/
@[simp]
theorem FundamentalChain.chainBetweenAddBoundary_chain (y : W.FundamentalChain y₀ y₁)
    (a : singularChain W.carrier (m + 2)) : (y.chainBetweenAddBoundary a).chain = a :=
  rfl

end BordismB
