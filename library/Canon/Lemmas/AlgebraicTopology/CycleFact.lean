/-
Singular cycles as facts: the instances that supply the law `∂y = 0` of a chain.
-/
import Canon.Lemmas.Bordism.Lagrangian

/-!
# Singular cycles as facts

Some constructions take a singular chain `y` together with the law `∂y = 0` as an instance
argument, `Fact (singularChainBoundary X n y = 0)`.  The cycles form a subgroup of the chains and
continuous maps carry cycles to cycles: the instances here supply the law for the zero chain,
for sums and negatives of cycles and for the image of a cycle under a continuous map.
-/

universe u

namespace AlgebraicTopology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- The zero chain is a cycle. -/
instance fact_singularChainBoundary_zero :
    Fact (singularChainBoundary X n (0 : singularChain X n) = 0) :=
  ⟨map_zero _⟩

/-- The sum of two cycles is a cycle. -/
instance fact_singularChainBoundary_add (c c' : singularChain X n)
    [h : Fact (singularChainBoundary X n c = 0)] [h' : Fact (singularChainBoundary X n c' = 0)] :
    Fact (singularChainBoundary X n (c + c') = 0) :=
  ⟨by rw [map_add, h.out, h'.out, add_zero]⟩

/-- The negative of a cycle is a cycle. -/
instance fact_singularChainBoundary_neg (c : singularChain X n)
    [h : Fact (singularChainBoundary X n c = 0)] : Fact (singularChainBoundary X n (-c) = 0) :=
  ⟨by rw [map_neg, h.out, neg_zero]⟩

/-- The image of a cycle under a continuous map is a cycle. -/
instance fact_singularChainBoundary_singularChainPush (f : C(X, Y)) (c : singularChain X n)
    [h : Fact (singularChainBoundary X n c = 0)] :
    Fact (singularChainBoundary Y n (singularChainPush n f c) = 0) :=
  ⟨by rw [singularChainBoundary_singularChainPush, h.out, map_zero]⟩

end AlgebraicTopology
