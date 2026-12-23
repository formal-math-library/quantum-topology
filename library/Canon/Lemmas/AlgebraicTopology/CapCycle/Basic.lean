/-
Cochains on the singular chain complex.
-/
import Canon.Lemmas.Manifold.TorusCubeCycle
import Canon.Lemmas.SingularCohomology.Kronecker
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Cochains on the singular chain complex

* `AlgebraicTopology.singularChainEval_symm_apply`: the value of a cochain on the chain of Mathlib's
  singular chain complex that corresponds to a finitely supported chain.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

universe u v

variable {X : Type u} [TopologicalSpace X]

/-- The value of a cochain on the chain of Mathlib's singular chain complex that corresponds
to a finitely supported chain. -/
theorem singularChainEval_symm_apply {A : Type v} [AddCommGroup A] {n : ℕ}
    (φ : singularCochain X A n) (c : singularChain X n) :
    singularChainEval ℤ n φ ((singularChainLinearEquivFinsupp ℤ X n).symm c) =
      Finsupp.linearCombination ℤ φ c := by
  simp [singularChainEval, Finsupp.linearCombination_apply, Finsupp.lift_apply]

end AlgebraicTopology
