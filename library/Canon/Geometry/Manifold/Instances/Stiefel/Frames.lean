import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The Stiefel manifold of frames

`StiefelManifold.opens F n` is the Stiefel manifold `V_n(F)` of `n`-frames (linearly independent
ordered `n`-tuples) in a real normed space `F`, recorded with its topology: an open subset of the
`n`-fold product `Fⁿ`.
-/

open TopologicalSpace

namespace StiefelManifold

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ)

/-- The *Stiefel manifold* `V_n(F)` of `n`-frames in a real normed space `F`: the set of ordered
`n`-tuples `(v₁, …, vₙ)` of vectors of `F` that are linearly independent over `ℝ`, as an open
subset of the `n`-fold product `Fⁿ = Fin n → F` with its product topology. Read as a space
(the coercion of `TopologicalSpace.Opens` to a type) it carries the subspace topology. The
source's `V_n(ℝ^{n+k})` is `StiefelManifold.opens (EuclideanSpace ℝ (Fin (n + k))) n`; a normed
space of infinite dimension is allowed.
See more: standard textbooks -/
def opens : Opens (Fin n → F) :=
  ⟨{v | LinearIndependent ℝ v}, isOpen_setOfPred_linearIndependent⟩

end StiefelManifold
