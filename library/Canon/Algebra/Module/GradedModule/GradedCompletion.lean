import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Submodule.Defs

/-!
# The graded completion of a graded vector space

For a graded vector space `A = ⨁ᵢ Aᵢ` over a field, with pieces indexed by the natural numbers,
the graded completion `Â` is the product `∏ᵢ Aᵢ` of the pieces: its elements are the sequences
`(a₀, a₁, a₂, …)` with `aᵢ ∈ Aᵢ`, of which infinitely many terms may be nonzero.

## Main definitions

* `DirectSum.GradedCompletion 𝒜`: the graded completion of the graded vector space with pieces
  `𝒜 i`.

The inclusion `DirectSum.GradedCompletion.of` of the graded space is in
`Canon.Algebra.Module.GradedModule.FilteredVectorSpace`. The product of the completion of a graded
algebra and the coproduct of the completion of a graded coalgebra are in
`Canon.Algebra.Module.GradedModule.GradedCompletion.Operations`.
-/

universe u v

namespace DirectSum

variable {K : Type u} {A : Type v} [Field K] [AddCommGroup A] [Module K A]
  (𝒜 : ℕ → Submodule K A)

/-- The graded completion `Â = ∏ᵢ Aᵢ` of a graded vector space `A = ⨁ᵢ Aᵢ` with pieces `𝒜 i`: the
sequences `(a₀, a₁, a₂, …)` with `aᵢ ∈ 𝒜 i` for every `i`, added and multiplied by scalars
componentwise. It is not given a grading. When `A` is a graded algebra its product is
`DirectSum.GradedCompletion.mul`, with `(ab)ₙ = ∑_{p+q=n} a_p b_q`, and when `A` is a graded
coalgebra its coproduct is `DirectSum.GradedCompletion.comul`, with `(δ̂ a)ₙ = δ(aₙ)`. -/
abbrev GradedCompletion : Type v := (i : ℕ) → 𝒜 i

end DirectSum
