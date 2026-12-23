/-
Graded homomorphisms of a given degree between graded modules.
-/
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.SetLike.Basic

/-!
# Graded homomorphisms of degree `i`

Let `M` and `N` be modules over a ring `R`, with graded components `ℳ j` and `𝒩 j` indexed by the
integers `j`.  A homomorphism `α : M →ₗ[R] N` is graded of degree `i` when it carries each
component `ℳ j` into the component `𝒩 (i + j)`.  The graded homomorphisms of degree zero are the
degree preserving ones.

## Main definitions

* `LinearMap.IsGradedOfDegree`: the homomorphism `α` is graded of degree `i`.
-/

namespace LinearMap

variable {R M N σM σN : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [SetLike σM M] [SetLike σN N]

/-- A homomorphism `α : M →ₗ[R] N` of `R`-modules whose graded components are `ℳ j` and `𝒩 j`,
for integers `j`, is a graded homomorphism of degree `i` when, for every integer `j`, the image
of `ℳ j` under `α` lies in `𝒩 (i + j)`.

See more: lauda-vazirani-crystals p.11
See more: lauda-vazirani-crystals p.11
Convention: the condition uses the two families of components alone, so it is stated for any two families `ℳ` and `𝒩` of subobjects indexed by the integers; in the source `R` is a graded ring and `ℳ`, `𝒩` are the gradings of two graded `R`-modules. -/
def IsGradedOfDegree (ℳ : ℤ → σM) (𝒩 : ℤ → σN) (i : ℤ) (α : M →ₗ[R] N) : Prop :=
  ∀ j : ℤ, ∀ m ∈ ℳ j, α m ∈ 𝒩 (i + j)

end LinearMap
