import Canon.AlgebraicTopology.SingularHomology.Reduced
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Linear.Yoneda

/-!
# Reduced singular cohomology groups in all integer degrees

The reduced cohomology groups `H̃ⁿ(X; M)` of a space `X` are the cohomology groups of the dual
`0 → Hom(R, M) → Hom(C₀(X), M) → Hom(C₁(X), M) → ⋯` of the augmented singular chain complex of
`X`, in which `Hom(R, M)` has degree `-1`.  They are defined here for every integer `n`.

## Main definitions

* `TopCat.reducedCohomology R M X n`: the `R`-module `H̃ⁿ(X; M)`, for `n : ℤ`.
-/

universe u

noncomputable section

open CategoryTheory

namespace TopCat

variable (R : Type u) [CommRing R] (M : ModuleCat.{u} R)

/-- The reduced cohomology group `H̃ⁿ(X; M)` of a space `X` with coefficients in an `R`-module
`M`, for an integer `n`. The augmented singular chain complex of `X` is
`⋯ → C₁(X) → C₀(X) → R → 0`, ending with the augmentation `∑ rᵢ σᵢ ↦ ∑ rᵢ`. Applying
`Hom_R(−, M)` to its terms and maps gives the cochain complex
`0 → Hom(R, M) → Hom(C₀(X), M) → Hom(C₁(X), M) → ⋯`, graded over the integers with `Hom(R, M)`
in degree `-1`, with `Hom(C_k(X), M)` in degree `k ≥ 0` and with zero in the degrees below `-1`.
The group `H̃ⁿ(X; M)` is the cohomology of this cochain complex in degree `n`.

See more: johnson-freyd-classification-topological-orders p.24
Convention: the coefficients are a module `M` over a commutative ring `R`, the chains having coefficients in `R` and the space lying in the universe of `R`; the source's case is `R = ℤ`, where `M` is an abelian group. The source takes `X` nonempty; for the empty space the same complex is used, so that `H̃⁻¹(∅; M)` is isomorphic to `M` and the groups in the other degrees are zero. -/
def reducedCohomology (X : TopCat.{u}) (n : ℤ) : ModuleCat.{u} R :=
  (((((linearYoneda R (ModuleCat.{u} R)).obj M).mapHomologicalComplex _).obj
    (augmentedSingularChainComplex R X).op).extend (ComplexShape.embeddingUpIntGE (-1))).homology n

end TopCat
