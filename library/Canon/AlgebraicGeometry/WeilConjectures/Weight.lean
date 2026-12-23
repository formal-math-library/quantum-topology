import Canon.LinearAlgebra.SymplecticGroup.Similitude
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Charpoly.Basic

open Polynomial

universe v

section WeilNumber

variable {K : Type*} [Field K] [CharZero K]

/-- `α` is a Weil number of weight `w` relative to `q`: `α` is algebraic over `ℚ` and every
complex conjugate of `α` has absolute value `q ^ (w / 2)`. The complex conjugates are the
complex roots of the minimal polynomial of `α` over `ℚ`, equivalently the images of `α` under
the embeddings `ℚ(α) → ℂ`.
See more: scholze-perfectoid-spaces, Conjecture 1.13, unnumbered clause.
Catalogue: nt-def-weil-number-3. -/
def IsWeilNumber (q : ℕ) (w : ℤ) (α : K) : Prop :=
  IsAlgebraic ℚ α ∧
    ∀ β : ℂ, aeval β (minpoly ℚ α) = 0 → ‖β‖ = (q : ℝ) ^ ((w : ℝ) / 2)

/-- The Riemann hypothesis condition of the Weil conjectures, for a family of endomorphisms
`F i` of finite-dimensional `K`-spaces `H i`, `i ∈ ℕ`. For `X / 𝔽_p` projective smooth, take
`K = ℚ_ℓ`, `q = p` and `F i = F^*` on `H^i(X̄, ℚ_ℓ)`. The condition is that every eigenvalue of
`F i` (every root in `K̄` of its characteristic polynomial) is integral over `ℤ` and is a Weil
number of weight `i` for `q` (`IsWeilNumber q i α`): its conjugates have absolute value
`q ^ (i / 2)`.
See more: deligne-bourbaki-355, §5, p. 30, prose, unnumbered.
Catalogue: nt-def-weil-conjectures-riemann-hypothesis-for-varieties-over-finit. -/
def WeilRiemannHypothesis (q : ℕ) (H : ℕ → Type v) [∀ i, AddCommGroup (H i)]
    [∀ i, Module K (H i)] [∀ i, FiniteDimensional K (H i)] (F : ∀ i, Module.End K (H i)) :
    Prop :=
  ∀ i, ∀ α ∈ (F i).charpoly.aroots (AlgebraicClosure K), IsIntegral ℤ α ∧ IsWeilNumber q i α

end WeilNumber

namespace Module.End

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The monodromy filtration `(M_k)_{k ∈ ℤ}` of a nilpotent `N`, defined by
`M_k = ∑ im Nʲ ∩ ker Nˡ` over the pairs `(j, l)` with `l ≤ k + j + 1`. Here `N` is the
monodromy operator of an ℓ-adic representation of `G_k`, and `V(-1) = V` as spaces. In a Jordan
block `v, Nv, …, Nᵈv` the vector `Nʲv` has weight `d - 2j`. So for `V` finite-dimensional over a
field this is the unique increasing filtration with `N M_k ⊆ M_{k-2}` and
`Nᵏ : gr_k ≅ gr_{-k}` for `k ≥ 0`.
See more: scholze-perfectoid-spaces, §1, unnumbered (p. 5, before Conjecture 1.13).
Catalogue: nt-def-monodromy-filtration-2. -/
def monodromyFiltration (N : Module.End R V) (k : ℤ) : Submodule R V :=
  ⨆ (j : ℕ) (l : ℕ) (_ : (l : ℤ) ≤ k + j + 1), LinearMap.range (N ^ j) ⊓ LinearMap.ker (N ^ l)

end Module.End
