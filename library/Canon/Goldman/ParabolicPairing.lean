/-
The cup product of parabolic cocycles of a surface group relative to the boundary.
-/
import Canon.Goldman.CupPairing

/-!
# The pairing on parabolic cohomology

For a compact oriented surface with boundary loops `ℓ₁, …, ℓᵣ` the relative fundamental class is
carried to a bar chain with boundary `∑ⱼ [ℓⱼ]`, such as the chain of the relation. A cocycle `u` twisted by `Ad ∘ φ` is parabolic
when `u ℓⱼ = ξⱼ - Ad (φ ℓⱼ) ξⱼ` for some `ξⱼ`; two of them pair by the cup product on the chain
and a term at each boundary loop.

## Main definitions

* `Goldman.fanChain`: the triangles of a word, fanned from the base point.
* `Goldman.relatorChain`: the chain of the relation `∏ ⁅aᵢ, bᵢ⁆ ∏ cⱼ = 1`.
* `Goldman.parabolicCupPairing`: the pairing.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Goldman

variable {π : Type*} [Group π]

/-- The bar chain `∑ᵢ (l₁ ⋯ lᵢ₋₁, lᵢ)` of a word. Its boundary is the sum of the letters minus
their product plus `1`. -/
def fanChain (L : List π) : π × π →₀ ℤ :=
  ∑ i : Fin L.length, Finsupp.single ((L.take i).prod, L[i]) 1

/-- The bar chain of the relation `∏ ⁅aᵢ, bᵢ⁆ ∏ cⱼ = 1`: the fan of the word, corrected for
every handle by `(aᵢ, aᵢ⁻¹) + (bᵢ, bᵢ⁻¹) + 2 (1, 1)`. When the relation holds its boundary is
`∑ⱼ [cⱼ]`. -/
def relatorChain {g r : ℕ} (a b : Fin g → π) (c : Fin r → π) : π × π →₀ ℤ :=
  fanChain ((List.ofFn fun i => [a i, b i, (a i)⁻¹, (b i)⁻¹]).flatten ++ List.ofFn c) -
    ∑ i, (Finsupp.single (a i, (a i)⁻¹) 1 + Finsupp.single (b i, (b i)⁻¹) 1 +
      Finsupp.single (1, 1) 2)

/-- The pairing of the parabolic cocycles `u` and `v`, with `u ℓⱼ = ξⱼ - Ad (φ ℓⱼ) ξⱼ`: the cup
product paired by `B` and evaluated on the relative fundamental chain `c`, with the boundary
terms `∑ⱼ B (ξⱼ, v ℓⱼ)`.

See more: standard textbooks
Convention: wider than the source, as any cochains and any `ξ` are allowed: the source's case is parabolic cocycles with `u ℓⱼ = ξⱼ - Ad (φ ℓⱼ) ξⱼ`, where an invariant `B` gives a value that does not depend on the choice of the `ξ`; the cup product is that of `Goldman.cupPairing`. -/
def parabolicCupPairing {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [LieGroup I ∞ G] (B : LinearMap.BilinForm 𝕜 (GroupLieAlgebra I G)) (φ : π →* G)
    (c : π × π →₀ ℤ) {r : ℕ} (ℓ : Fin r → π) (ξ : Fin r → GroupLieAlgebra I G)
    (u v : π → GroupLieAlgebra I G) : 𝕜 :=
  cupPairing I B φ c u v + ∑ j, B (ξ j) (v (ℓ j))

end Goldman
