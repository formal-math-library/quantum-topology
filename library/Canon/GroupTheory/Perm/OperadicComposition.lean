import Mathlib.Algebra.BigOperators.Fin

/-!
# Operadic composition of symmetric groups

The block composition `σ ∘ (τ₁, …, τₙ)` of a permutation `σ` of `n` letters with permutations
`τᵢ` of `mᵢ` letters, a permutation of `m₁ + ⋯ + mₙ` letters.
-/

namespace Equiv.Perm

/-- The operadic (block) composition `σ ∘ (τ₁, …, τₙ)` of `σ ∈ Σₙ` with `τᵢ ∈ Σ_{mᵢ}`, a
permutation of `M = m₁ + ⋯ + mₙ` letters. The `M` letters fall into `n` consecutive blocks, the
`i`-th one of size `mᵢ` and starting after `pᵢ = m₁ + ⋯ + mᵢ₋₁` letters. With `qᵢ` the sum of the
`mⱼ` over the `j` such that `σ j < σ i`, the composition sends the `k`-th letter `pᵢ + k` of the
`i`-th block to `qᵢ + τᵢ k`: each `τᵢ` reorders the letters of the `i`-th block, and `σ` moves the
blocks, each kept intact.

See more: standard textbooks
Convention: letters and blocks are numbered from `0`, so `Fin k` stands for `{1, …, k}` and the `k`-th letter of block `i` is `finSigmaFinEquiv ⟨i, k⟩`. -/
def operadicComp {n : ℕ} (m : Fin n → ℕ) (σ : Perm (Fin n)) (τ : ∀ i, Perm (Fin (m i))) :
    Perm (Fin (∑ i, m i)) :=
  finSigmaFinEquiv.symm.trans <| (Equiv.sigmaCongrRight τ).trans <|
    (Equiv.sigmaCongrLeft (β := fun i => Fin (m i)) σ.symm).symm.trans <|
      finSigmaFinEquiv.trans (finCongr (Equiv.sum_comp σ.symm m))

end Equiv.Perm
