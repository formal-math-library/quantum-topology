import Canon.Algebra.Homology.MatrixFactorization.KoszulFactorization

/-!
# Homologically regular pairs

Let `R` be a commutative ring, `w ∈ R` and `M` an `(R, w)`-duplex. For sequences
`a = (a₁, …, a_m)` and `b = (b₁, …, b_m)` of elements of `R` with `∑ᵢ aᵢ bᵢ = -w`, the tensor
product `M ⊗ {a, b}` of `M` with the Koszul factorization of the pair is a 2-periodic complex.
The pair `(a, b)` is homologically `M`-regular when its cohomology `H⁰` is not zero and its
cohomology `H¹` is zero (`Duplex.IsHomologicallyRegular`).
-/

namespace Duplex

universe u

variable {R : Type u} [CommRing R]

/-- A pair `(a, b)` of sequences `a = (a₁, …, a_m)`, `b = (b₁, …, b_m)` of elements of `R` is
homologically `M`-regular, for an `(R, w)`-duplex `M`, if `∑ᵢ aᵢ bᵢ = -w`, so that the tensor
product `M ⊗ {a, b}` of `M` with the Koszul factorization `{a, b}` is a 2-periodic complex
`(M ⊗ {a, b})⁰ → (M ⊗ {a, b})¹ → (M ⊗ {a, b})⁰`, and if moreover `H⁰(M ⊗ {a, b}) ≠ 0` and
`H¹(M ⊗ {a, b}) = 0`: the kernel of the first map is not contained in the image of the second
map, and the kernel of the second map is contained in the image of the first map.

For an `R`-module `P`, a pair is homologically `P`-regular if it is homologically regular for
the duplex `P → 0 → P` with potential `0`.

See more: khovanov-rozansky-matrix-factorizations-i p.16 -/
def IsHomologicallyRegular {w : R} (M : Duplex.{u} R w) {m : ℕ} (a b : Fin m → R) : Prop :=
  ∃ h : w + ∑ i, a i * b i = 0,
    ¬ LinearMap.ker (M.tensorProduct (koszulFactorization m a b) h).d₀ ≤
        LinearMap.range (M.tensorProduct (koszulFactorization m a b) h).d₁ ∧
      LinearMap.ker (M.tensorProduct (koszulFactorization m a b) h).d₁ ≤
        LinearMap.range (M.tensorProduct (koszulFactorization m a b) h).d₀

end Duplex
