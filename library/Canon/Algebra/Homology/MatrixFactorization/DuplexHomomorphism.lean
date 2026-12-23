import Canon.Algebra.Homology.MatrixFactorization.Duplex

/-!
# Homomorphisms of duplexes

For `(R, w)`-duplexes `M` and `N`, `Duplex.IsHomomorphism M N f₀ f₁` says that the pair of
`R`-module homomorphisms `f₀ : M⁰ → N⁰` and `f₁ : M¹ → N¹` is a homomorphism of duplexes from
`M` to `N`: it commutes with the two structure maps.
-/

universe v u

namespace Duplex

variable {R : Type u} [CommRing R] {w : R}

/-- The pair of `R`-module homomorphisms `f₀ : M⁰ → N⁰` and `f₁ : M¹ → N¹` is a homomorphism of
`(R, w)`-duplexes from `M` to `N`: with `d⁰ : M⁰ → M¹` and `d¹ : M¹ → M⁰` the structure maps of
`M`, and likewise for `N`, it satisfies `f₁ ∘ d⁰_M = d⁰_N ∘ f₀`, as maps `M⁰ → N¹`, and
`f₀ ∘ d¹_M = d¹_N ∘ f₁`, as maps `M¹ → N⁰`.

See more: khovanov-rozansky-matrix-factorizations-i p.14 -/
def IsHomomorphism (M N : Duplex.{v} R w) (f₀ : M.X₀ →ₗ[R] N.X₀) (f₁ : M.X₁ →ₗ[R] N.X₁) : Prop :=
  f₁ ∘ₗ M.d₀ = N.d₀ ∘ₗ f₀ ∧ f₀ ∘ₗ M.d₁ = N.d₁ ∘ₗ f₁

end Duplex
