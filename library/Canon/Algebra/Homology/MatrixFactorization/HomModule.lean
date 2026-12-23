import Canon.Algebra.Homology.MatrixFactorization.Duplex

/-!
# The module of homomorphisms of matrix factorizations

For matrix factorizations `M`, `N` of the same element `w` of a commutative ring `R`, the
homomorphisms from `M` to `N` are the pairs of linear maps `M⁰ → N⁰`, `M¹ → N¹` commuting with
the differentials. They form an `R`-module `Hom_MF(M, N)` with the componentwise operations.

## Main definitions

* `Duplex.homSubmodule M N`: the compatible pairs, as a submodule of the module of all pairs.
* `Duplex.homModule M N`: the `R`-module `Hom_MF(M, N)`.
-/

universe v u

namespace Duplex

variable {R : Type u} [CommRing R] {w : R}

/-- The pairs `(f₀, f₁)` of `R`-linear maps `f₀ : M⁰ → N⁰` and `f₁ : M¹ → N¹` compatible with
the differentials, `d⁰ ∘ f₀ = f₁ ∘ d⁰` and `d¹ ∘ f₁ = f₀ ∘ d¹`, as a submodule of the module of
all pairs of linear maps with its componentwise operations. -/
def homSubmodule (M N : Duplex.{v} R w) :
    Submodule R ((M.X₀ →ₗ[R] N.X₀) × (M.X₁ →ₗ[R] N.X₁)) where
  carrier := {f | N.d₀ ∘ₗ f.1 = f.2 ∘ₗ M.d₀ ∧ N.d₁ ∘ₗ f.2 = f.1 ∘ₗ M.d₁}
  add_mem' := by
    rintro f g ⟨hf₀, hf₁⟩ ⟨hg₀, hg₁⟩
    constructor
    · rw [Prod.fst_add, Prod.snd_add, LinearMap.comp_add, LinearMap.add_comp, hf₀, hg₀]
    · rw [Prod.fst_add, Prod.snd_add, LinearMap.comp_add, LinearMap.add_comp, hf₁, hg₁]
  zero_mem' := by
    constructor
    · rw [Prod.fst_zero, Prod.snd_zero, LinearMap.comp_zero, LinearMap.zero_comp]
    · rw [Prod.fst_zero, Prod.snd_zero, LinearMap.comp_zero, LinearMap.zero_comp]
  smul_mem' := by
    rintro a f ⟨hf₀, hf₁⟩
    constructor
    · rw [Prod.smul_fst, Prod.smul_snd, LinearMap.comp_smul, LinearMap.smul_comp, hf₀]
    · rw [Prod.smul_fst, Prod.smul_snd, LinearMap.comp_smul, LinearMap.smul_comp, hf₁]

/-- `Hom_MF(M, N)`, the `R`-module of homomorphisms between two matrix factorizations `M`, `N` of
the same `w : R`. A homomorphism `f : M → N` is a pair of `R`-linear maps `f₀ : M⁰ → N⁰` and
`f₁ : M¹ → N¹` compatible with the differentials, `d⁰ ∘ f₀ = f₁ ∘ d⁰` and `d¹ ∘ f₁ = f₀ ∘ d¹`;
a scalar `a : R` acts by `a • (f₀, f₁) = (a • f₀, a • f₁)`.

The modules `Mⁱ`, `Nⁱ` may be arbitrary `R`-modules; in a matrix factorization in the strict
sense they are free.
See more: khovanov-rozansky-matrix-factorizations-i p.19
See more: khovanov-rozansky-matrix-factorizations-i p.21 -/
def homModule (M N : Duplex.{v} R w) : ModuleCat.{v} R :=
  ModuleCat.of R (homSubmodule M N)

end Duplex
