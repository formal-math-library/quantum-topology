import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

open TensorProduct DirectSum

section

variable (R : Type*) [CommRing R] (ω M : Type*) [AddCommGroup ω] [Module R ω] [AddCommGroup M]
  [Module R M]

/-- The *twisted power series module* `M[[ω]] = ∏_{n ≥ 0} ω^{⊗n} ⊗_R M` of an `R`-module `M`
twisted by an `R`-module `ω` (invertible in the source): families `(gₙ)ₙ`, `gₙ ∈ ω^{⊗n} ⊗_R M`.
For `ω = R·x` its elements are the formal sums `Σ_{n ≥ 0} cₙ xⁿ` with `cₙ ∈ M`. The `R`-module
structure is componentwise; the degree-`0` component is `R ⊗_R M` with `R = ω^{⊗0}` (Mathlib's
`⨂[R]^0 ω`, spanned by the empty tensor).
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 4.6.14, p. 210.
Catalogue: ht-not-twisted-power-series-module-m-and-the-composition-map-of-pow. -/
abbrev TwistedPowerSeries : Type _ :=
  ∀ n : ℕ, ⨂[R]^n ω ⊗[R] M

end

namespace TwistedPowerSeries

variable {R : Type*} [CommRing R] {ω ω'' M : Type*} [AddCommGroup ω] [Module R ω]
  [AddCommGroup ω''] [Module R ω''] [AddCommGroup M] [Module R M]

/-- The truncation `F_{≤N} = Σ_{1 ≤ b ≤ N} f_b : ω'' → ⨁ₙ ω^{⊗n}` of a map `f : ω'' → R[[ω]]`,
given by its components `f_b : ω'' → ω^{⊗b}`. The constant term `f₀` is left out: the composition
map is defined only when `f₀ = 0`.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 4.6.14, p. 210.
Catalogue: ht-not-twisted-power-series-module-m-and-the-composition-map-of-pow. -/
noncomputable def truncation (f : ∀ n : ℕ, ω'' →ₗ[R] ⨂[R]^n ω) (N : ℕ) :
    ω'' →ₗ[R] ⨁ n, ⨂[R]^n ω :=
  ∑ b ∈ Finset.Icc 1 N, (lof R ℕ (fun n => ⨂[R]^n ω) b).comp (f b)

/-- The map `ω''^{⊗k} → ω^{⊗n}`, `Σ_{n = n₁ + ⋯ + n_k} f_{n₁} ⊗ ⋯ ⊗ f_{n_k}` (all `nᵢ ≥ 1`): the
degree-`n` part of `x₁ ⊗ ⋯ ⊗ x_k ↦ F(x₁) ⋯ F(x_k)` in `⨁ₘ ω^{⊗m}`, with `F` the truncation of `f`
at `n`. For `k = 0` it is `1 ↦ 1` when `n = 0` and `0` otherwise.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 4.6.14, p. 210.
Catalogue: ht-not-twisted-power-series-module-m-and-the-composition-map-of-pow. -/
noncomputable def compositionComponent (f : ∀ n : ℕ, ω'' →ₗ[R] ⨂[R]^n ω) (k n : ℕ) :
    ⨂[R]^k ω'' →ₗ[R] ⨂[R]^n ω :=
  component R ℕ (fun m => ⨂[R]^m ω) n ∘ₗ
    PiTensorProduct.lift (MultilinearMap.mkPiAlgebraFin R k (⨁ m, ⨂[R]^m ω)) ∘ₗ
      PiTensorProduct.map (fun _ => truncation f n)

/-- The *composition map* `λ_M : M[[ω'']] → M[[ω]]`, `g(x'') ↦ (g ∘ f)(x)`, of a map
`f : ω'' → R[[ω]]` with components `fₙ : ω'' → ω^{⊗n}` and `f₀ = 0`:
`λ_{M,n} = Σ_{k ≤ n} Σ_{n = n₁ + ⋯ + n_k} (f_{n₁} ⊗ ⋯ ⊗ f_{n_k} ⊗ id_M) ∘ pr_k`, where
`pr_k : M[[ω'']] → ω''^{⊗k} ⊗_R M` is the projection. The sum over `k` stops at `n` because every
part `nᵢ` of a composition is at least `1`; this is where `f₀ = 0` enters.
See more: Lurie, Elliptic Cohomology II: Orientations, Notation 4.6.14, p. 210.
Catalogue: ht-not-twisted-power-series-module-m-and-the-composition-map-of-pow. -/
noncomputable def compositionMap (f : ∀ n : ℕ, ω'' →ₗ[R] ⨂[R]^n ω) (_hf : f 0 = 0) :
    TwistedPowerSeries R ω'' M →ₗ[R] TwistedPowerSeries R ω M :=
  LinearMap.pi fun n => ∑ k ∈ Finset.range (n + 1),
    (compositionComponent f k n).rTensor M ∘ₗ LinearMap.proj k

end TwistedPowerSeries
