import Canon.AlgebraicGeometry.Spectral.ZariskiSpectrum.Spectrum.Maps
import Mathlib.RingTheory.Spectrum.Prime.Topology

noncomputable section

universe u

namespace ERingSpectrum

open CategoryTheory TensorProduct

variable {A B : MultiplicativeCohomologyTheory.{u}}

/-- An `A`-module `M` is *flat*: `π₀M` is a flat `π₀A`-module, and for every `n` the map
`πₙA ⊗_{π₀A} π₀M → πₙM`, `a ⊗ x ↦ a · x`, is an isomorphism.
See more: Lurie, A survey of elliptic cohomology, Definition 2.1.
Catalogue: ht-def-flat-ring-map. -/
def ModuleIsFlat (A : MultiplicativeCohomologyTheory.{u}) (M : A.ModuleTheory) : Prop :=
  Module.Flat (A.coeff 0) (M.coeff 0) ∧
    ∀ n : ℤ, ∃ e : A.self.coeff n ⊗[A.coeff 0] M.coeff 0 ≃ₗ[A.coeff 0] M.coeff n,
      ∀ (a : A.self.coeff n) (x : M.coeff 0), e (a ⊗ₜ x) = M.smul _ (add_zero n) a x

/-- A map `φ : A → B` of `E∞`-rings is *flat* if `B`, restricted along `φ`, is flat as an
`A`-module: `π₀B` is flat over `π₀A` and `πₙA ⊗_{π₀A} π₀B ≅ πₙB` for all `n`.
See more: Lurie, A survey of elliptic cohomology, Definition 2.1.
Catalogue: ht-def-flat-ring-map. -/
def HomIsFlat (φ : A ⟶ B) : Prop := ModuleIsFlat A (restrict φ)

/-- The *Zariski spectrum* `Spec A` of an `E∞`-ring `A`: the prime ideals of the commutative ring
`π₀A`, with the Zariski topology, whose basis is the sets `U_f`, `f ∈ π₀A`.
See more: Lurie, A survey of elliptic cohomology, Definition 2.2.
Catalogue: ht-def-spectrum-of-a-ring-spec. -/
abbrev Spec (A : MultiplicativeCohomologyTheory.{u}) : Type u := PrimeSpectrum (A.coeff 0)

/-- The *basic open set* `U_f = {𝔭 | f ∉ 𝔭}` of `Spec A`, `f ∈ π₀A`.
See more: Lurie, A survey of elliptic cohomology, Definition 2.2.
Catalogue: ht-def-spectrum-of-a-ring-spec. -/
abbrev basicOpen (A : MultiplicativeCohomologyTheory.{u}) (f : A.coeff 0) :
    TopologicalSpace.Opens (Spec A) :=
  PrimeSpectrum.basicOpen f

/-- A map `g : A → B` of `E∞`-rings *inverts* `f ∈ π₀A` if `π₀g` carries `f` to a unit of `π₀B`.
See more: Lurie, A survey of elliptic cohomology, §2.2, unnumbered (prose).
Catalogue: ht-con-localization-of-a-ring. -/
def InvertsPi0 (g : A ⟶ B) (f : A.coeff 0) : Prop := IsUnit (pi0Map g f)

/-- `ι : A → L` *exhibits `L` as `A[f⁻¹]`*, the source's characterisation (1):
`π_*A → π_*L` identifies `π_*L` with `(π_*A)[f⁻¹]`, that is, `π₀L = π₀A[f⁻¹]` as rings and
`πₙL = πₙA[f⁻¹]` as `π₀A`-modules for every `n : ℤ`. The clause `pi0` follows from `pi 0`
(`ERingSpectrum.isLocalization_pi0_of_pi`); it is kept so that the ring structure of
`π₀L` is named.
See more: Lurie, A survey of elliptic cohomology, §2.2, unnumbered (prose), characterisation (1).
Catalogue: ht-con-localization-of-a-ring. -/
structure IsLocalization (ι : A ⟶ B) (f : A.coeff 0) : Prop where
  /-- `π₀ι : π₀A → π₀L` is the localization away from `f`. -/
  pi0 : letI := (pi0Map ι).toAlgebra; _root_.IsLocalization.Away f (B.coeff 0)
  /-- `πₙι : πₙA → πₙL` is the localization of the `π₀A`-module `πₙA` away from `f`. -/
  pi (n : ℤ) : IsLocalizedModule.Away f (piMap ι n)

/-- The *localization* `A → A[f⁻¹]` of an `E∞`-ring `A` at `f ∈ π₀A`: an `E∞`-ring with a map
from `A` satisfying characterisation (1). On the shadow, `A[f⁻¹]` is determined only up to `π_*`.
See more: Lurie, A survey of elliptic cohomology, §2.2, unnumbered (prose).
Catalogue: ht-con-localization-of-a-ring. -/
structure Localization (A : MultiplicativeCohomologyTheory.{u}) (f : A.coeff 0) where
  /-- The `E∞`-ring `A[f⁻¹]`. -/
  obj : MultiplicativeCohomologyTheory.{u}
  /-- The map `A → A[f⁻¹]`. -/
  map : A ⟶ obj
  /-- The map satisfies characterisation (1). -/
  isLocalization : IsLocalization map f

/-- An `E∞`-ring `A` is *connective* (Lurie, p. 13). Through the dictionary `πₖA = A⁻ᵏ(∗)`
(p. 14, printed there for modules M) this says that `πₖA` vanishes for `k < 0`; in cohomological
degree, the coefficient group `A.coeff n` is trivial for every `n > 0`.
See more: Lurie, A survey of elliptic cohomology, §2.1, unnumbered (prose).
Catalogue: ht-def-connective-e-ring. -/
def IsConnective (A : MultiplicativeCohomologyTheory.{u}) : Prop :=
  ∀ n : ℤ, 0 < n → Subsingleton (A.coeff n)

/-- A *connective cover* `τ≥0 A → A` of an `E∞`-ring `A`: a map of `E∞`-rings from a connective
`E∞`-ring, bijective on `πₖ` for `k ≥ 0`, so that `πₖ(τ≥0 A) = πₖA` for `k ≥ 0` and `0` for
`k < 0`. On the shadow, `τ≥0 A` is determined only up to `π_*`.
See more: Lurie, A survey of elliptic cohomology, §2.1, unnumbered (prose).
Catalogue: ht-con-connective-cover. -/
structure CoverMap (A : MultiplicativeCohomologyTheory.{u}) where
  /-- The `E∞`-ring `τ≥0 A`. -/
  cover : MultiplicativeCohomologyTheory.{u}
  /-- The map `τ≥0 A → A`. -/
  map : cover ⟶ A
  /-- `πₖ(τ≥0 A) = 0` for `k < 0`. -/
  isConnective : IsConnective cover
  /-- `πₖ(τ≥0 A) → πₖA` is bijective for `k ≥ 0` (cohomological degree `n = -k ≤ 0`). -/
  bijective (n : ℤ) : n ≤ 0 → Function.Bijective (map.toHom.app n (TopCat.of PUnit))

end ERingSpectrum
