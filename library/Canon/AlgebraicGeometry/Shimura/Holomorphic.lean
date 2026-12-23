import Canon.AlgebraicGeometry.Shimura.AutomorphicBundle
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The complex structure of Shimura varieties

The Shimura domain `X` of `(G, h)` has one complex structure for which the Hodge filtration of
`V_ℂ` varies holomorphically: the map from `X` to the flags of `V_ℂ` is an open embedding into the
`G(ℂ)`-orbit of the flag of `h`. This file says which functions on `X`, and on the sets of complex
points `Sh_K(ℂ)` of the Shimura varieties, are holomorphic, and gives `Sh_K(ℂ)` its topology.

## Main definitions

* `ComplementaryLemmas.ShimuraDatum.ShimuraPoints.topology`: the topology of `Sh_K(ℂ)`.
* `ComplementaryLemmas.ShimuraDatum.IsHolomorphicAt`: holomorphic functions on `X`.
* `ComplementaryLemmas.ShimuraDatum.ShimuraPoints.IsHolomorphicAt`: holomorphic functions on `Sh_K(ℂ)`.
-/

noncomputable section

open TensorProduct LinearMap.GeneralLinearGroup Topology ShimuraDatum
open LinearMap (GeneralLinearGroup)
open scoped IsDedekindDomain.FiniteAdeleRing

namespace ComplementaryLemmas.ShimuraDatum

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : AlgebraicSubgroup ℚ V} {h : HodgeStructure ℚ V}

/-- The topology of `Sh_K(ℂ) = G(ℚ)\X × G(𝔸_f)/K`: the quotient topology of `X × G(𝔸_f)`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.8, p. 129. -/
abbrev ShimuraPoints.topology (K : Subgroup (GeneralLinearGroup 𝔸ᶠ[ℤ, ℚ] (𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] V))) :
    TopologicalSpace (ShimuraPoints G h K) :=
  .coinduced (Quot.mk _ : shimuraDomain G h × G.points 𝔸ᶠ[ℤ, ℚ] → _) inferInstance

/-- The function `f : X → ℂ` is holomorphic at `x`, for the complex structure of `X` in which the
Hodge filtration varies holomorphically: for each `g ∈ G(ℂ)` carrying the filtration of `h` to that
of `x` there is an analytic function `φ` of the matrix entries near `g` with `f(y) = φ(g')` whenever
`g' ∈ G(ℂ)` near `g` carries the filtration of `h` to that of `y ∈ X`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.5, continuation, p. 128. -/
def IsHolomorphicAt (f : shimuraDomain G h → ℂ) (x : shimuraDomain G h) : Prop :=
  ∀ g ∈ G.points ℂ, IsHodgeFrame x.1 h.hodgeActionC g →
    ∃ φ : (Module.Free.ChooseBasisIndex ℚ V × Module.Free.ChooseBasisIndex ℚ V → ℂ) → ℂ,
      AnalyticAt ℂ φ (coord ℂ g) ∧ ∀ᶠ g' in 𝓝 g, g' ∈ G.points ℂ →
        ∀ y : shimuraDomain G h, IsHodgeFrame y.1 h.hodgeActionC g' → f y = φ (coord ℂ g')

/-- The function `f : Sh_K(ℂ) → ℂ` is holomorphic at `s`: for each `a ∈ G(𝔸_f)` its pullback
`y ↦ f([y, a])` to `X` is holomorphic at the `x` with `[x, a] = s`.
See more: Deligne, *Travaux de Shimura* (Sém. Bourbaki 389), 1.8, p. 129. -/
def ShimuraPoints.IsHolomorphicAt {K : Subgroup (GeneralLinearGroup 𝔸ᶠ[ℤ, ℚ] (𝔸ᶠ[ℤ, ℚ] ⊗[ℚ] V))}
    (f : ShimuraPoints G h K → ℂ) (s : ShimuraPoints G h K) : Prop :=
  ∀ (x : shimuraDomain G h) (a : G.points 𝔸ᶠ[ℤ, ℚ]), Quot.mk _ (x, a) = s →
    ShimuraDatum.IsHolomorphicAt (fun y => f (Quot.mk _ (y, a))) x

end ComplementaryLemmas.ShimuraDatum
