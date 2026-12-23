import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.UnitInterval

noncomputable section

universe u

namespace DijkgraafWitten

variable {M : Type u} [TopologicalSpace M]

/-- The vertices `0, e₀, e₁, e₂` of the standard `3`-simplex in `ℝ³`, in their order: a map
`σ : ℝ³ → M` is read as the singular simplex `t ↦ σ(t₁, t₂, t₃)`, whose vertex `i` is
`σ (tetraVertex i)`.

See more: dijkgraaf-witten-topological-gauge-theories, §6.5, eq. (6.26) and Fig. 2, pdf p. 46.
Catalogue: qt-def-dijkgraaf-witten-partition-function. -/
def tetraVertex : Fin 4 → Fin 3 → ℝ :=
  ![0, Pi.single 0 1, Pi.single 1 1, Pi.single 2 1]

/-- The edge of a continuous `σ : ℝ³ → M` from vertex `i` to vertex `j`: the path
`s ↦ σ((1 - s) vᵢ + s vⱼ)`.

See more: dijkgraaf-witten-topological-gauge-theories, §6.4, prose, pdf p. 43.
Catalogue: qt-def-dijkgraaf-witten-partition-function. -/
def edgePath {σ : (Fin 3 → ℝ) → M} (hσ : Continuous σ) (i j : Fin 4) :
    Path (σ (tetraVertex i)) (σ (tetraVertex j)) where
  toFun s := σ ((1 - (s : ℝ)) • tetraVertex i + (s : ℝ) • tetraVertex j)
  continuous_toFun := hσ.comp (by fun_prop)
  source' := by simp
  target' := by simp

/-- The group element `g_{ij} ∈ π₁(M, x₀)` of the edge of `σ` from vertex `i` to vertex `j`:
the class of `pᵢ · σ|[vᵢ, vⱼ] · pⱼ⁻¹`, where `p x` is the chosen path from `x₀` to `x` (the
source deforms `γ` so that every vertex goes to the base point; the chosen paths do that here).

See more: dijkgraaf-witten-topological-gauge-theories, §6.4, prose, pdf p. 43.
Catalogue: qt-def-dijkgraaf-witten-partition-function. -/
def edgeHolonomy {x₀ : M} (p : ∀ x, Path x₀ x) {σ : (Fin 3 → ℝ) → M} (hσ : Continuous σ)
    (i j : Fin 4) : FundamentalGroup.Concat M x₀ :=
  FundamentalGroup.Concat.mk ((p _).trans ((edgePath hσ i j).trans (p _).symm))

open Classical in
/-- The pairing `⟨ρ^*α, c⟩ = Σ_σ m_σ α(ρ g₀₁(σ), ρ g₁₂(σ), ρ g₂₃(σ))` of a group `3`-cochain
`α : G³ → A` pulled back along `ρ : π₁(M, x₀) → G` with a `3`-chain `c = Σ m_σ σ`, each edge
closed up at `x₀` by the chosen paths `p`; a map `σ` that is not continuous contributes `0`.
The source (6.9) pairs `γ^*α` with the fundamental class `[M]`; this is that pairing read
through (6.25)-(6.26), written additively (the source writes `U(1)` multiplicatively). For a
fundamental cycle `c` of a closed `M` and a cocycle `α` it is meant to be `S(ρ)`; that it does
not depend on `p` or on the cycle is not proved here, and for a general chain or cochain it
depends on both.

See more: dijkgraaf-witten-topological-gauge-theories, §6.2, eq. (6.9), pdf p. 37.
See more: dijkgraaf-witten-topological-gauge-theories, §6.5, eq. (6.25)-(6.26), pdf pp. 45-46.
Catalogue: qt-def-dijkgraaf-witten-partition-function. -/
def chainPairing {x₀ : M} {G A : Type*} [Group G] [AddCommGroup A] (α : (Fin 3 → G) → A)
    (ρ : FundamentalGroup.Concat M x₀ →* G) (p : ∀ x, Path x₀ x)
    (c : ((Fin 3 → ℝ) → M) →₀ ℤ) : A :=
  c.sum fun σ m ↦ if hσ : Continuous σ then
    m • α ![ρ (edgeHolonomy p hσ 0 1), ρ (edgeHolonomy p hσ 1 2), ρ (edgeHolonomy p hσ 2 3)]
  else 0

end DijkgraafWitten
