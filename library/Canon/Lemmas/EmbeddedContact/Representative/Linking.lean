/-
The linking number of the boundaries of two surfaces in `[-1, 1] × M`.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.PushedPoint
import Canon.Lemmas.EmbeddedContact.Ends.Strands
import Canon.Lemmas.EmbeddedContact.Representative.Basic

/-!
# Linking numbers of boundaries

Near their boundaries two surfaces `S` and `S'` in `[-1, 1] × M` as in
`EmbeddedContact.IsBoundedSurface` meet the levels `{1 - x} × M` and `{x - 1} × M` in closed braids
about the closed orbits.  A trivialisation `τ` of the normal bundles of the orbits gives the linking
numbers of these braids.  Those at the height `1` less those at the height `-1` add up to
`l_τ(S, S')`.

## Main definitions

* `EmbeddedContact.IsSlice`: the braid of a surface near an orbit at one height.
* `EmbeddedContact.HasRimLinking`: the linking number of the braids at two boundary circles.
* `EmbeddedContact.HasLinking`: the linking number `l_τ(S, S')`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- In the coordinates `Ψ` near an orbit the points of the surface `S` in the set `N` at the height
`h` form the *closed braid* with the `m` strands `g`, `g (· + 1)`, …, `g (· + m - 1)`. -/
def IsSlice (Ψ : ℝ × ℂ → M) (S : Parametrisation M) (N : Set S.Domain) (h : ℝ) (m : ℕ)
    (g : ℝ → ℂ) : Prop :=
  Continuous g ∧ ∃ z : ℝ → S.Domain, Continuous z ∧ Function.Periodic z m ∧ InjOn z (Ico 0 m) ∧
    range z = {w ∈ N | (S.map w).1 = h} ∧ ∀ θ, (S.map (z θ)).2 = Ψ (θ, g θ)

variable [IsManifold (𝓡 3) ∞ M] (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (ψ : (x : M) → TangentSpace (𝓡 3) x) (S S' : Parametrisation M)

/-- The integer `l` is the *linking number* `l_τ(ζ, ζ')` of the disjoint closed braids `ζ` and `ζ'`
with `m` and `m'` strands that the surfaces `S` and `S'` in `[-1, 1] × M` form about the orbit `C`
near their boundary circles `p` and `p'` at the height `σ`.  In coordinates for the trivialisation
`τ` by `ψ` the strands of `ζ` turn `l` times in all round those of `ζ'` during one turn round the
orbit, which is half the number of crossings, with signs. -/
def HasRimLinking (p : S.Domain) (p' : S'.Domain) (σ : ℤˣ) (C : Set M) (m m' : ℕ) (l : ℤ) : Prop :=
  ∃ (γ : ℝ → M) (T : ℝ) (Ψ : ℝ × ℂ → M), range γ = C ∧ IsDirectedTube α ψ γ T Ψ ∧
    ∃ N ∈ 𝓝[≠] p, ∃ N' ∈ 𝓝[≠] p', ∀ ρ > 0, ∀ᶠ x in 𝓝[>] (0 : ℝ), ∃ g g' : ℝ → ℂ,
      (∀ θ, ‖g θ‖ < ρ ∧ ‖g' θ‖ < ρ) ∧ IsSlice Ψ S N (((σ : ℤ) : ℝ) * (1 - x)) m g ∧
      IsSlice Ψ S' N' (((σ : ℤ) : ℝ) * (1 - x)) m' g' ∧ Ends.HasWinding (fun θ =>
        ∏ i ∈ Finset.range m, ∏ j ∈ Finset.range m', (g (θ + i) - g' (θ + j))) 1 l

open Classical in
/-- The integer `l` is the *linking number* `l_τ(S, S')` of the boundaries of the surfaces `S` and
`S'` in `[-1, 1] × M` for the trivialisation `τ` by `ψ`: the sum of the linking numbers of their
braids about the same orbits at the height `1`, less the sum at the height `-1`. -/
def HasLinking (l : ℤ) : Prop :=
  ∃ (σ : S.Domain → ℤˣ) (C : S.Domain → Set M) (m : S.Domain → ℕ) (σ' : S'.Domain → ℤˣ)
    (C' : S'.Domain → Set M) (m' : S'.Domain → ℕ) (k : S.Domain → S'.Domain → ℤ),
    (∀ p ∈ S.punctures, S.IsRim α p (σ p) (C p) (m p)) ∧
    (∀ p' ∈ S'.punctures, S'.IsRim α p' (σ' p') (C' p') (m' p')) ∧
    (∀ p ∈ S.punctures, ∀ p' ∈ S'.punctures, σ p = σ' p' → C p = C' p' →
      HasRimLinking α ψ S S' p p' (σ p) (C p) (m p) (m' p') (k p p')) ∧
    l = ∑ p ∈ S.punctures, ∑ p' ∈ S'.punctures with σ p = σ' p' ∧ C p = C' p', (σ p : ℤ) * k p p'

end EmbeddedContact
