/-
Casson's formula for the Casson invariant through a Heegaard splitting.
-/
import Canon.Casson.Basic
import Canon.Casson.Heegaard
import Canon.Manifold.CompactIsotopy
import Canon.Manifold.Intersection

/-!
# The Casson invariant via Heegaard splittings: statement

* `Casson.heegaard_formula`: for an oriented integral homology sphere, `(-1) ^ g` times the
  intersection number, in the irreducible locus of the representation space of a Heegaard
  surface of genus `g`, of the irreducible loci of the two handlebodies is the same integer for
  all Heegaard splittings and all isotopies, namely twice the Casson invariant.
-/

open scoped Manifold ContDiff

namespace Casson

/-- **The Casson invariant via Heegaard splittings** (Akbulut–McCarthy).  Let `M` be an oriented
integral homology 3-sphere.  There is an integer `n` with the following two properties.

First, a Casson invariant exists, and `n` is twice the Casson invariant of `M`:
`2 * lam M = n` for every Casson invariant `lam`.

Second, let `M` be the union of two handlebodies `H₁` and `H₂` of a genus `g` that meet in a
Heegaard surface, oriented as the boundary of `H₂`, and let `x₀` be a base point on this surface
`H₂ ∩ H₁`.  Write `R*(X)` for the irreducible locus of the `SU(2)`-representation space of the
fundamental group of `X` at `x₀`.

* Restriction to the surface maps `R*(H₁)` and `R*(H₂)` into `R*(H₂ ∩ H₁)`: there are maps
  `r₁ : R*(H₁) → R*(H₂ ∩ H₁)` and `r₂ : R*(H₂) → R*(H₂ ∩ H₁)` sending each class to its
  restriction along the inclusion of the surface.
* `R*(H₁)` and `R*(H₂)` are smooth manifolds of dimension `3 g - 3`, and `R*(H₂ ∩ H₁)` is a
  smooth manifold of dimension `6 g - 6`: trace charts cover them (`SU2Rep.HasTraceCharts`), and
  orientations, diffeomorphisms, transversality and intersection numbers are all taken for the
  smooth structure of these charts.
* The images of `r₁` and `r₂` meet in a compact subset of `R*(H₂ ∩ H₁)`.
* The three manifolds have orientations that follow Casson's conventions.
* There is a compactly supported isotopy `ψ` of `R*(H₂ ∩ H₁)` such that `ψ 1 ∘ r₁` is transverse
  to `r₂`.
* For all orientations following Casson's conventions and every such isotopy `ψ`, the product of
  `(-1) ^ g` and the intersection number of `ψ 1 ∘ r₁` and `r₂` in `R*(H₂ ∩ H₁)` is `n`.

So this product depends neither on the isotopy nor on the Heegaard splitting, and the Casson
invariant of `M` is half of it.

Convention: Σ, which the text writes as ∂H₁ and as ∂H₂, is oriented as ∂H₂. For Σ oriented as ∂H₁ the formula is false in even genus: a trivial handle keeps the intersection number, which is -2λ(M) in every genus.

Catalogue: qt-thm-newst-033
First proved or stated (we believe): Casson (1985), MSRI lectures. -/
theorem heegaard_formula
    (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    ∃ n : ℤ,
      (∃ lam : ∀ (N : Type) [TopologicalSpace N] [T2Space N]
            [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N],
            Manifold.Orientation (𝓡 3) N → Manifold3.IsIntegralHomologySphere (𝓡 3) N → ℤ,
          IsCassonInvariant lam) ∧
      (∀ lam : ∀ (N : Type) [TopologicalSpace N] [T2Space N]
            [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N],
            Manifold.Orientation (𝓡 3) N → Manifold3.IsIntegralHomologySphere (𝓡 3) N → ℤ,
          IsCassonInvariant lam → 2 * lam M o hM = n) ∧
      ∀ (g : ℕ) (H₁ H₂ : Set M) (hs : Manifold3.IsHeegaardSplitting g H₂ H₁),
        ∀ (x₀ : M) (hx₀ : x₀ ∈ H₂ ∩ H₁),
        ∃ (r₁ : SU2Rep.irreducibleLocus (FundamentalGroup ↥H₁ ⟨x₀, hx₀.2⟩) →
              SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₂ ∩ H₁) ⟨x₀, hx₀⟩))
          (r₂ : SU2Rep.irreducibleLocus (FundamentalGroup ↥H₂ ⟨x₀, hx₀.1⟩) →
              SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₂ ∩ H₁) ⟨x₀, hx₀⟩))
          (_ : SU2Rep.HasTraceCharts (FundamentalGroup ↥H₁ ⟨x₀, hx₀.2⟩) (3 * g - 3))
          (_ : SU2Rep.HasTraceCharts (FundamentalGroup ↥H₂ ⟨x₀, hx₀.1⟩) (3 * g - 3))
          (_ : SU2Rep.HasTraceCharts (FundamentalGroup ↥(H₂ ∩ H₁) ⟨x₀, hx₀⟩) (6 * g - 6)),
          (∀ x, SU2Rep.RepSpace.IsRestriction (FundamentalGroup.map
              ⟨Set.inclusion Set.inter_subset_right,
                continuous_inclusion Set.inter_subset_right⟩ ⟨x₀, hx₀⟩) x.1 (r₁ x).1) ∧
          (∀ x, SU2Rep.RepSpace.IsRestriction (FundamentalGroup.map
              ⟨Set.inclusion Set.inter_subset_left,
                continuous_inclusion Set.inter_subset_left⟩ ⟨x₀, hx₀⟩) x.1 (r₂ x).1) ∧
          IsCompact (Set.range r₁ ∩ Set.range r₂) ∧
            (∃ (o₁ : Manifold.Orientation (𝓡 (3 * g - 3))
                (SU2Rep.irreducibleLocus (FundamentalGroup ↥H₁ ⟨x₀, hx₀.2⟩)))
              (o₂ : Manifold.Orientation (𝓡 (3 * g - 3))
                (SU2Rep.irreducibleLocus (FundamentalGroup ↥H₂ ⟨x₀, hx₀.1⟩)))
              (oS : Manifold.Orientation (𝓡 (6 * g - 6))
                (SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₂ ∩ H₁) ⟨x₀, hx₀⟩))),
              IsCassonOrientation g o H₂ H₁ x₀ hx₀ hs o₂ o₁ oS) ∧
            (∃ ψ : ℝ → SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₂ ∩ H₁) ⟨x₀, hx₀⟩)
                  ≃ₘ⟮𝓡 (6 * g - 6), 𝓡 (6 * g - 6)⟯
                  SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₂ ∩ H₁) ⟨x₀, hx₀⟩),
                Manifold.IsCompactlySupportedIsotopy (𝓡 (6 * g - 6)) ψ ∧
                  Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6))
                    (ψ 1 ∘ r₁) r₂) ∧
            ∀ (o₁ : Manifold.Orientation (𝓡 (3 * g - 3))
                (SU2Rep.irreducibleLocus (FundamentalGroup ↥H₁ ⟨x₀, hx₀.2⟩)))
              (o₂ : Manifold.Orientation (𝓡 (3 * g - 3))
                (SU2Rep.irreducibleLocus (FundamentalGroup ↥H₂ ⟨x₀, hx₀.1⟩)))
              (oS : Manifold.Orientation (𝓡 (6 * g - 6))
                (SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₂ ∩ H₁) ⟨x₀, hx₀⟩))),
              IsCassonOrientation g o H₂ H₁ x₀ hx₀ hs o₂ o₁ oS →
              ∀ ψ : ℝ → SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₂ ∩ H₁) ⟨x₀, hx₀⟩)
                  ≃ₘ⟮𝓡 (6 * g - 6), 𝓡 (6 * g - 6)⟯
                  SU2Rep.irreducibleLocus (FundamentalGroup ↥(H₂ ∩ H₁) ⟨x₀, hx₀⟩),
                Manifold.IsCompactlySupportedIsotopy (𝓡 (6 * g - 6)) ψ →
                Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6))
                  (ψ 1 ∘ r₁) r₂ →
                (-1) ^ g * Manifold.intersectionNumber o₁ o₂ oS (ψ 1 ∘ r₁) r₂ = n :=
  sorry

end Casson
