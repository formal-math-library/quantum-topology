/-
The degenerations theorem at one structure from charts, compactness and glued ends.
-/
import Canon.Lemmas.BorderedFloer.CountModule.CountedFinite
import Canon.Lemmas.BorderedFloer.Strips.Assembly.Endgame

/-!
# Degenerations at one structure

At a structure for which the spaces of tautological maps of index one and two have charts of
their dimension, sequences in index one have limits up to translation and the orbit spaces of
index two have glued ends of the four kinds, the moduli spaces of index one are finite and the
ends of those of index two are finitely many and evenly many.

## Main results

* `BorderedFloer.Strips.finite_and_even_ends`: the two clauses.
-/

open Set Filter Metric FloerAnalysis HeegaardFloer
open scoped Manifold Topology

noncomputable section

namespace BorderedFloer.Strips

open AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- **The two clauses at one structure.** -/
theorem finite_and_even_ends (hH : H.IsProvinciallyAdmissible)
    {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {V : Set H.Surface} (hV : V ∈ 𝓝 H.puncture)
    (hJ : J ∈ H.structuresSplitOver V)
    (hchart : ∀ (x y : H.Generator) (n : H.Surface → ℤ)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (m : ℕ), m = 1 ∨ m = 2 →
      H.embeddedIndex x y n ρs = m → ∀ w : tautMaps H J x y n ρs,
        ∃ Θ : OpenPartialHomeomorph (tautMaps H J x y n ρs) (EuclideanSpace ℝ (Fin m)),
          w ∈ Θ.source)
    (hcompact : ∀ (x y : H.Generator) (n : H.Surface → ℤ)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))), (∀ ρ ∈ ρs, ρ.Nonempty) →
      IsStronglyBoundaryMonotone Z (H.occupied x) ρs → H.embeddedIndex x y n ρs = 1 →
      ∀ w : ℕ → tautMaps H J x y n ρs, ∃ (φ : ℕ → ℕ) (τ : ℕ → ℝ) (v : tautMaps H J x y n ρs),
        StrictMono φ ∧ Tendsto (fun j => translate (τ j) (w (φ j)).1) atTop (𝓝 v.1))
    (hglued : ∀ (x y : H.Generator) (n : H.Surface → ℤ)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))), (∀ ρ ∈ ρs, ρ.Nonempty) →
      IsStronglyBoundaryMonotone Z (H.occupied x) ρs → H.embeddedIndex x y n ρs = 2 →
      (H.imageStoryEnds J x y n ρs).Finite → (H.imageJoinEnds J x y n ρs).Finite →
      (H.imageShuffleEnds J x y n ρs).Finite → (H.imageCollisionEnds J x y n ρs).Finite →
      (∀ p : Orbits.Space (tautMaps H J x y n ρs),
        ∃ Φ : OpenPartialHomeomorph (Orbits.Space (tautMaps H J x y n ρs)) ℝ, p ∈ Φ.source) →
      ∃ (N : ((H.imageStoryEnds J x y n ρs ⊕ H.imageJoinEnds J x y n ρs) ⊕
          (H.imageShuffleEnds J x y n ρs ⊕ H.imageCollisionEnds J x y n ρs)) → ℝ →
            Set (Orbits.Space (tautMaps H J x y n ρs)))
        (L : ((H.imageStoryEnds J x y n ρs ⊕ H.imageJoinEnds J x y n ρs) ⊕
          (H.imageShuffleEnds J x y n ρs ⊕ H.imageCollisionEnds J x y n ρs)) →
            Orbits.Space (tautMaps H J x y n ρs) → ℝ) (ε₀ : ℝ), GluedEnds N L ε₀)
    (x y : {a : Set H.Surface // H.IsGenerator a}) (n : H.Surface → ℤ)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (hne : ∀ ρ ∈ ρs, ρ.Nonempty)
    (hm : IsStronglyBoundaryMonotone Z (H.occupied x) ρs) :
    (H.embeddedIndex x y n ρs = 1 → (H.imageModuliSpace J x y n ρs).Finite) ∧
      (H.embeddedIndex x y n ρs = 2 →
        ((H.imageStoryEnds J x y n ρs).Finite ∧ (H.imageJoinEnds J x y n ρs).Finite ∧
          (H.imageShuffleEnds J x y n ρs).Finite ∧ (H.imageCollisionEnds J x y n ρs).Finite) ∧
        Even ((H.imageStoryEnds J x y n ρs).ncard + (H.imageJoinEnds J x y n ρs).ncard +
          (H.imageShuffleEnds J x y n ρs).ncard + (H.imageCollisionEnds J x y n ρs).ncard)) := by
  have hfin : ∀ (x y : H.Generator) (n : H.Surface → ℤ)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))),
      (∀ ρ ∈ ρs, ρ.Nonempty) → IsStronglyBoundaryMonotone Z (H.occupied x) ρs →
        H.embeddedIndex x y n ρs = 1 → (H.imageModuliSpace J x y n ρs).Finite :=
    fun x y n ρs hne hm hi => finite_moduliSpace_of_discrete
      (eventually_translate_of_charts (by norm_num [hi])
        (hchart x y n ρs 1 (.inl rfl) (by exact_mod_cast hi)))
      (exists_tendsto_orbits (hcompact x y n ρs hne hm hi))
  refine ⟨hfin x y n ρs hne hm, fun hi => ?_⟩
  have hends := finite_ends hH hV hJ hfin x y n ρs
  have hline := exists_chart_orbits (by norm_num [hi])
    (hchart x y n ρs 2 (.inr rfl) (by exact_mod_cast hi))
  obtain ⟨N, L, ε₀, hG⟩ :=
    hglued x y n ρs hne hm hi hends.1 hends.2.1 hends.2.2.1 hends.2.2.2 hline
  exact ⟨hends, even_ends_of_gluedEnds (by norm_num [hi]) hends.1 hends.2.1 hends.2.2.1
    hends.2.2.2 hline hG⟩

end BorderedFloer.Strips
