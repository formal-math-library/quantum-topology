/-
The degenerations theorem at one structure from charts, compactness and the ends.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.EndsOfStories
import Canon.Lemmas.BorderedFloer.Strips.Assembly.Reduction

/-!
# Degenerations at one structure from the ends

At a structure with charts of the spaces of tautological maps of index one and two, compactness in
index one, an end at each end of the four kinds and breaking of sequences in index two, the two
clauses of the degenerations theorem hold.

## Main results

* `BorderedFloer.Strips.finite_and_even_ends_of_stories`: the two clauses.
-/

open Set Filter Metric FloerAnalysis HeegaardFloer
open scoped Manifold Topology

noncomputable section

namespace BorderedFloer.Strips

open AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {G : Type*} [MetricSpace G] {e : SymmetricProductSpace H.Surface H.genus → G}

/-- **The two clauses at one structure, from the ends.** -/
theorem finite_and_even_ends_of_stories (hH : H.IsProvinciallyAdmissible)
    {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {V : Set H.Surface} (hV : V ∈ 𝓝 H.puncture)
    (hJ : J ∈ H.structuresSplitOver V) (he : Continuous e) (he' : Function.Injective e)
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
    (hend : ∀ (x y : H.Generator) (n : H.Surface → ℤ)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))), (∀ ρ ∈ ρs, ρ.Nonempty) →
      IsStronglyBoundaryMonotone Z (H.occupied x) ρs → H.embeddedIndex x y n ρs = 2 →
      ∀ v N, IsTwoStoryNhds J x y n ρs e v N → ∀ s, ∃ L, Orbits.IsEnd (N s) L)
    (heast : ∀ (x y : H.Generator) (n : H.Surface → ℤ)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))), (∀ ρ ∈ ρs, ρ.Nonempty) →
      IsStronglyBoundaryMonotone Z (H.occupied x) ρs → H.embeddedIndex x y n ρs = 2 →
      ∀ (ρ : List (Finset (Fin (4 * k) × Fin (4 * k)))) (v : tautMaps H J x y n ρ),
      ((∃ l τ, ρ = ρs.set l τ ∧ ((l, τ, H.translates (graph H v.1)) ∈ H.imageJoinEnds J x y n ρs ∨
          (l, τ, H.translates (graph H v.1)) ∈ H.imageShuffleEnds J x y n ρs)) ∨
        ∃ (l : ℕ) (hl : l + 1 < ρs.length),
          ρ = ρs.take l ++ joinChordSets ρs[l] ρs[l + 1] :: ρs.drop (l + 2) ∧
          (l, H.translates (graph H v.1)) ∈ H.imageCollisionEnds J x y n ρs) →
      ∃ N L, Orbits.IsEndAt (M := tautMaps H J x y n ρs) v.1 N L)
    (hbreak : ∀ (x y : H.Generator) (n : H.Surface → ℤ)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))), (∀ ρ ∈ ρs, ρ.Nonempty) →
      IsStronglyBoundaryMonotone Z (H.occupied x) ρs → H.embeddedIndex x y n ρs = 2 →
      ∀ w : ℕ → tautMaps H J x y n ρs,
      (∃ (φ : ℕ → ℕ) (τ : ℕ → ℝ) (v : tautMaps H J x y n ρs), StrictMono φ ∧
        Tendsto (fun j => translate (τ j) (w (φ j)).1) atTop (𝓝 v.1)) ∨
      (∃ (s : H.imageStoryEnds J x y n ρs) (φ : ℕ → ℕ)
        (v₁ v₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
        (n₁ n₂ : H.Surface → ℤ) (ρ₁ ρ₂ : List (Finset (Fin (4 * k) × Fin (4 * k))))
        (z z' z'' : H.Generator) (Q : Fin 3 → SymmetricProductSpace H.Surface H.genus)
        (W : Fin 2 → ℝ × ℝ → SymmetricProductSpace H.Surface H.genus) (c : ℕ → Fin 2 → ℝ),
        StrictMono φ ∧ v₁ ∈ tautMaps H J x z n₁ ρ₁ ∧ v₂ ∈ tautMaps H J z' z'' n₂ ρ₂ ∧
        H.translates (graph H v₁) = s.1.2.2.1 ∧ H.translates (graph H v₂) = s.1.2.2.2 ∧
        IsChainLimit (fun j q => e (stripForm (w (φ j)).1 q)) 2 (e ∘ Q)
          (fun i q => e (W i q)) c ∧
        ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm v₁ q = W 0 q ∧ stripForm v₂ q = W 1 q) ∨
      ∃ (ρ : List (Finset (Fin (4 * k) × Fin (4 * k)))) (v : tautMaps H J x y n ρ)
        (φ : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono φ ∧
        Tendsto (fun j => translate (τ j) (w (φ j)).1) atTop (𝓝 v.1) ∧
        ((∃ l τ', ρ = ρs.set l τ' ∧
            ((l, τ', H.translates (graph H v.1)) ∈ H.imageJoinEnds J x y n ρs ∨
              (l, τ', H.translates (graph H v.1)) ∈ H.imageShuffleEnds J x y n ρs)) ∨
          ∃ (l : ℕ) (hl : l + 1 < ρs.length),
            ρ = ρs.take l ++ joinChordSets ρs[l] ρs[l + 1] :: ρs.drop (l + 2) ∧
            (l, H.translates (graph H v.1)) ∈ H.imageCollisionEnds J x y n ρs))
    (x y : {a : Set H.Surface // H.IsGenerator a}) (n : H.Surface → ℤ)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (hne : ∀ ρ ∈ ρs, ρ.Nonempty)
    (hm : IsStronglyBoundaryMonotone Z (H.occupied x) ρs) :
    (H.embeddedIndex x y n ρs = 1 → (H.imageModuliSpace J x y n ρs).Finite) ∧
      (H.embeddedIndex x y n ρs = 2 →
        ((H.imageStoryEnds J x y n ρs).Finite ∧ (H.imageJoinEnds J x y n ρs).Finite ∧
          (H.imageShuffleEnds J x y n ρs).Finite ∧ (H.imageCollisionEnds J x y n ρs).Finite) ∧
        Even ((H.imageStoryEnds J x y n ρs).ncard + (H.imageJoinEnds J x y n ρs).ncard +
          (H.imageShuffleEnds J x y n ρs).ncard + (H.imageCollisionEnds J x y n ρs).ncard)) :=
  finite_and_even_ends hH hV hJ hchart hcompact
    (fun x y n ρs hne hm hi h₁ h₂ h₃ h₄ _ => exists_gluedEnds_of_stories hm hne he he' h₁ h₂ h₃ h₄
      (heast x y n ρs hne hm hi) (hend x y n ρs hne hm hi)
      (hbreak x y n ρs hne hm hi)) x y n ρs hne hm

end BorderedFloer.Strips
