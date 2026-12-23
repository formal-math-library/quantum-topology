/-
The degenerations theorem at a structure where the curves are generic.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.AngularExists
import Canon.Lemmas.BorderedFloer.Strips.Assembly.AtStructure
import Canon.Lemmas.BorderedFloer.Strips.Compactness.EndKinds
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Degenerations at a generic structure

At a structure where every non-trivial simple curve has weight at least one, the spaces of
tautological maps of index one and two have charts, and each end of the four kinds has a length,
the two clauses of the degenerations theorem hold: compactness and the kinds of breaking follow
from the bound on the weights.

## Main results

* `BorderedFloer.Strips.finite_and_even_ends_of_generic`: the two clauses.
-/

open Set Filter Metric FloerAnalysis HeegaardFloer
open scoped Manifold Topology

noncomputable section

namespace BorderedFloer.Strips

open AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- **The two clauses at a generic structure.** -/
theorem finite_and_even_ends_of_generic (hH : H.IsProvinciallyAdmissible)
    {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U : Set H.Surface} (hU : U ∈ 𝓝 H.puncture)
    (hJ : J ∈ H.structuresSplitOver U)
    (hgen : ∀ V : H.Surface → ℂ, IsAngularField H V → ∀ (a b : H.Generator)
      (σ : List (Finset (Fin (4 * k) × Fin (4 * k)))) (X : Type)
      [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] (Pm Pp E : Set X)
      (u : X → H.Surface) (v : X → ℂ)
      (wX : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
      (m : H.Surface → ℤ), IsSimpleCurve H J a b σ Pm Pp E u v →
      IsTautological H Pm Pp u v wX → H.IsDomain u m → (∀ ρ ∈ σ, ρ.Nonempty) →
      (∃ q, u q ∉ a.1) → 1 ≤ levelWeight H V a b m σ Pm Pp v)
    (hchart : ∀ (x y : H.Generator) (n : H.Surface → ℤ)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (m : ℕ), m = 1 ∨ m = 2 →
      H.embeddedIndex x y n ρs = m → ∀ w : tautMaps H J x y n ρs,
        ∃ Θ : OpenPartialHomeomorph (tautMaps H J x y n ρs) (EuclideanSpace ℝ (Fin m)),
          w ∈ Θ.source)
    (hend : ∀ {G : Type} [MetricSpace G] (e : SymmetricProductSpace H.Surface H.genus → G),
      Topology.IsEmbedding e → ∀ (x y : H.Generator) (n : H.Surface → ℤ)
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
    (x y : {a : Set H.Surface // H.IsGenerator a}) (n : H.Surface → ℤ)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (hne : ∀ ρ ∈ ρs, ρ.Nonempty)
    (hm : IsStronglyBoundaryMonotone Z (H.occupied x) ρs) :
    (H.embeddedIndex x y n ρs = 1 → (H.imageModuliSpace J x y n ρs).Finite) ∧
      (H.embeddedIndex x y n ρs = 2 →
        ((H.imageStoryEnds J x y n ρs).Finite ∧ (H.imageJoinEnds J x y n ρs).Finite ∧
          (H.imageShuffleEnds J x y n ρs).Finite ∧ (H.imageCollisionEnds J x y n ρs).Finite) ∧
        Even ((H.imageStoryEnds J x y n ρs).ncard + (H.imageJoinEnds J x y n ρs).ncard +
          (H.imageShuffleEnds J x y n ρs).ncard + (H.imageCollisionEnds J x y n ρs).ncard)) := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have : CompactSpace (SymmetricProductSpace H.Surface H.genus) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have := secondCountableTopology_symmetricProduct (H := H)
  let : MetricSpace (SymmetricProductSpace H.Surface H.genus) :=
    TopologicalSpace.metrizableSpaceMetric _
  obtain ⟨V, hV⟩ := Adjunction.exists_isAngularField H
  exact finite_and_even_ends_of_stories hH hU hJ (e := id) continuous_id Function.injective_id
    hchart
    (fun x y n ρs _ _ hi => exists_translate_tendsto_of_index_one hU hJ hV continuous_id
      Function.injective_id (hgen V hV) x y n ρs hi)
    (hend id Topology.IsEmbedding.id) heast
    (fun x y n ρs _ _ hi => exists_end_of_index_two hU hJ hV continuous_id Function.injective_id
      (hgen V hV) x y n ρs hi)
    x y n ρs hne hm

end BorderedFloer.Strips
