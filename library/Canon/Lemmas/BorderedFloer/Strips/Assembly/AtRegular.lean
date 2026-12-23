/-
The degenerations theorem where the kernels at the maps of index one move by translation.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.AtGeneric
import Canon.Lemmas.BorderedFloer.Strips.Assembly.Genericity
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleEnds

/-!
# Degenerations at a regular structure

At a structure with the generic conditions the join curve ends and the odd shuffle ends are ends,
so the two clauses of the degenerations theorem need only the lengths of the two-story ends and
the ends at collisions.

## Main results

* `BorderedFloer.Strips.finite_and_even_ends_of_moves`: the two clauses at such a structure.
-/

open scoped Manifold Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

open AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}

/-- **The two clauses at a regular structure.**  Given the lengths of the two-story ends and the
ends at collisions, the generic conditions give finiteness and evenness. -/
theorem finite_and_even_ends_of_moves (hH : H.IsProvinciallyAdmissible) (hVo : IsOpen V)
    (hpV : H.puncture ∈ V) (hVc : closure V ⊆ H.endChart.source) (K : H.structuresSplitOver V)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hgen : ∀ W : H.Surface → ℂ, IsAngularField H W → ∀ (a b : H.Generator)
      (σ : List (Finset (Fin (4 * k) × Fin (4 * k)))) (X : Type)
      [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] (Pm Pp E : Set X)
      (u : X → H.Surface) (v : X → ℂ)
      (wX : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
      (m : H.Surface → ℤ), IsSimpleCurve H (K.1 : H.StructureFamily) a b σ Pm Pp E u v →
      IsTautological H Pm Pp u v wX → H.IsDomain u m → (∀ ρ ∈ σ, ρ.Nonempty) →
      (∃ q, u q ∉ a.1) → 1 ≤ levelWeight H W a b m σ Pm Pp v)
    (hchart : ∀ (x y : H.Generator) (n : H.Surface → ℤ)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (m : ℕ), m = 1 ∨ m = 2 →
      H.embeddedIndex x y n ρs = m → ∀ w : tautMaps H (K.1 : H.StructureFamily) x y n ρs,
        ∃ Θ : OpenPartialHomeomorph (tautMaps H (K.1 : H.StructureFamily) x y n ρs)
          (EuclideanSpace ℝ (Fin m)), w ∈ Θ.source)
    (hmv : ∀ (x y : H.Generator) (n : H.Surface → ℤ)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))), H.embeddedIndex x y n ρs = 1 →
      ∀ w ∈ tautMaps H (K.1 : H.StructureFamily) x y n ρs, MovesByTranslation
        (fun K' : H.structuresSplitOver V => tautMaps H (K'.1 : H.StructureFamily) x y n ρs)
        p K w)
    (hend : ∀ {G : Type} [MetricSpace G] (e : SymmetricProductSpace H.Surface H.genus → G),
      Topology.IsEmbedding e → ∀ (x y : H.Generator) (n : H.Surface → ℤ)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))), (∀ ρ ∈ ρs, ρ.Nonempty) →
      IsStronglyBoundaryMonotone Z (H.occupied x) ρs → H.embeddedIndex x y n ρs = 2 →
      ∀ v N, IsTwoStoryNhds (K.1 : H.StructureFamily) x y n ρs e v N →
        ∀ s, ∃ L, Orbits.IsEnd (N s) L)
    (hcollision : ∀ (x y : H.Generator) (n : H.Surface → ℤ)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))), (∀ ρ ∈ ρs, ρ.Nonempty) →
      IsStronglyBoundaryMonotone Z (H.occupied x) ρs → H.embeddedIndex x y n ρs = 2 →
      ∀ (l : ℕ) (hl : l + 1 < ρs.length)
      (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)),
      w ∈ tautMaps H (K.1 : H.StructureFamily) x y n
        (ρs.take l ++ joinChordSets ρs[l] ρs[l + 1] :: ρs.drop (l + 2)) →
      (l, H.translates (graph H w)) ∈ H.imageCollisionEnds (K.1 : H.StructureFamily) x y n ρs →
      ∃ N L, Orbits.IsEndAt (M := tautMaps H (K.1 : H.StructureFamily) x y n ρs) w N L)
    (x y : {a : Set H.Surface // H.IsGenerator a}) (n : H.Surface → ℤ)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (hne : ∀ ρ ∈ ρs, ρ.Nonempty)
    (hm : IsStronglyBoundaryMonotone Z (H.occupied x) ρs) :
    (H.embeddedIndex x y n ρs = 1 → (H.imageModuliSpace K.1 x y n ρs).Finite) ∧
      (H.embeddedIndex x y n ρs = 2 →
        ((H.imageStoryEnds K.1 x y n ρs).Finite ∧ (H.imageJoinEnds K.1 x y n ρs).Finite ∧
          (H.imageShuffleEnds K.1 x y n ρs).Finite ∧ (H.imageCollisionEnds K.1 x y n ρs).Finite) ∧
        Even ((H.imageStoryEnds K.1 x y n ρs).ncard + (H.imageJoinEnds K.1 x y n ρs).ncard +
          (H.imageShuffleEnds K.1 x y n ρs).ncard +
          (H.imageCollisionEnds K.1 x y n ρs).ncard)) := by
  refine finite_and_even_ends_of_generic hH (hVo.mem_nhds hpV) K.2 hgen hchart hend
    (fun x y n ρs hne hm htwo ρ v hk => ?_) x y n ρs hne hm
  rcases hk with ⟨l, τ, rfl, h⟩ | ⟨l, hl, rfl, h⟩
  · exact exists_isEndAt_of_join_or_shuffle hVo hpV hVc K hne htwo hp hp'
      (fun σ hσ w hw => hmv x y n σ hσ w hw) v.2 h
  · exact hcollision x y n ρs hne hm htwo l hl v.1 v.2 h

end BorderedFloer.Strips
