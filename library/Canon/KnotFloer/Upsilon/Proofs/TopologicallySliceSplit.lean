/-
The summand of topologically slice knots split off by Υ, from bends near zero.
-/
import Canon.KnotFloer.Upsilon.Proofs.Homomorphism
import Canon.KnotFloer.Upsilon.Proofs.Lattice
import Canon.Lemmas.Knot.TopologicallySlice.Subgroup
import Canon.Lemmas.KnotFloer.Upsilon.Summand

/-!
# A summand split off by Υ

Given the agreement of `Υ` with grid diagrams, it remains that for every `ε` the least weights of
some topologically slice knot are not linear on `(0, ε]`.

## Main results

* `KnotFloer.exists_topologicallySlice_split_of_agreement`.
-/

open scoped Manifold
open Metric

namespace KnotFloer

/-- **The split of the topologically slice knots**, given the agreement and the bends of
the least weights near zero. -/
theorem exists_topologicallySlice_split_of_agreement
    {P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 →
      (Set.Icc (0 : ℝ) 2 → ℝ) → Prop}
    (h : ∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) {n : ℕ}
      (G : Grid.Diagram n) (μ : Fin n), G.Presents K →
        (∃ f, P K f) ∧ ∀ f, P K f →
          f ∈ piecewiseLinearFunctions 0 2 ∧ f ⟨0, Set.left_mem_Icc.2 zero_le_two⟩ = 0 ∧
            ∀ t : Set.Icc (0 : ℝ) 2, 0 < (t : ℝ) →
              IsLeast {s | G.HasLevelClass μ t s} (-(f t) / 2))
    (hbend : ∀ ε > 0, ∃ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      TopManifold.IsTopologicallySliceKnot K.carrier ∧ ∃ (n : ℕ) (G : Grid.Diagram n) (μ : Fin n),
        G.Presents K ∧ ¬ ∃ a b : ℝ, ∀ t s : ℝ, 0 < t → t ≤ ε → t ≤ 2 →
          IsLeast {r | G.HasLevelClass μ t r} s → -2 * s = a * t + b) :
    (∃ (G : Type) (_ : AddCommGroup G)
        (c : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
        Knot.IsConcordanceGroup G c) ∧
      ∀ (G : Type) [AddCommGroup G]
        (c : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
        Knot.IsConcordanceGroup G c →
        ∃ Φ : G →+ piecewiseLinearFunctions 0 2,
          (∀ K, P K (Φ (c K) : Set.Icc (0 : ℝ) 2 → ℝ)) ∧
          ∃ T : AddSubgroup G,
            (T : Set G) = c '' {K | TopManifold.IsTopologicallySliceKnot K.carrier} ∧
            ∃ (K : ℕ → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
              (hK : ∀ n, c (K n) ∈ T) (ψ : T.map Φ →+ (ℕ →₀ ℤ)),
              (∀ n, TopManifold.IsTopologicallySliceKnot (K n).carrier) ∧
              (∀ n, ψ ⟨Φ (c (K n)), AddSubgroup.mem_map_of_mem Φ (hK n)⟩ = Finsupp.single n 1) ∧
              let A : AddSubgroup T := AddSubgroup.closure (Set.range fun n => ⟨c (K n), hK n⟩)
              let φ : T →+ (ℕ →₀ ℤ) := ψ.comp (Φ.addSubgroupMap T)
              IsCompl A φ.ker ∧ Function.Bijective (φ.comp A.subtype) := by
  refine ⟨Knot.exists_isConcordanceGroup, fun G _ c hc => ?_⟩
  obtain ⟨Φ, hΦ⟩ := (isUpsilon_concordance_homomorphism_of_agreement h).2.2.2.2.2.2 G c hc
  obtain ⟨T, hT⟩ := hc.exists_addSubgroup_topologicallySlice
  refine ⟨Φ, hΦ, T, hT, exists_split_of_bending_sliceKnots c Φ T hT one_ne_zero
    (fun K => by
      rw [one_smul]
      exact mem_range_kinkSum_of_agreement h (hΦ K))
    fun ε hε => ?_⟩
  obtain ⟨K, hK, n, D, μ, hD, hb⟩ := hbend ε hε
  refine ⟨K, hK, fun ⟨a, b, hab⟩ => hb ⟨a, b, fun t s ht hte ht2 hs => ?_⟩⟩
  have h1 := ((h K D μ hD).2 _ (hΦ K)).2.2 ⟨t, ht.le, ht2⟩ ht
  have h2 := hab ⟨t, ht.le, ht2⟩ hte
  rw [hs.unique h1]
  linarith

end KnotFloer
