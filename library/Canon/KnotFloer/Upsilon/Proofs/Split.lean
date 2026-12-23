/-
The free summand of the topologically slice knots split by Υ: proof.
-/
import Canon.KnotFloer.Upsilon.Proofs.SplitFromSliceDiscs
import Canon.KnotFloer.Upsilon.Statements
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SliceDisc.Proofs.TopologicallySlice

/-!
# The summand split by Υ: proof

Freedman's theorem discharges the hypothesis of
`KnotFloer.exists_topologicallySlice_split_of_sliceDiscs`.

## Main results

* `KnotFloer.exists_topologicallySlice_split_of_upsilon_proved`: `Υ` splits a free summand of
  countable rank off the classes of the topologically slice knots.
-/

open scoped Manifold LaurentPolynomial
open Metric

namespace KnotFloer

/-- The proof of `KnotFloer.exists_topologicallySlice_split_of_upsilon`.

Route: `Υ` is a homomorphism of the concordance group
(`KnotFloer.isUpsilon_concordance_homomorphism_of_agreement`), the changes of its slope are
divisible (`KnotFloer.mem_range_kinkSum_of_agreement`), and the lemma that splits off a summand is
`KnotFloer.exists_split_of_bending_sliceKnots`.  Departures: `Υ` is computed on grid diagrams
(`KnotFloer.isUpsilon_agreement`), so bordered Floer homology and its values for cables and torus
knots are not used.  The knots are those of blown grids of companions of Alexander polynomial one
(`Knot.exists_bending_of_companions`), not cables of Whitehead doubles; they are topologically slice
by Freedman's theorem
(`FurtherProofs.UpsilonSplit.isTopologicallySliceKnot_of_isAlexanderPolynomial_one`). -/
theorem exists_topologicallySlice_split_of_upsilon_proved :
    (∃ (G : Type) (_ : AddCommGroup G)
        (c : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
        Knot.IsConcordanceGroup G c) ∧
      ∀ (G : Type) [AddCommGroup G]
        (c : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
        Knot.IsConcordanceGroup G c →
        ∃ Φ : G →+ piecewiseLinearFunctions 0 2,
          (∀ K, IsUpsilon K (Φ (c K) : Set.Icc (0 : ℝ) 2 → ℝ)) ∧
          ∃ T : AddSubgroup G,
            (T : Set G) = c '' {K | TopManifold.IsTopologicallySliceKnot K.carrier} ∧
            ∃ (K : ℕ → Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
              (hK : ∀ n, c (K n) ∈ T) (ψ : T.map Φ →+ (ℕ →₀ ℤ)),
              (∀ n, TopManifold.IsTopologicallySliceKnot (K n).carrier) ∧
              (∀ n, ψ ⟨Φ (c (K n)), AddSubgroup.mem_map_of_mem Φ (hK n)⟩ = Finsupp.single n 1) ∧
              let A : AddSubgroup T := AddSubgroup.closure (Set.range fun n => ⟨c (K n), hK n⟩)
              let φ : T →+ (ℕ →₀ ℤ) := ψ.comp (Φ.addSubgroupMap T)
              IsCompl A φ.ker ∧ Function.Bijective (φ.comp A.subtype) :=
  exists_topologicallySlice_split_of_sliceDiscs
    FurtherProofs.UpsilonSplit.isTopologicallySliceKnot_of_isAlexanderPolynomial_one

end KnotFloer
