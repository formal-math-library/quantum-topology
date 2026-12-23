/-
The free summand split by Υ, from slice discs of knots of Alexander polynomial one.
-/
import Canon.Knot.TopologicallySliceSummand.Proofs.FromCompanions
import Canon.KnotFloer.Upsilon.Proofs.Agreement
import Canon.KnotFloer.Upsilon.Proofs.TopologicallySliceSplit

/-!
# The summand split by Υ, from slice discs

If knots of Alexander polynomial one are topologically slice, there are topologically slice knots
whose `Υ` bends arbitrarily close to `0`, so `Υ` splits a free summand of countable rank off the
classes of the topologically slice knots.

## Main results

* `KnotFloer.exists_topologicallySlice_split_of_sliceDiscs`: the splitting.
-/

open scoped Manifold LaurentPolynomial
open Metric

namespace KnotFloer

/-- **The free summand split by Υ**, given that knots of Alexander polynomial one are
topologically slice. -/
theorem exists_topologicallySlice_split_of_sliceDiscs
    (hdisc : ∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Alexander.IsAlexanderPolynomial ↥K.complement (1 : ℤ[T;T⁻¹]) →
        TopManifold.IsTopologicallySliceKnot K.carrier) :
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
  exists_topologicallySlice_split_of_agreement isUpsilon_agreement fun _ hε =>
    Knot.exists_bending_of_companions hdisc hε

end KnotFloer
