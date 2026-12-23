/-
Hom's infinite rank summand of the topologically slice knots: proof.
-/
import Canon.Knot.AlexanderPolynomialOne.Proofs
import Canon.Knot.TopologicallySliceSummand.Proofs.FromCompanions
import Canon.Knot.TopologicallySliceSummand.Statements

/-!
# Hom's infinite rank summand: proof

Knots of Alexander polynomial one are topologically slice, and the companions give such knots
whose least grid weights bend arbitrarily close to `0`.

## Main results

* `Knot.exists_topologicallySlice_summand_addEquiv_finsupp_proved`
-/

open scoped Manifold
open Metric

namespace Knot

/-- The proof of `Knot.exists_topologicallySlice_summand_addEquiv_finsupp`.

Route: of the results that the published proof cites, Freedman's theorem on knots with Alexander
polynomial one is `Knot.exists_sliceDisc_pi_one_int_of_isAlexanderPolynomial_one_proved`.
Departures.  None of the others is used: those on knot Floer complexes up to `ε`-equivalence (sums
and mirrors, bases, the total order, Archimedean classes and Property A), the embedding of Hahn with
the choices of Hausner, Wendel and Clifford, Hedden's theorem on cables that are `L`-space knots,
and that of Ozsváth and Szabó on the complexes of such knots.  In their place stand the least
weights of classes on grid diagrams, which make a piecewise linear function for every knot
(`Grid.exists_function_of_levelClass`), additive on the concordance group; since these functions
bend ever closer to `0` on topologically slice knots, their bends split off the summand
(`Knot.exists_topologicallySlice_summand_of_bends`).  The knots are not sums of a cable and a torus
knot, slice because the companion is.  They are the knots of the blown grids of companions with
Alexander polynomial one (`Knot.exists_bending_of_companions`), and Freedman's theorem applies to
them directly, since their own polynomial is one (`Grid.isAlexanderPolynomial_one_of_blown`). -/
theorem exists_topologicallySlice_summand_addEquiv_finsupp_proved :
    (∃ (G : Type) (_ : AddCommGroup G)
        (c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G), IsConcordanceGroup G c) ∧
      ∀ (G : Type) [AddCommGroup G]
        (c : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
        IsConcordanceGroup G c →
        ∃ T : AddSubgroup G,
          (T : Set G) = c '' {K | TopManifold.IsTopologicallySliceKnot K.carrier} ∧
            ∃ A B : AddSubgroup G, A ⊓ B = ⊥ ∧ A ⊔ B = T ∧ Nonempty (A ≃+ (ℕ →₀ ℤ)) :=
  exists_topologicallySlice_summand_of_sliceDiscs fun K hK =>
    (exists_sliceDisc_pi_one_int_of_isAlexanderPolynomial_one_proved K hK).imp fun _ h => h.1

end Knot
