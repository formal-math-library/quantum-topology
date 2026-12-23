/-
The concordance homomorphism Υ: proof.
-/
import Canon.KnotFloer.Upsilon.Proofs.Agreement
import Canon.KnotFloer.Upsilon.Proofs.Homomorphism
import Canon.KnotFloer.Upsilon.Statements

/-!
# Υ is a concordance homomorphism: proof

By `KnotFloer.isUpsilon_agreement`, `Υ` is read from the least weights of classes on grid
diagrams, and the theorem is proved for the least weights.

## Main results

* `KnotFloer.isUpsilon_concordance_homomorphism_proved`: `Υ` is a concordance homomorphism.
-/

open scoped Manifold
open Metric HeegaardFloer

namespace KnotFloer

/-- The proof of `KnotFloer.isUpsilon_concordance_homomorphism`.

Route: independence of the diagram and the path is read from the comparison with grid diagrams
(`KnotFloer.isUpsilon_agreement`, from
`HeegaardFloer.gridHomology_equiv_hatHomologyTensorV_and_filteredQuasiIsomorphic_proved`), a
departure from the invariance of the filtered complex of a knot, as are all steps below.  Piecewise
linearity and `Υ(0) = 0` are `KnotFloer.IsUpsilon.exists_isFunctionOfComplex_of_hasLevelClass_iff`;
additivity is `Grid.hasLevelClass_of_isSphereConnectedSum`, by corner sums of grids in place of
tensor products of knot complexes; the mirror is `Grid.hasLevelClass_sphereMirror_reverse_iff`.
The published proof deduces concordance invariance from additivity and the bound by the slice
genus.  Here invariance is `Grid.hasLevelClass_iff_of_concordant`, by grid maps of movies.  The
bound (`Grid.hasLevelClass_fourBallGenus`, `Grid.neg_fourBallGenus_le_of_hasLevelClass`) only
serves to find a class at all and for `Υ(0) = 0`. -/
theorem isUpsilon_concordance_homomorphism_proved :
    (∀ K, ∃! f, IsUpsilon K f) ∧
      (∀ K f, IsUpsilon K f →
        f ∈ piecewiseLinearFunctions 0 2 ∧ f ⟨0, Set.left_mem_Icc.2 zero_le_two⟩ = 0) ∧
      (∀ K K' f f', Knot.Concordant K K' → IsUpsilon K f → IsUpsilon K' f' → f = f') ∧
      (∀ K K' L f f' g, Knot.IsSphereConnectedSum K K' L →
        IsUpsilon K f → IsUpsilon K' f' → IsUpsilon L g → g = f + f') ∧
      (∀ K f g, IsUpsilon K f → IsUpsilon K.sphereMirror.reverse g → g = -f) ∧
      (∃ (G : Type) (_ : AddCommGroup G)
        (c : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
        Knot.IsConcordanceGroup G c) ∧
      ∀ (G : Type) [AddCommGroup G]
        (c : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
        Knot.IsConcordanceGroup G c →
        ∃ Φ : G →+ piecewiseLinearFunctions 0 2,
          ∀ K, IsUpsilon K (Φ (c K) : Set.Icc (0 : ℝ) 2 → ℝ) :=
  isUpsilon_concordance_homomorphism_of_agreement isUpsilon_agreement

end KnotFloer
