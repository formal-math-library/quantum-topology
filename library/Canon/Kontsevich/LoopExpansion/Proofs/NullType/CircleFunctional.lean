import Canon.Kontsevich.LoopExpansion.Proofs.NullType.DoubledGluing
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.SlideBand

/-!
# A map of Jacobi diagrams as a function of series on circles

A linear map out of the Jacobi diagrams on circles reads a series of framed chord diagrams on
circles degree by degree.  If it kills few legs on the first circle and the sums over pairings,
this function does not see the doubling of the first circle.

## Main definitions

* `SkeinStructure.NullType.seriesValue`: the values in all degrees.

## Main results

* `SkeinStructure.NullType.isDoublingInvariant_seriesValue`.
-/

noncomputable section

namespace SkeinStructure.NullType

open Jacobi
open Canon.FiniteType (Skeleton FramedChordSpace)

variable {R : Type} [CommRing R] [Algebra ℚ R] {k : ℕ} {M : Type*} [AddCommGroup M] [Module R M]

/-- The values of a map of diagrams on circles on a series of framed chord diagrams. -/
def seriesValue (F : TangleSpace R (fun _ : Fin k => SiteKind.circle) →ₗ[R] M)
    (J : ∀ d, FramedChordSpace R (Skeleton.circles k) d) (d : ℕ) : M :=
  F (LoopExpansion.circleClass R _ (ChordDiagram.Space.ofFramed k d R (J d)))

/-- A map that kills few legs on the first circle and the sums over pairings reads series without
seeing the doubling of that circle spliced before the second. -/
theorem isDoublingInvariant_seriesValue {n : ℕ}
    {F : TangleSpace R (fun _ : Fin (k + 2) => SiteKind.circle) →ₗ[R] M}
    (hsmall : ∀ D : TangleDiagram (Fin (k + 2)), D.numLegs 0 < 2 * n →
      F (TangleSpace.of R _ D) = 0)
    (hP : KillsPairings n F) : IsDoublingInvariant (seriesValue F) := by
  intro m m' p p' hp hp' f κ μ hdouble hsingle h0 h1 h2 X
  funext d
  simp only [seriesValue, Canon.FiniteType.ChordSeries.component_pullStrands]
  exact map_glue_pullStrands_eq hsmall hP hp hp' hdouble hsingle h0 h1 h2 _

end SkeinStructure.NullType

end
