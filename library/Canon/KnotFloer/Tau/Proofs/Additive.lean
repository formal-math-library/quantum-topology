/-
Additivity of τ under connected sum, proved.
-/
import Canon.KnotFloer.Tau.Proofs.OfTriangles
import Canon.KnotFloer.Tau.Statements
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFactsOfRectangles

/-!
# Additivity of τ under connected sum, proved

## Main results

* `KnotFloer.isTau_additive_and_exists_addMonoidHom_proved`
-/

namespace KnotFloer

open scoped Manifold
open Metric

universe u

/-- `τ` is additive under connected sum and gives a homomorphism on the concordance group.

Route: as in the source, which takes it from Ozsváth and Szabó.  The Künneth theorem for the
filtration of a connected sum is `GridConcordance.equivalent_tensor_of_isSphereConnectedSum`, with
the least level of a tensor product in `GridConcordance.FilteredComplex.isLeast_tensor`; the duality
of the complexes of a knot and its reflection is
`GridConcordance.IsHatKnotComplex.equivalent_dual_sphereMirror`, with
`GridConcordance.FilteredComplex.isLeast_dual`; the independence of the orientation is
`GridConcordance.IsHatKnotComplex.reverse`; concordance invariance is
`Grid.eq_of_isHatTau_of_concordant`, and the homomorphism comes from
`Knot.IsConcordanceGroup.existsUnique_addMonoidHom`.  Departures: the complexes are those of grid
diagrams, which compute `τ` by `KnotFloer.forall_exists_isHatTau_and_isTau_iff_of_triangles` and the
theorem on triangles (`FloerAnalysis.MultiAnalyticData.holdsForGenericPaths_triangleFacts`); and
concordance invariance comes from a movie of the annulus, not from the genus bound. -/
theorem isTau_additive_and_exists_addMonoidHom_proved :
    (∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, ∃! m : ℤ, IsTau K m) ∧
      (∀ K₁ K₂ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        ∃ K, Knot.IsSphereConnectedSum K₁ K₂ K) ∧
      (∀ (K₁ K₂ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (m₁ m₂ : ℤ),
        Knot.IsSphereConnectedSum K₁ K₂ K → IsTau K₁ m₁ → IsTau K₂ m₂ → IsTau K (m₁ + m₂)) ∧
      (∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (m : ℤ),
        IsTau K m → IsTau K.sphereMirror.reverse (-m)) ∧
      (∃ (G : Type) (_ : AddCommGroup G)
        (c : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
        Knot.IsConcordanceGroup G c) ∧
      ∀ (G : Type u) [AddCommGroup G]
        (c : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → G),
        Knot.IsConcordanceGroup G c →
          (∀ K, c K.sphereMirror.reverse = -c K) ∧
            ∃ f : G →+ ℤ, ∀ K, IsTau K (f (c K)) :=
  isTau_additive_of_triangles.{u} fun _ Δ _ => Δ.holdsForGenericPaths_triangleFacts

end KnotFloer
