import Canon.CobordismSingularities.Test.Proofs.Levelwise
import Canon.Lemmas.CobordismSingularities.Test.Lift

/-!
# Bordisms with a point link and bordisms with free boundary

For a shape of length one with one label in each codimension and the point as link, forgetting
the stratum of codimension one maps the bordisms with singularities onto the framed bordisms with
free boundary that have exact collars and boundaries on the even positions, injectively.  It is
therefore a weak equivalence at every index.

## Main results

* `CobordismSingularities.Test.range_forgetStratum`: the image of forgetting.
* `CobordismSingularities.Test.isWeakEquivalence_forgetStratum`: forgetting is a weak
  equivalence at every index.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLow CobordismLow.Local
  CobordismProgram CobordismProgram.Fold

noncomputable section

namespace CobordismSingularities.Test

variable {n : ℕ} {X : SingularityShape (n + 1) 1} (hX : IsPointLink X)
  [Unique (X.Label 0)] [Unique (X.Label (0 : Fin 1).succ)]

/-- **Forgetting is onto the collared bordisms with supported boundary**, at every index. -/
theorem range_forgetStratum (M : SegalGamma) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ) :
    Set.range ((((forgetStratum hX).app M).app K).app L) =
      ((Local.Sub.inter (collaredSub n (n + 1)) (supportedSub n (n + 1))).set (M, K)).obj L := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨isCollared_forgetTuple hX p, isWallSupported_forgetTuple hX p⟩
  · rintro ⟨hc, hs⟩
    exact ⟨⟨(q.1.1.1, freeStrata X q.1.1.2), isTuple_ofFree hX q hc hs⟩,
      forgetTuple_ofFree hX q hc hs⟩

/-- **Forgetting the stratum of a point link is a weak equivalence** at every index. -/
theorem isWeakEquivalence_forgetStratum (M : SegalGamma)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((forgetStratum hX).app M).app K) :=
  isWeakEquivalence_of_range_collaredSupported (a := (M, K)) _
    (fun _ => forgetTuple_injective hX) (range_forgetStratum hX M K)

end CobordismSingularities.Test
