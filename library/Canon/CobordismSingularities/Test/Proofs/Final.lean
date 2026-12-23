import Canon.CobordismSingularities.FreeBoundaryComparison
import Canon.CobordismSingularities.Test.Proofs.Assembly

/-!
# The end of the half-interval as link gives bordisms with free boundary

The comparison of the bordisms of manifolds whose singularity has the end of the half-interval as
link with the framed bordisms with free boundary.

## Main results

* `CobordismSingularities.Test.exists_levelwise_weakEquivalence`: a levelwise weak equivalence
  compatible with the inclusions, taking the cone to the component of the half-interval.
-/

open CategoryTheory Simplicial HigherCat HigherBord CobordismProgram

noncomputable section

namespace CobordismSingularities.Test

/-- **Bordisms with the end of the half-interval as link are bordisms with free boundary**:
forgetting the singular stratum is a levelwise weak equivalence, compatible with the inclusions
of the framed bordisms, that takes the cone into the component of the half-interval. -/
theorem exists_levelwise_weakEquivalence (n : ℕ) :
    ∃ f : (halfIntervalEnd n).datum.bord ⟶ freeBoundaryBord n,
      (∀ (m : SegalGamma) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ),
        IsWeakEquivalence ((f.app m).app K)) ∧
      (halfIntervalEnd n).frInclusion ≫ f = freeBoundaryInclusion n ∧
      SendsConeToHalfInterval (halfIntervalEnd n) (𝟙 _) f :=
  let ⟨f, hf, hi, hc⟩ := exists_comparison (halfIntervalEnd n) (isPointLink_halfIntervalEnd n)
  ⟨f, hf, hi, _, rfl, hc⟩

end CobordismSingularities.Test
