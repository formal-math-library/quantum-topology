import Canon.CobordismSingularities.Proofs.Assembly.Constancy.Groupoid

/-!
# Constancy for data of positive length

A datum of positive length lives in positive dimension, so the functors out of its bordisms form
an `∞`-groupoid.

## Main results

* `CobordismSingularities.isEssentiallyConstant_bord`
-/

open CategoryTheory HigherCat

noncomputable section

namespace CobordismSingularities

/-- **The functors out of the bordisms of a datum of positive length form an `∞`-groupoid.** -/
theorem isEssentiallyConstant_bord {n k : ℕ} (X : SingularityDatum n (k + 1))
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hC : IsSymmetricMonoidalComplete C) :
    IsEssentiallyConstant (symmMonoidalFun X.bord C) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by have := X.length_le; omega⟩
  exact Constancy.isEssentiallyConstant_symmMonoidalFun_bord X C hC

end CobordismSingularities

end
