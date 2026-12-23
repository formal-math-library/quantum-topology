import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum.PointedSpaces
import Canon.Lemmas.SSet.FunctorComplexVertex

universe u

namespace SSet

namespace PointedSpacesSanity

open CategoryTheory Simplicial

/-- Every inner horn `Λ[2, 1]` in `S_*` has a filler: composites of pointed maps exist. -/
theorem infinityCategoryOfPointedSpaces_fill_horn_two_one :
    ∀ σ₀ : (Λ[2, 1] : SSet.{u + 1}) ⟶ infinityCategoryOfPointedSpaces.{u},
      ∃ σ : Δ[2] ⟶ infinityCategoryOfPointedSpaces.{u}, σ₀ = Λ[2, 1].ι ≫ σ := fun σ₀ ↦
  (quasicategory_infinityCategoryOfPointedSpaces.{u}).hornFilling' (n := 0) (i := 1) σ₀
    (by decide) (by decide)

/-- The full sub-simplicial set of `S` on the vertices satisfying any predicate is a
quasi-category (here: on all vertices). -/
theorem fullSubcomplex_infinityCategoryOfSpaces_isQuasicategory :
    (fullSubcomplex infinityCategoryOfSpaces.{u} fun _ ↦ True : SSet.{u + 1}).Quasicategory :=
  haveI := quasicategory_infinityCategoryOfSpaces.{u}
  fullSubcomplex_isQuasicategory _

end PointedSpacesSanity

end SSet

