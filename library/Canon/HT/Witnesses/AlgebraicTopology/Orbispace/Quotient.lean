import Canon.AlgebraicTopology.Orbispace.Quotient
import Canon.AlgebraicTopology.Orbispace.Quotient.Sanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Orbispace.Quotient

/-- The nerve `N(Orbit(1))` of the orbit category of the trivial group. -/
abbrev orbitNerve : SSet.{1} := nerve (AsSmall.{1} (OrbitCategory PUnit.{1}))

/-- The constant presheaf at the point on `N(Orbit(1))`. -/
def pointPresheaf : (SSet.presheaves.{0} orbitNerve) _⦋0⦌ :=
  SSet.diagramVertex (SSet.const SSet.finiteAbelianClassifyingSpaces.point.1)

/-- The candidate `y : N(Orbit(1)) ⟶ Pre(N(Orbit(1)))`, constant at the point presheaf. -/
def yoPoint : orbitNerve ⟶ SSet.presheaves.{0} orbitNerve := SSet.const pointPresheaf

/-- `y` corestricted to its essential image, the map `i'` of `YonedaEmbedding.fullyFaithful`. -/
def yoCorestrict : orbitNerve ⟶ SSet.fullSubcomplex (SSet.presheaves.{0} orbitNerve)
    (fun F => ∃ c, Nonempty (SSet.hoObj (yoPoint.app _ c) ≅ SSet.hoObj F)) :=
  SSet.Subcomplex.lift yoPoint (by
    rintro n _ ⟨σ, rfl⟩ f
    exact ⟨OrbitCategory.vertex ⊥, ⟨eqToIso (by
      simp only [yoPoint, SSet.const_app]
      congr 1)⟩⟩)

/-- The corestriction followed by the inclusion is `y`. -/
theorem yoCorestrict_ι : yoCorestrict ≫ SSet.Subcomplex.ι _ = yoPoint := rfl

end HT.Witnesses.AlgebraicTopology.Orbispace.Quotient
