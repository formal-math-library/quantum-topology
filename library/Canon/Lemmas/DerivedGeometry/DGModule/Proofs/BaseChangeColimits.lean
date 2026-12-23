import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.DerivedGeometry.DGModule.TransportBaseChange
import Canon.Lemmas.InfinityCat.CocontinuousEquivalence

/-!
# Base change of modules preserves small colimits

Base change of modules along a map of algebras is left adjoint to restriction, so it preserves
small colimits.

## Main results

* `DerivedGeometry.preservesSmallColimits_moduleCategoryBaseChange`
-/

universe u

open CategoryTheory InfinityCat

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- **Base change preserves small colimits**: it is the transport of modules, which has a right
adjoint. -/
theorem preservesSmallColimits_moduleCategoryBaseChange
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1) :
    SSet.PreservesSmallColimits.{u} (moduleCategoryBaseChange φ) := by
  obtain ⟨F, F₁, G, hF, hFm, hF₁, -, hR, hS, ⟨adj⟩⟩ := exists_transport_restriction φ
  have h := areNaturallyEquivalent_underlyingMap_baseChange φ hF hFm
  obtain rfl : F₁ = InfinityCat.underlyingMap F hFm.1 := by
    rw [← cancel_mono (underlying (modProj (algebraVertex S))).ι, InfinityCat.underlyingMap_ι, hF₁]
  obtain ⟨_, hP⟩ := exists_isPresentable_moduleCategory S
  exact preservesSmallColimits_of_areNaturallyEquivalent (fun _ hK => hP.hasColimitsOfShape hK)
    (fun _ _ _ _ hc => adj.mapsToColimit hc) h

end DerivedGeometry
