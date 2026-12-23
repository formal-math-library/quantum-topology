import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.DGModule.Restriction
import Canon.Lemmas.DerivedGeometry.QCohStable
import Canon.Lemmas.DerivedGeometry.StableSheaves.ModulePresentable

/-!
# The sheaves on a prestack are stable

## Main result

* `DerivedGeometry.StableSheaves.isStableCategory_qcoh`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat

noncomputable section

namespace DerivedGeometry.StableSheaves

variable {k : Type u} [Field k] [CharZero k]

/-- **The sheaves on a prestack are stable.** -/
theorem isStableCategory_qcoh (Y : Prestack k) :
    IsStableCategory (Prestack.QCoh Y : SSet.{u + 1}) :=
  have := quasicategory_dgAlgebra k
  (Prestack.qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
    (fun R => ⟨quasicategory_moduleCategory R,
      @isPresentable_moduleCategory _ _ _ R (quasicategory_moduleCategory R)⟩)
    (fun R => isStableCategory_moduleCategory R) (fun R S φ =>
      let ⟨F, F₁, G, hF, _, hF₁, _, h⟩ := exists_transport_restriction (R := R) (S := S) φ
      ⟨F, F₁, G, hF, hF₁, h⟩) Y).1

end DerivedGeometry.StableSheaves

end
