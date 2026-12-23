/-
Componentwise-signature bordism bicategories exist.
-/
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Laws
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Neutral
import Canon.Lemmas.BordismPresentation.Signature.Bicat.StructuralTensor
import Canon.Lemmas.BordismPresentation.Signature.Bicat.ZeroGluing
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.Assembly
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.CompanionExists
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.CompanionFilling
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.RegroupNatural
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.SumLaws
import Canon.Lemmas.BordismPresentation.Signature.Proofs.GluingExists
import Canon.Lemmas.BordismPresentation.Signature.Proofs.WeightsDetermine

/-!
# Existence of componentwise-signature bordism bicategories

The operations by chosen gluings satisfy the laws, companions exist and their comparisons are
structural, so the data of disjoint unions give the bicategory.

## Main results

* `BordismPresentation.Signature.exists_gluingData_isLocal`.
* `BordismPresentation.Signature.nonempty_componentwiseSignatureBordismBicategory`.
-/

open CategoryTheory Bicategory BordismB BordismB.CSig

noncomputable section

namespace BordismPresentation.Signature

/-- Gluing data exist, and the weights of their gluings are local. -/
theorem exists_gluingData_isLocal : ∃ _ : GluingData, IsLocal :=
  let ⟨G⟩ := exists_gluingData
  ⟨G, isLocal_of_weightsDetermine weightsDetermine⟩

namespace GluingData

/-- **Chosen gluings give a componentwise-signature bordism bicategory.** -/
theorem nonempty_bordismBicategory (G : GluingData) (hL : IsLocal) :
    Nonempty Bordism.ComponentwiseSignatureBordismBicategory := by
  obtain ⟨T⟩ := nonempty_companionData G.operations
  exact ⟨bordismBicategory (G.isClosedFamilies (hO := G.operationLaws hL isNeutral isZeroGluing)
    (G.isClosedCompanion T (G.isClosedMonoidal hL isNeutral isZeroGluing))
    (G.sumLaws hL isNeutral) hL isNeutral)⟩

end GluingData

/-- **Componentwise-signature bordism bicategories exist.** -/
theorem nonempty_componentwiseSignatureBordismBicategory :
    Nonempty Bordism.ComponentwiseSignatureBordismBicategory :=
  let ⟨G, hL⟩ := exists_gluingData_isLocal
  G.nonempty_bordismBicategory hL

end BordismPresentation.Signature

end
