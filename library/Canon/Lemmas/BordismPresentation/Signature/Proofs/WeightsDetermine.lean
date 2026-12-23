/-
Signatures determine the 2-morphisms of the componentwise-signature bordism bicategory.
-/
import Canon.Lemmas.BordismPresentation.Signature.Locality.Gluing
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.Absorb
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.MorseDecomposition
import Canon.Lemmas.BordismPresentation.Signature.Proofs.Reach.Invertible

/-!
# Signatures determine classes

The twist classes and one further class generate the classes of connected closed 4-manifolds, so
a class of representatives is determined by its bordism and by the signatures of its parts, and
the 2-cells over cylinders are invertible.

## Main results

* `BordismPresentation.Signature.weightsDetermine`.
* `BordismPresentation.Signature.invertibleOverCylinders_bicategory`.
-/

open BordismB BordismB.CSig

noncomputable section

namespace BordismPresentation.Signature

/-- **Signatures determine the classes of representatives.** -/
theorem weightsDetermine (A B : Obj) : WeightsDetermine A B :=
  let ⟨_, h⟩ := exists_forall_mk_mem_sup_zmultiples
  weightsDetermine_of_generated h A B

/-- **2-cells over cylinders are invertible in every componentwise-signature bordism
bicategory.** -/
theorem invertibleOverCylinders_bicategory
    (B : Bordism.ComponentwiseSignatureBordismBicategory) : InvertibleOverCylinders B :=
  invertibleOverCylinders B weightsDetermine gluingLocality

end BordismPresentation.Signature

end
