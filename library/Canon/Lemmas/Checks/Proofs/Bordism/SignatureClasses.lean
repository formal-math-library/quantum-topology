/-
The 2-morphisms of the componentwise-signature bordism bicategory are given by signatures.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.WeightsDetermine

/-!
# The bounding 4-manifolds count by their signatures

## Main results

* `Checks.SignatureRepresentatives.mk_eq_mk_iff_isRelated`.
-/

open BordismB BordismB.CSig BordismPresentation.Signature

namespace Checks.SignatureRepresentatives

variable {A B : Obj} {f g : Hom A B}

/-- **Bounding 4-manifolds are determined by their signatures**: two representatives have one class
exactly when a diffeomorphism of their bordisms respects the collars and the signatures of the parts
of the bounding 4-manifolds. -/
theorem mk_eq_mk_iff_isRelated {x y : TwoHom f g} :
    TwoClass.mk x = TwoClass.mk y ↔ IsRelated x y :=
  ⟨isRelated_of_mk_eq_mk, fun h => h.mk_eq_mk (weightsDetermine A B)⟩

end Checks.SignatureRepresentatives
