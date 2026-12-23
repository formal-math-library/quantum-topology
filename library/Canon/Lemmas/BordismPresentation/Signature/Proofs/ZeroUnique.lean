/-
The 2-morphism of signature weight zero over a class of bordisms.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.WeightsDetermine
import Canon.Lemmas.BordismPresentation.Signature.Proofs.ZeroLift

/-!
# Weight zero names one 2-morphism

Every class of 3-dimensional bordisms lifts to a 2-morphism of signature weight zero of the
componentwise-signature bordism bicategory, and signatures determine 2-morphisms, so the lift is
unique.

## Main results

* `BordismB.CSig.existsUnique_hasZeroSignature`.
-/

open BordismPresentation.Signature

namespace BordismB.CSig

variable {A B : Obj}

/-- **Weight zero names one 2-morphism**: over every class of 3-dimensional bordisms there is
exactly one 2-morphism of signature weight zero. -/
theorem existsUnique_hasZeroSignature (f g : Hom A B)
    (K : TwoBordism.Class f.bordism g.bordism) :
    ∃! c : TwoClass f g, c.bordismClass = K ∧ c.HasZeroSignature :=
  let ⟨c, hc⟩ := exists_hasZeroSignature f g K
  ⟨c, hc, fun _ hd => WeightsDetermine.eq_of_hasZeroSignature (weightsDetermine A B) hd.2 hc.2
    (hd.1.trans hc.1.symm)⟩

end BordismB.CSig
