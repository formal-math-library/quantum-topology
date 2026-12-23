/-
Isomorphisms of defects over the identities of two nets form a groupoid.
-/
import Canon.Lemmas.ConformalNet.Coercions
import Canon.FieldTheoryResults.ConformalNets.Basic

/-!
# Isomorphisms of defects over identities

Isomorphisms of defects over the identities of the two nets can be composed and inverted.

## Main definitions

* `ConformalNet.DefectIso`: isomorphisms over the identities of the two nets.
* `ConformalNet.DefectIso.refl`, `ConformalNet.DefectIso.symm`, `ConformalNet.DefectIso.trans`.
* `ConformalNet.BicolouredNet.Iso.over`: isomorphisms over two fixed nets are among them.
-/

open VonNeumannAlgebra FieldTheoryResults.ConformalNets

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

/-- An isomorphism of defects over the identities of the two nets. -/
abbrev DefectIso {A B : Net} (D E : BicolouredNet A B) : Type :=
  DefectIsoOver (NetIso.id A) (NetIso.id B) D E

namespace DefectIso

variable {A B : Net} {D E F : BicolouredNet A B}

/-- It is the identity on white intervals. -/
theorem natural_white (α : DefectIso D E) {K : Interval} {I : BiInterval}
    (g : BiInterval.WhiteEmb K I) (x : (A.alg K).Elements) :
    α.hom I (D.white g x) = E.white g x :=
  DefectIsoOver.natural_white α g x

/-- It is the identity on black intervals. -/
theorem natural_black (α : DefectIso D E) {K : Interval} {I : BiInterval}
    (g : BiInterval.BlackEmb K I) (x : (B.alg K).Elements) :
    α.hom I (D.black g x) = E.black g x :=
  DefectIsoOver.natural_black α g x

/-- The identity isomorphism. -/
def refl (D : BicolouredNet A B) : DefectIso D D := DefectIsoOver.id D

/-- The composite of two isomorphisms. -/
def trans (α : DefectIso D E) (β : DefectIso E F) : DefectIso D F := DefectIsoOver.comp α β

/-- An isomorphism has an inverse. -/
theorem exists_inverse (α : DefectIso D E) :
    ∃ β : DefectIso E D, (∀ I x, β.hom I (α.hom I x) = x) ∧ ∀ I x, α.hom I (β.hom I x) = x :=
  DefectIsoOver.exists_inverse (α' := NetIso.id A) (β' := NetIso.id B) rfl rfl α

/-- The inverse isomorphism. -/
def symm (α : DefectIso D E) : DefectIso E D := α.exists_inverse.choose

/-- An isomorphism after its inverse. -/
theorem hom_symm_apply (α : DefectIso D E) (I : BiInterval) (x : (E.alg I).Elements) :
    α.hom I (α.symm.hom I x) = x :=
  α.exists_inverse.choose_spec.2 I x

/-- The inverse after an isomorphism. -/
theorem symm_hom_apply (α : DefectIso D E) (I : BiInterval) (x : (D.alg I).Elements) :
    α.symm.hom I (α.hom I x) = x :=
  α.exists_inverse.choose_spec.1 I x

end DefectIso

/-- An isomorphism over two fixed nets, over their identities. -/
def BicolouredNet.Iso.over {A B : Net} {D E : BicolouredNet A B} (α : BicolouredNet.Iso D E) :
    DefectIso D E :=
  ⟨α.hom, α.bijective, α.natural, α.natural_white, α.natural_black⟩

end ConformalNet
