/-
Arrows with a corner of their unit.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.Partners
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.RetractClasses

/-!
# Unit corners

An arrow `a` with right adjoint `a'` has a unit corner when some retract class `e` of the identity
of `a` cuts the unit to an exact inclusion of the identity: the cut unit has a left inverse, and
the composite the other way is a class of a retract of the identity of `a ≫ a'`.

* `HigherFusion.HasUnitCorner`
-/

universe v

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 3)}

/-- A retract class of the identity of `a` cuts the unit of an adjunction of `a` to an exact
inclusion of the identity. -/
def HasUnitCorner (hX : IsCompleteNFoldSegal X) {x s : X.Obj} (a : (X.homSpace x s).Obj) :
    Prop :=
  ∃ (a' : (X.homSpace s x).Obj)
    (adj : Bicategory.Adjunction ((arrowHom hX x s).obj (hoCat.mk a))
      ((arrowHom hX s x).obj (hoCat.mk a')))
    (_ : HasPartner hX adj.unit) (_ : HasPartner hX adj.counit)
    (e : hoCat.mk a ⟶ hoCat.mk a) (_ : IsIdRetractClass e)
    (c : (X.homSpace x x).Obj)
    (j : (arrowHom hX x s).obj (hoCat.mk a) ≫ (arrowHom hX s x).obj (hoCat.mk a') ≅
      (arrowHom hX x x).obj (hoCat.mk c))
    (i : 𝟙 _ ≅ (arrowHom hX x x).obj (hoCat.mk (X.idHom x)))
    (σ : hoCat.mk (X.idHom x) ⟶ hoCat.mk c) (σ' : hoCat.mk c ⟶ hoCat.mk (X.idHom x)),
    adj.unit ≫ (arrowHom hX x s).map e ▷ _ ≫ j.hom = i.hom ≫ (arrowHom hX x x).map σ ∧
      σ ≫ σ' = 𝟙 _ ∧ IsIdRetractClass (σ' ≫ σ)

end HigherFusion

end
