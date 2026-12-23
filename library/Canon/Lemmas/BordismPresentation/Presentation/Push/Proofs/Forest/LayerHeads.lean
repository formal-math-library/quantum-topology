/-
The layers of the generators as pants, cups, caps and pairs at the head.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Basic
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Layers

/-!
# The layers at the head

The readings of the words of at most two circles are identities up to coherence, so the layers are
the multiplication, the unit, the counit and the pair applied at the head.

## Main definitions

* `Push.pantsLayerIso`, `Push.cupLayerIso`, `Push.capLayerIso`, `Push.pairLayerIso`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest coevHead tensorId)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) (L : List PUnit.{u + 1})

/-- The layer of pants is the multiplication at the head. -/
def pantsLayerIso :
    layerValue D (.pants L) ≅ Forest.pantsHead D.mul (nest (letterValue D) L) :=
  whiskerRightIso (λ_ _ ≪≫ whiskerRightIso (tensorId _ _) _ ≪≫ λ_ _) _ ≪≫
    whiskerLeftIso _ (ρ_ _)

/-- The layer of a cup is the unit at the head. -/
def cupLayerIso : layerValue D (.cup L) ≅ Forest.cupHead D.unit (nest (letterValue D) L) :=
  whiskerLeftIso _ (ρ_ _)

/-- The layer of a cap is the counit at the head. -/
def capLayerIso : layerValue D (.cap L) ≅ Forest.capHead D.counit (nest (letterValue D) L) :=
  λ_ _

/-- The layer of a pair is the pair at the head. -/
def pairLayerIso :
    layerValue D (.pair L) ≅ coevHead (D.unit ≫ D.comul) (nest (letterValue D) L) :=
  whiskerLeftIso _ (whiskerLeftIso _
    (whiskerLeftIso _ (ρ_ _ ≪≫ tensorId _ _) ≪≫ ρ_ _))

end BordismPresentation.Push
