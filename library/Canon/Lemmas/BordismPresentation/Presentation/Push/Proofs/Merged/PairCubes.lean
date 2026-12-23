/-
Pairs carried along a natural map of colours pass each other as their images do.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PairCarries
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PassNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Steps.Pairless

/-!
# The passage of two pairs is natural in the colours

A natural map of colours which meets no two of four colours carries the passage of one pair by
another to the passage of their images.  A pair is itself a map of colours, so two passages of
pairs commute with a third.

## Main results

* `Push.ColourMap.isCompatible_pairNat_of_pass`, `Push.ColourMap.isCompatible_pairNat`.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (tensorHom)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q r : ℕ}
  (F : ColourMap D q r)

/-- A map which carries the exchanges of the colours of one pair with those of another carries
the passage of the one by the other to that of the images. -/
theorem ColourMap.isCompatible_pairNat_of_pass {a b c d : Fin q}
    (h : ∀ x ∈ [c, d], ∀ y ∈ [a, b], BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj)) (F.carries y))
        (F.carries x))
      (BicatSquare.paste (F.carries x).shift (F.carries y))
      (Forest.pass D.mul D.assoc D.braid q x y)
      (Forest.pass D.mul D.assoc D.braid r (F.toFun x) (F.toFun y))) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (F.pairNat a b) (F.pairNat c d))
      (BicatSquare.paste (F.pairNat c d) (F.pairNat a b))
      ((ColourMap.pair D a b).pairNat c d)
      ((ColourMap.pair D (F.toFun a) (F.toFun b)).pairNat (F.toFun c) (F.toFun d)) := by
  have key : ∀ x ∈ [c, d], BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 D.obj)) (F.pairNat a b))
        (F.carries x))
      (BicatSquare.paste (F.carries x) (F.pairNat a b))
      ((ColourMap.pair D a b).carries x)
      ((ColourMap.pair D (F.toFun a) (F.toFun b)).carries (F.toFun x)) := by
    intro x hx
    have h' := Forest.isCompatible_pairCarriesOf (D.unit ≫ D.comul)
      (h x hx a List.mem_cons_self) (h x hx b (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [← pairPass_eq] at h'
    exact h'
  exact isCompatible_pairPass (key c List.mem_cons_self)
    (key d (List.mem_cons_of_mem _ List.mem_cons_self))

/-- **A natural map carries the passage of two pairs to that of their images**, when it tells
the colours of one from those of the other. -/
theorem ColourMap.isCompatible_pairNat (hF : F.IsNatural D.assoc D.leftUnit) (a b c d : Fin q)
    (hca : F.toFun c = F.toFun a → c = a) (hcb : F.toFun c = F.toFun b → c = b)
    (hda : F.toFun d = F.toFun a → d = a) (hdb : F.toFun d = F.toFun b → d = b) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (F.pairNat a b) (F.pairNat c d))
      (BicatSquare.paste (F.pairNat c d) (F.pairNat a b))
      ((ColourMap.pair D a b).pairNat c d)
      ((ColourMap.pair D (F.toFun a) (F.toFun b)).pairNat (F.toFun c) (F.toFun d)) := by
  refine F.isCompatible_pairNat_of_pass fun x hx y hy => hF.isCompatible_pass D.braid x y ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> assumption

end BordismPresentation.Push
