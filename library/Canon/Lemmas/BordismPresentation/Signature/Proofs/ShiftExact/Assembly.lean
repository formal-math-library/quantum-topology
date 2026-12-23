/-
Exactness of shifts in a componentwise-signature bordism bicategory.
-/
import Canon.Lemmas.BordismPresentation.Signature.Locality.Gluing
import Canon.Lemmas.BordismPresentation.Signature.Locality.Horizontal
import Canon.Lemmas.BordismPresentation.Signature.Proofs.ShiftExact.Tensor
import Canon.Lemmas.BordismPresentation.Signature.ShiftExact.Horizontal
import Canon.Lemmas.BordismPresentation.Signature.ShiftExact.Realises
import Canon.Lemmas.BordismPresentation.Signature.ShiftExact.Reduction
import Canon.Lemmas.BordismPresentation.Signature.ShiftRealise

/-!
# Exact shifts in a componentwise-signature bordism bicategory

Differences of signatures are local in both gluings and every shift is realised; so, where
signatures determine the classes, the shifts of loops are exact over lying in one class, tame
meaning that at most one component avoids the ends, as soon as the loops keep the class and
realise the functions of circles and of surfaces (`ShiftExact.Realises`), the bordisms of the
generating 2-cells are reached and the shifts of each word are determined by their values.

## Main results

* `BordismPresentation.Signature.hasAllShifts`.
* `BordismPresentation.Signature.isShiftExact_sameClass`.
-/

open scoped CategoryTheory.Prod
open CategoryTheory Bicategory Set

noncomputable section

universe w v u₁

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism

/-- Every function of the components of a representative shifts it to another. -/
theorem hasAllShifts (A A' : Obj) : HasAllShifts A A' := fun x s => exists_shiftsBy_of x s

variable {P : SymmetricMonoidalPresentation.{0}}
  {B : Bordism.ComponentwiseSignatureBordismBicategory} {ψ : P.Model B.toSymMonBicat}
  {N : SymMonBicat.{w, v, u₁}} {φ : P.Model N} {π : ModelComparison φ ψ}
  {L : ∀ x : P.gen₀, Set (𝟙 (φ.obj x) ⟶ 𝟙 (φ.obj x))}

/-- **The shifts of loops are exact**, from the laws of signatures and conditions on the
generators. -/
theorem isShiftExact_sameClass (hdet : ∀ A A', WeightsDetermine A A') (hφ : IsParagraphFull φ)
    (hover : LoopsOverId π L)
    (hloops : RealisesLoops π L) (hshifts : RealisesShifts π L)
    (hgen : ∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ a b⦄
      (e : P.gen₂ f g), ∀ X, TwoBordism.Class.mk X =
        (B.hom₂ (ψ.paragraph (.single (.word (.gen e))))).bordismClass → IsReached X)
    (hword : ∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ ⦃f g : BinarySentence P.gen₁ a b⦄
      (e : BinaryWord₂ P.gen₂ f g), InjOn π.map (atomShifts φ L (.word e))) :
    IsShiftExact π L (SameClass ψ) (TameClass ψ) where
  over_equivalence := sameClass_equivalence
  over_comp := sameClass_comp
  over_hcomp := sameClass_hcomp
  over_tensor := sameClass_tensor
  over_shift := sameClass_shift hφ hover
  comp_split := comp_split_sameClass hdet gluingLocality hasAllShifts
  hcomp_split := hcomp_split_sameClass hdet horizontalGluingLocality hasAllShifts
  tensor_split := tensor_split_of_weights hdet hasAllShifts
  word_fibre := word_fibre_sameClass hdet gluingLocality hasAllShifts hφ hshifts hgen
  tame_of_comp := tameClass_of_comp
  tame_of_hcomp := tameClass_of_hcomp
  tame_of_tensor := tame_of_tensor
  tame_over := tameClass_over
  tame_iso := tameClass_of_isIso
  comp_unique := comp_unique_sameClass hdet gluingLocality hshifts
  hcomp_unique := hcomp_unique_sameClass hdet gluingLocality horizontalGluingLocality hloops
  tensor_unique := tensor_unique_of_weights hdet
  word_unique := fun _ _ _ _ e _ hv _ hv' h => hword e hv hv' h

end BordismPresentation.Signature
