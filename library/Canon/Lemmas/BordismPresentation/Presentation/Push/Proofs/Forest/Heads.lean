/-
Pants, cups and caps at the head of a nested product and their squares.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Carried
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Zigzag
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.Assembly

/-!
# Pants, cups and caps at the head

The multiplication, the unit and the counit applied to the first factors of a nested product
commute with what follows them and with a factor exchanged past them, so they carry shifted
actions.  The cells of an algebra give the cells of the pants at the head.

## Main definitions

* `Push.Forest.pantsHead`, `Push.Forest.cupHead`, `Push.Forest.capHead`, with their squares
  `pantsHeadNat`, `cupHeadNat`, `capHeadNat` and `pantsSlide`, `cupSlide`, `capSlide`.
* `Push.Forest.pantsCarries`, `Push.Forest.pantsSwap`, `Push.Forest.cupCarries`,
  `Push.Forest.capCarries`, `Push.Forest.pantsSwapBack`, `Push.Forest.cupSwap`.
* `Push.Forest.pantsAssoc`, `Push.Forest.pantsLeftUnit`, `Push.Forest.pantsRightUnit`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  (m : tensorObj a a ⟶ a) (i : unit ⟶ a) (e : a ⟶ unit)

/-- The multiplication applied to the first two factors. -/
abbrev pantsHead (c : M) : tensorObj a (tensorObj a c) ⟶ tensorObj a c :=
  (associator a a c).inv ≫ tensorHom m (𝟙 c)

/-- The unit inserted as the first factor. -/
abbrev cupHead (c : M) : c ⟶ tensorObj a c :=
  (leftUnitor c).inv ≫ tensorHom i (𝟙 c)

/-- The counit applied to the first factor. -/
abbrev capHead (c : M) : tensorObj a c ⟶ c :=
  tensorHom e (𝟙 c) ≫ (leftUnitor c).hom

variable {c c' X : M}

/-- The pants at the head commute with what follows them. -/
def pantsHeadNat (h : c ⟶ c') :
    BicatSquare (pantsHead m c) (pantsHead m c') (tensorHom (𝟙 a) (tensorHom (𝟙 a) h))
      (tensorHom (𝟙 a) h) :=
  BicatSquare.paste (associatorInvNat (𝟙 a) (𝟙 a) h)
    (BicatSquare.tensor
      (whiskerRightIso (tensorId a a) m ≪≫ λ_ m ≪≫ (ρ_ m).symm : BicatSquare m m _ (𝟙 a))
      (BicatSquare.id h))

/-- The cup at the head commutes with what follows it. -/
def cupHeadNat (h : c ⟶ c') :
    BicatSquare (cupHead i c) (cupHead i c') h (tensorHom (𝟙 a) h) :=
  BicatSquare.paste (leftUnitorNat h).mate (elbowExchangeSquare i h)

/-- The cap at the head commutes with what follows it. -/
def capHeadNat (h : c ⟶ c') :
    BicatSquare (capHead e c) (capHead e c') (tensorHom (𝟙 a) h) h :=
  BicatSquare.paste (elbowExchangeSquare e h) (leftUnitorNat h)

/-- A factor slides past the pants at the head. -/
def pantsSlide (c : M) :
    BicatSquare (tensorHom (𝟙 a) (pantsHead m c)) (pantsHead m (tensorObj a c))
      (swapPair a a a c) (swapHead a a c) :=
  BicatSquare.changeEnds (compTensorLeft a _ _) (Iso.refl _)
    (BicatSquare.paste (swapPairSquare a a a c) (swapElbowSquare m a c))

/-- A factor slides past the cup at the head. -/
def cupSlide (c : M) :
    BicatSquare (tensorHom (𝟙 a) (cupHead i c)) (cupHead i (tensorObj a c))
      (𝟙 (tensorObj a c)) (swapHead a a c) :=
  BicatSquare.changeEnds (compTensorLeft a _ _) (Iso.refl _)
    (BicatSquare.paste
      (λ_ _ ≪≫ (leftUnitorInvSwapHead a c).symm :
        BicatSquare (tensorHom (𝟙 a) (leftUnitor c).inv) (leftUnitor (tensorObj a c)).inv
          (𝟙 (tensorObj a c)) (swapHead a unit c))
      (swapElbowSquare i a c))

/-- A factor slides past the cap at the head. -/
def capSlide (c : M) :
    BicatSquare (tensorHom (𝟙 a) (capHead e c)) (capHead e (tensorObj a c))
      (swapHead a a c) (𝟙 (tensorObj a c)) :=
  BicatSquare.changeEnds (compTensorLeft a _ _) (Iso.refl _)
    (BicatSquare.paste (swapElbowSquare e a c) (swapUnitSquare a c))

variable (p : tensorObj a X ⟶ X)

/-- The pants at the head carry a doubly shifted action to the shifted one. -/
def pantsCarries : Carries (shift (shift p)) (shift p) (pantsHead m X) :=
  BicatSquare.changeEnds (shiftTwice p) (Iso.refl _)
    (BicatSquare.paste
      (Iso.symm (pantsSlide m X) :
        BicatSquare (swapPair a a a X) (swapHead a a X) (tensorHom (𝟙 a) (pantsHead m X))
          (pantsHead m (tensorObj a X)))
      (Iso.symm (pantsHeadNat m p) :
        BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 a) p)) (tensorHom (𝟙 a) p)
          (pantsHead m (tensorObj a X)) (pantsHead m X)))

/-- The cup at the head carries an action to the shifted one. -/
def cupCarries : Carries p (shift p) (cupHead i X) :=
  BicatSquare.changeEnds (λ_ p) (Iso.refl _)
    (BicatSquare.paste
      (Iso.symm (cupSlide i X) :
        BicatSquare (𝟙 (tensorObj a X)) (swapHead a a X) (tensorHom (𝟙 a) (cupHead i X))
          (cupHead i (tensorObj a X)))
      (Iso.symm (cupHeadNat i p) :
        BicatSquare p (tensorHom (𝟙 a) p) (cupHead i (tensorObj a X)) (cupHead i X)))

/-- The cap at the head carries a shifted action to the action. -/
def capCarries : Carries (shift p) p (capHead e X) :=
  BicatSquare.changeEnds (Iso.refl _) (λ_ p)
    (BicatSquare.paste
      (Iso.symm (capSlide e X) :
        BicatSquare (swapHead a a X) (𝟙 (tensorObj a X)) (tensorHom (𝟙 a) (capHead e X))
          (capHead e (tensorObj a X)))
      (Iso.symm (capHeadNat e p) :
        BicatSquare (tensorHom (𝟙 a) p) p (capHead e (tensorObj a X)) (capHead e X)))

/-- The inverse of two exchanges of a factor with two others. -/
def swapPairInverse (c : M) :
    WeakInverse (swapPair a a a c)
      (tensorHom (𝟙 a) (swapHead a a c) ≫ swapHead a a (tensorObj a c)) :=
  (⟨(swapHeadInvolution a a _).symm, swapHeadInvolution a a _⟩ :
    WeakInverse (swapHead a a (tensorObj a c)) (swapHead a a (tensorObj a c))).comp
    (WeakInverse.tensorLeft a ⟨(swapHeadInvolution a a c).symm, swapHeadInvolution a a c⟩)

/-- The exchange at the head carries the pants there to the shifted pants. -/
def pantsSwap (c : M) :
    Carries (pantsHead m (tensorObj a c)) (shift (pantsHead m c)) (swapHead a a c) :=
  (α_ _ _ _).symm ≪≫
    (BicatSquare.invertSides
      (Iso.symm (pantsSlide m c) :
        BicatSquare (swapPair a a a c) (swapHead a a c) (tensorHom (𝟙 a) (pantsHead m c))
          (pantsHead m (tensorObj a c)))
      (swapPairInverse c) ⟨(swapHeadInvolution a a c).symm, swapHeadInvolution a a c⟩).symm

/-- The exchange at the head carries the shifted pants to the pants there. -/
def pantsSwapBack (c : M) :
    Carries (shift (pantsHead m c)) (pantsHead m (tensorObj a c)) (swapHead a a c) :=
  (λ_ _).symm ≪≫ whiskerRightIso (swapHeadInvolution a a _).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ pantsSlide m c) ≪≫ (α_ _ _ _).symm

/-- A new first factor exchanged with the next is a new second factor. -/
def cupSwap (c : M) :
    cupHead i (tensorObj a c) ≫ swapHead a a c ≅ tensorHom (𝟙 a) (cupHead i c) :=
  whiskerRightIso ((λ_ _).symm ≪≫ cupSlide i c) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (swapHeadInvolution a a _) ≪≫ ρ_ _

variable {m i}

/-- The pants at the head are associative. -/
def pantsAssoc
    (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m) (c : M) :
    Carries (pantsHead m (tensorObj a c)) (pantsHead m c) (pantsHead m c) :=
  Iso.symm <|
    Iso.refl _ ≪⊗≫
    whiskerLeftIso (associator a a (tensorObj a c)).inv
      (whiskerRightIso (associatorInvNatFirst m a c) (tensorHom m (𝟙 c))) ≪⊗≫
    whiskerLeftIso ((associator a a (tensorObj a c)).inv ≫ (associator (tensorObj a a) a c).inv)
      (compTensorRight _ m c ≪≫ tensorIso α (Iso.refl _) ≪≫
        (comp₃TensorRight _ _ m c).symm) ≪⊗≫
    whiskerRightIso (pentagonatorInv a a a c).symm
      (tensorHom (associator a a a).hom (𝟙 c) ≫ tensorHom (tensorHom (𝟙 a) m) (𝟙 c) ≫
        tensorHom m (𝟙 c)) ≪⊗≫
    whiskerLeftIso (tensorHom (𝟙 a) (associator a a c).inv ≫
        (associator a (tensorObj a a) c).inv)
      (whiskerRightIso (((WeakInverse.ofEquivalence (associator a a a)).tensorRight c).counit)
        (tensorHom (tensorHom (𝟙 a) m) (𝟙 c) ≫ tensorHom m (𝟙 c))) ≪⊗≫
    whiskerLeftIso (tensorHom (𝟙 a) (associator a a c).inv)
      (whiskerRightIso (associatorInvNatSecond a m c).symm (tensorHom m (𝟙 c))) ≪⊗≫
    whiskerRightIso (compTensorLeft a (associator a a c).inv (tensorHom m (𝟙 c)))
      ((associator a a c).inv ≫ tensorHom m (𝟙 c)) ≪⊗≫
    Iso.refl _

/-- A new first factor multiplied into the next one disappears, by the left unit. -/
def pantsLeftUnit (l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom) (c : M) :
    cupHead i (tensorObj a c) ≫ pantsHead m c ≅ 𝟙 (tensorObj a c) :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso (leftUnitor (tensorObj a c)).inv
      (whiskerRightIso (associatorInvNatFirst i a c) (tensorHom m (𝟙 c))) ≪⊗≫
    whiskerLeftIso ((leftUnitor (tensorObj a c)).inv ≫ (associator unit a c).inv)
      (compTensorRight (tensorHom i (𝟙 a)) m c ≪≫ tensorIso l (Iso.refl _)) ≪⊗≫
    whiskerRightIso (leftUnitorInvTensor a c).symm (tensorHom (leftUnitor a).hom (𝟙 c)) ≪⊗≫
    ((WeakInverse.ofEquivalence (leftUnitor a)).tensorRight c).counit

/-- A new second factor multiplied into the first one disappears, by the right unit. -/
def pantsRightUnit (r : tensorHom (𝟙 a) i ≫ m ≅ (rightUnitor a).inv) (c : M) :
    tensorHom (𝟙 a) (cupHead i c) ≫ pantsHead m c ≅ 𝟙 (tensorObj a c) :=
  whiskerRightIso ((compTensorLeft a (leftUnitor c).inv (tensorHom i (𝟙 c))).symm ≪≫
      whiskerRightIso (tensorLeftUnitorInv a c) _) _ ≪⊗≫
    whiskerLeftIso (tensorHom (rightUnitor a).hom (𝟙 c))
      (whiskerRightIso (associatorNatSecond a i c).symm
        ((associator a a c).inv ≫ tensorHom m (𝟙 c))) ≪⊗≫
    whiskerLeftIso (tensorHom (rightUnitor a).hom (𝟙 c) ≫ tensorHom (tensorHom (𝟙 a) i) (𝟙 c))
      (whiskerRightIso (associator a a c).unit.symm (tensorHom m (𝟙 c))) ≪⊗≫
    whiskerLeftIso (tensorHom (rightUnitor a).hom (𝟙 c))
      (compTensorRight (tensorHom (𝟙 a) i) m c ≪≫ tensorIso r (Iso.refl _)) ≪⊗≫
    ((WeakInverse.ofEquivalence (rightUnitor a)).tensorRight c).unit.symm

end BordismPresentation.Push.Forest
