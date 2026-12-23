/-
The forest of a coloured list and its cells along the layers.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Maps
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ElbowExchange

/-!
# Forests

A colouring of a list of letters by `q` colours gives the open forest, from the nested product of
the letters to the slots: the cups add the slots and each letter then acts by its colour.  The
forest drops the slots by caps.  An exchange of neighbours, pants, a cup, a cap and a pair in front
of a forest give the forest of the pulled back colouring, maps of colours carry open forests to open
forests, and all these cells lift past a further letter.

## Main definitions

* `Push.NestColouring`, `Push.NestColouring.map`, `Push.NestColouring.append`.
* `Push.Forest.openForest`.
* `Push.Forest.mapCell`, `Push.Forest.exchangeCell`, `Push.Forest.mergeCell`,
  `Push.Forest.unitCell`, `Push.Forest.capCell`, `Push.Forest.pairAct`, `Push.Forest.pairCell`,
  `Push.Forest.pairCarries`, `Push.Forest.liftCell`,
  `Push.Forest.liftCellMap`.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

/-- A colour for each letter of a list. -/
@[reducible]
def NestColouring (q : ℕ) : List PUnit.{o + 1} → Type
  | [] => PUnit
  | _ :: L => Fin q × NestColouring q L

/-- A map of colours applied to each letter. -/
@[reducible]
def NestColouring.map {q r : ℕ} (f : Fin q → Fin r) :
    {L : List PUnit.{o + 1}} → NestColouring q L → NestColouring r L
  | [], c => c
  | _ :: _, c => (f c.1, NestColouring.map f c.2)

/-- The colours of two lists as those of their concatenation. -/
def NestColouring.append {q : ℕ} : {L M : List PUnit.{o + 1}} → NestColouring q L →
    NestColouring q M → NestColouring q (L ++ M)
  | [], _, _, d => d
  | _ :: _, _, c, d => (c.1, NestColouring.append c.2 d)

namespace Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}

variable (a) in
/-- The object of each letter. -/
abbrev letterObj : PUnit.{o + 1} → M :=
  fun _ => a

variable (m : tensorObj a a ⟶ a) (i : unit ⟶ a) (e : a ⟶ unit)

/-- The open forest of a coloured list. -/
@[reducible]
def openForest (q : ℕ) : {L : List PUnit.{o + 1}} → NestColouring q L →
    (nest (letterObj a) L ⟶ slots a q)
  | [], _ => addAll i q
  | _ :: _, cs => tensorHom (𝟙 a) (openForest q cs.2) ≫ act m q cs.1

variable {m i} {q q' : ℕ}

/-- A map of colours carries open forests to open forests. -/
def mapCell (F : ColourMap m q q') (h : addAll i q ≫ F.hom ≅ addAll i q') :
    {L : List PUnit.{o + 1}} → (cs : NestColouring q L) →
    (openForest m i q cs ≫ F.hom ≅ openForest m i q' (cs.map F.toFun))
  | [], _ => h
  | _ :: _, cs => α_ _ _ _ ≪≫ whiskerLeftIso _ (F.carries cs.1).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (mapCell F h cs.2)) _

variable (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)
  (l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom)
  (r : tensorHom (𝟙 a) i ≫ m ≅ (rightUnitor a).inv) (β : m ≅ braiding a a ≫ m)
  {L L' : List PUnit.{o + 1}}

/-- An exchange in front of a forest exchanges the colours of two letters, given that they pass. -/
def exchangeCell {c d : Fin q} (p : Carries (shift (act m q c)) (act m q c) (act m q d))
    (cs : NestColouring q L) :
    swapHead a a (nest (letterObj a) L) ≫ openForest m i q (L := PUnit.unit :: PUnit.unit :: L)
        (d, c, cs) ≅
      openForest m i q (L := PUnit.unit :: PUnit.unit :: L) (c, d, cs) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (whiskerLeftIso _ (compTensorLeft a _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (swapHeadNat (𝟙 a) (𝟙 a) (openForest m i q cs)).symm _ ≪≫ α_ _ _ _) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ p.symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (compTensorLeft a _ _) _

/-- Pants in front of a forest double the colour. -/
def mergeCell (c : Fin q) (cs : NestColouring q L) :
    pantsHead m (nest (letterObj a) L) ≫ openForest m i q (L := PUnit.unit :: L) (c, cs) ≅
      openForest m i q (L := PUnit.unit :: PUnit.unit :: L) (c, c, cs) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (pantsHeadNat m (openForest m i q cs)).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (merge m α q c).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (compTensorLeft a _ _) _

/-- A cup in front of a forest forgets the colour. -/
def unitCell (c : Fin q) (cs : NestColouring q L) :
    cupHead i (nest (letterObj a) L) ≫ openForest m i q (L := PUnit.unit :: L) (c, cs) ≅
      openForest m i q cs :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (cupHeadNat i (openForest m i q cs)).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (absorb m l q c) ≪≫ ρ_ _

/-- A cap in front of a forest is a new colour of one letter, dropped. -/
def capCell (cs : NestColouring q L) :
    capHead e (nest (letterObj a) L) ≫ openForest m i q cs ≅
      openForest m i (q + 1) (L := PUnit.unit :: L) (0, cs.map Fin.succ) ≫ capHead e (slots a q) :=
  (capHeadNat e (openForest m i q cs)).symm ≪≫
    whiskerRightIso ((ρ_ _).symm ≪≫ whiskerLeftIso _ (pantsRightUnit r (slots a q)).symm ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (compTensorLeft a _ _ ≪≫
        tensorIso (Iso.refl _) (mapCell (ColourMap.add m i q) (Iso.refl _) cs)) _) _

variable (m) in
/-- A pair put into the slots, absorbed by two colours. -/
abbrev pairAct (k : unit ⟶ tensorObj a a) (c d : Fin q) : slots a q ⟶ slots a q :=
  coevHead k (slots a q) ≫ tensorHom (𝟙 a) (act m q d) ≫ act m q c

/-- A pair in front of a forest is the forest followed by the pair on the slots. -/
def pairCell (k : unit ⟶ tensorObj a a) (c d : Fin q) (cs : NestColouring q L) :
    coevHead k (nest (letterObj a) L) ≫
        openForest m i q (L := PUnit.unit :: PUnit.unit :: L) (c, d, cs) ≅
      openForest m i q cs ≫ pairAct m k c d :=
  whiskerLeftIso _ (whiskerRightIso (compTensorLeft a _ _).symm _ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (coevHeadNat k (openForest m i q cs)).symm _ ≪≫ α_ _ _ _

variable (m) in
/-- A pair put into the slots carries the action of each colour to itself. -/
def pairCarries (k : unit ⟶ tensorObj a a) (c d : Fin q) (x : Fin q) :
    Carries (act m q x) (act m q x) (pairAct m k c d) :=
  Carries.comp
    (whiskerLeftIso _ (shiftTwice (act m q x)).symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (coevHeadSlide k a (slots a q)) _ ≪≫ (coevHeadNat k (act m q x)).symm :
      Carries (act m q x) (shift (shift (act m q x))) (coevHead k (slots a q)))
    ((pass m α β q x d).shift.comp (pass m α β q x c))

/-- A cell in front of an open forest, past a further letter. -/
def liftCell (x : Fin q) {cs : NestColouring q L'} {cs' : NestColouring q L}
    {f : nest (letterObj a) L ⟶ nest (letterObj a) L'}
    (s : f ≫ openForest m i q cs ≅ openForest m i q cs') :
    tensorHom (𝟙 a) f ≫ openForest m i q (L := PUnit.unit :: L') (x, cs) ≅
      openForest m i q (L := PUnit.unit :: L) (x, cs') :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) s) _

/-- A cell in front of an open forest which changes the slots, past a further letter. -/
def liftCellMap (x : Fin q) {x' : Fin q'} {cs : NestColouring q L'} {cs' : NestColouring q' L}
    {f : nest (letterObj a) L ⟶ nest (letterObj a) L'} {F : slots a q' ⟶ slots a q}
    (p : Carries (act m q' x') (act m q x) F)
    (s : f ≫ openForest m i q cs ≅ openForest m i q' cs' ≫ F) :
    tensorHom (𝟙 a) f ≫ openForest m i q (L := PUnit.unit :: L') (x, cs) ≅
      openForest m i q' (L := PUnit.unit :: L) (x', cs') ≫ F :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) s ≪≫
      (compTensorLeft a _ _).symm) _ ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ p ≪≫ (α_ _ _ _).symm

end Forest

end BordismPresentation.Push
