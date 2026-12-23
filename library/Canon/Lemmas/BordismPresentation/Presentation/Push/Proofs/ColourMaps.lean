/-
1-cells of slots which carry colours to colours, and the cells they give between states.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.States

/-!
# Maps of colours between states

A map of colours carries coloured lists and pairs along, so it passes from the back of the value
of a state to its front: a comparison of the colours added and one of the colours dropped then
give a cell between the values of a state and of its image.  Renumbering, joining and splitting
colours, and contracting a pair are instances.

## Main definitions

* `Push.pairPass`: a 1-cell which carries two actions carries their pair.
* `Push.ColourMap`: the maps of colours of the circle, with `ColourMap.pair`.
* `Push.ColourMap.mapState`, `Push.ColourMap.pushIso`: images of states and their values.
* `Push.ColourMap.pushCell`: the cell given by a comparison of the colours dropped.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest coevHead coevHeadNat compTensorLeft tensorIso)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- A 1-cell of slots with a function of colours along which it carries the actions. -/
abbrev ColourMap (q r : ℕ) :=
  Forest.ColourMap D.mul q r

/-- A pair as a map of colours which moves none. -/
def ColourMap.pair {q : ℕ} (a b : Fin q) : ColourMap D q q where
  toFun c := c
  hom := Forest.pairAct D.mul (D.unit ≫ D.comul) a b
  carries c := Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) a b c

/-- A 1-cell of slots which carries two actions to two others carries their pair. -/
def pairPass {q r : ℕ} {F : Forest.slots D.obj q ⟶ Forest.slots D.obj r} {a b : Fin q}
    {a' b' : Fin r} (ea : Forest.Carries (Forest.act D.mul q a) (Forest.act D.mul r a') F)
    (eb : Forest.Carries (Forest.act D.mul q b) (Forest.act D.mul r b') F) :
    F ≫ Forest.pairAct D.mul (D.unit ≫ D.comul) a' b' ≅
      Forest.pairAct D.mul (D.unit ≫ D.comul) a b ≫ F :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (coevHeadNat (D.unit ≫ D.comul) F) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
      whiskerRightIso (compTensorLeft D.obj _ _ ≪≫ tensorIso (Iso.refl _) eb ≪≫
        (compTensorLeft D.obj _ _).symm) _ ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ ea ≪≫ (α_ _ _ _).symm) ≪≫ (α_ _ _ _).symm

variable {D} {q r : ℕ} (F : ColourMap D q r)

/-- The colours of pairs carried along a map of colours. -/
abbrev ColourMap.mapPairs (ps : List (Fin q × Fin q)) : List (Fin r × Fin r) :=
  ps.map fun p => (F.toFun p.1, F.toFun p.2)

/-- A map of colours carries a pair to the pair of the images. -/
def ColourMap.pairNat (a b : Fin q) :
    F.hom ≫ Forest.pairAct D.mul (D.unit ≫ D.comul) (F.toFun a) (F.toFun b) ≅
      Forest.pairAct D.mul (D.unit ≫ D.comul) a b ≫ F.hom :=
  pairPass D (F.carries a) (F.carries b)

/-- A map of colours carries pairs to their images. -/
def ColourMap.pairsNat : (ps : List (Fin q × Fin q)) →
    (F.hom ≫ pairsRun D (F.mapPairs ps) ≅ pairsRun D ps ≫ F.hom)
  | [] => ρ_ _ ≪≫ (λ_ _).symm
  | p :: ps => (α_ _ _ _).symm ≪≫ whiskerRightIso (F.pairNat p.1 p.2) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (pairsNat ps) ≪≫ (α_ _ _ _).symm

/-- The image of a state. -/
abbrev ColourMap.mapState {L : List PUnit.{u + 1}} (c : NestColouring q L)
    (ps : List (Fin q × Fin q)) : State L :=
  ⟨r, c.map F.toFun, F.mapPairs ps⟩

variable (hadd : Forest.addAll D.unit q ≫ F.hom ≅ Forest.addAll D.unit r)
  {L : List PUnit.{u + 1}} (c : NestColouring q L) (ps : List (Fin q × Fin q))

/-- A map of colours in front of the dropped colours passes to the added ones. -/
def ColourMap.pushIso :
    Forest.openForest D.mul D.unit q c ≫
        pairsRun D ps ≫ F.hom ≫ Forest.dropAll D.counit r ≅
      (F.mapState c ps).value D :=
  whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (F.pairsNat ps).symm _ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (Forest.mapCell F hadd c) _

/-- The cell from a state to its image given by a comparison of the colours dropped. -/
def ColourMap.pushCell (d : Forest.dropAll D.counit q ⟶ F.hom ≫ Forest.dropAll D.counit r) :
    (⟨q, c, ps⟩ : State L).value D ⟶ (F.mapState c ps).value D :=
  Forest.openForest D.mul D.unit q c ◁ (pairsRun D ps ◁ d) ≫ (F.pushIso hadd c ps).hom

/-- The isomorphism from a state to its image given by a comparison of the colours dropped. -/
def ColourMap.mapIso (d : Forest.dropAll D.counit q ≅ F.hom ≫ Forest.dropAll D.counit r) :
    (⟨q, c, ps⟩ : State L).value D ≅ (F.mapState c ps).value D :=
  whiskerLeftIso _ (whiskerLeftIso _ d) ≪≫ F.pushIso hadd c ps

end BordismPresentation.Push
