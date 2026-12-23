/-
The layers of the generators and the reading of sentences as paths of them.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Frame
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Computad
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Braiding.MatchesBraidings
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.SentenceReading

/-!
# Layers of pants, cups, caps and pairs

A layer applies pants, a cup or a cap to the head of a nested product, or puts a pair `u ≫ Δ`
there.  The copants are read through their left frame: a pair behind their input, then pants.  So
every sentence is read as a path of these layers and of exchanges of neighbours.

## Main definitions

* `Push.RibbonLayer`, `Push.layerValue`: the layers and their 1-cells.
* `Push.headSquare`: a 1-cell between words read as one layer at the head.
* `Push.ribbonReading`: the reading of sentences.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData (nest Layers)
open Canon.SymmetricMonoidalComputad (Word Sentence PathReading LayerReading)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

/-- The letter of the circle. -/
abbrev letter : PUnit.{u + 1} :=
  PUnit.unit

/-- The layers at the head of a nested product. -/
inductive RibbonLayer : List PUnit.{u + 1} → List PUnit.{u + 1} → Type u
  /-- Pants. -/
  | pants (L : List PUnit.{u + 1}) : RibbonLayer (letter :: letter :: L) (letter :: L)
  /-- A cup. -/
  | cup (L : List PUnit.{u + 1}) : RibbonLayer L (letter :: L)
  /-- A cap. -/
  | cap (L : List PUnit.{u + 1}) : RibbonLayer (letter :: L) L
  /-- A pair. -/
  | pair (L : List PUnit.{u + 1}) : RibbonLayer L (letter :: letter :: L)

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The value of a letter. -/
abbrev letterValue : PUnit.{u + 1} → N.carrier :=
  fun _ => D.obj

/-- A 1-cell between words at the head of a nested product. -/
abbrev headValue (x y : Word PUnit.{u + 1})
    (f : x.eval (letterValue D) ⟶ y.eval (letterValue D)) (L : List PUnit.{u + 1}) :
    nest (letterValue D) (x.flatten L) ⟶ nest (letterValue D) (y.flatten L) :=
  x.readingInv (letterValue D) L ≫
    Canon.SymmetricMonoidalBicategoryData.tensorHom f (𝟙 (nest (letterValue D) L)) ≫
      y.reading (letterValue D) L

/-- The 1-cell of a layer. -/
@[reducible]
def layerValue : {L L' : List PUnit.{u + 1}} → RibbonLayer L L' →
    (nest (letterValue D) L ⟶ nest (letterValue D) L')
  | _, _, .pants L => headValue D (.tensor circle circle) circle D.mul L
  | _, _, .cup L => headValue D .unit circle D.unit L
  | _, _, .cap L => headValue D circle .unit D.counit L
  | _, _, .pair L => headValue D .unit (.tensor circle circle) (D.unit ≫ D.comul) L

/-- The square of a 1-cell between words and the layer at the head that it names. -/
def headSquare (x y : Word PUnit.{u + 1})
    (f : x.eval (letterValue D) ⟶ y.eval (letterValue D)) (L : List PUnit.{u + 1}) :
    BicatSquare (x.reading (letterValue D) L) (y.reading (letterValue D) L)
      (Canon.SymmetricMonoidalBicategoryData.tensorHom f (𝟙 (nest (letterValue D) L)))
      (headValue D x y f L ≫ 𝟙 _) :=
  (λ_ _).symm ≪≫ whiskerRightIso (x.readingInverse (letterValue D) L).unit _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (ρ_ _).symm

/-- The reading of the pants. -/
def pantsReading : PathReading (letterValue D) RibbonLayer (fun f => layerValue D f)
    (.tensor circle circle) circle D.mul where
  path L := .cons (.of (.pants L)) (.nil _)
  square L := headSquare D (.tensor circle circle) circle D.mul L

/-- The reading of the cup. -/
def cupReading : PathReading (letterValue D) RibbonLayer (fun f => layerValue D f)
    .unit circle D.unit where
  path L := .cons (.of (.cup L)) (.nil _)
  square L := headSquare D .unit circle D.unit L

/-- The reading of the cap. -/
def capReading : PathReading (letterValue D) RibbonLayer (fun f => layerValue D f)
    circle .unit D.counit where
  path L := .cons (.of (.cap L)) (.nil _)
  square L := headSquare D circle .unit D.counit L

/-- The reading of the pair. -/
def pairReading : PathReading (letterValue D) RibbonLayer (fun f => layerValue D f)
    .unit (.tensor circle circle) (D.unit ≫ D.comul) where
  path L := .cons (.of (.pair L)) (.nil _)
  square L := headSquare D .unit (.tensor circle circle) (D.unit ≫ D.comul) L

/-- The reading of the left frame of the copants. -/
def frameReading : PathReading (letterValue D) RibbonLayer (fun f => layerValue D f)
    circle (.tensor circle circle) (MappingClass.leftFrame D) :=
  (PathReading.rightUnitor circle).comp
    (((PathReading.id circle).tensor (pairReading D)).comp
      ((PathReading.assocInv circle circle circle).comp
        ((pantsReading D).tensor (PathReading.id circle))))

/-- The readings of the generators, the copants through their frame. -/
def generatorReading (h : D.RigidityLaw) : {x y : Word PUnit.{u + 1}} →
    (g : GeneratorHom x y) →
    PathReading (letterValue D) RibbonLayer (fun f => layerValue D f) x y (generatorValue D g)
  | _, _, .pants => pantsReading D
  | _, _, .copants => .ofIso (MappingClass.leftFrameIso D h).symm (frameReading D)
  | _, _, .cup => cupReading D
  | _, _, .cap => capReading D

/-- The reading of sentences: generators as layers, braidings as exchanges. -/
abbrev ribbonReading (h : D.RigidityLaw) :
    LayerReading (letterValue D) (fun g => generatorValue D g) RibbonLayer
      (fun f => layerValue D f) :=
  .ofGenerators (fun g => (generatorReading D h g).path) (fun g => (generatorReading D h g).square)

end BordismPresentation.Push
