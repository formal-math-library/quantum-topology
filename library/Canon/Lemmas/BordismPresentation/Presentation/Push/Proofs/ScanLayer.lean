/-
The open forest of a coloured list pulled back along a layer.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.ColourMaps

/-!
# The scan of a layer

An open forest pulled back along a layer is an open forest followed by a 1-cell of slots: an
exchange exchanges two colours, pants double one and a cup forgets one, all three leaving the
slots; a cap adds a colour and removes its slot, a pair puts a pair into the slots.

## Main definitions

* `Push.Effect`: what a layer does to the slots, with `Effect.hom`, `Effect.carries`.
* `Push.scanAct`: the colouring and the effect of a layer.
* `Push.scanActCell`: the cell of the scan.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest Layer)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

/-- The effects of layers on the colours. -/
inductive Effect (q : ℕ) : ℕ → Type
  /-- The colours stay. -/
  | keep : Effect q q
  /-- A newest colour is added. -/
  | colour : Effect q (q + 1)
  /-- A pair is added. -/
  | pair (c d : Fin q) : Effect q q

/-- A colour present before an effect, among those present after it. -/
def Effect.shift {q : ℕ} : {p : ℕ} → Effect q p → Fin q → Fin p
  | _, .keep, c => c
  | _, .colour, c => c.succ
  | _, .pair _ _, c => c

/-- The effect of a layer and the colouring of its source. -/
structure NestScanned (q : ℕ) (L : List PUnit.{u + 1}) where
  /-- The number of colours after the effect. -/
  count : ℕ
  /-- The effect. -/
  effect : Effect q count
  /-- The colouring of the list. -/
  colouring : NestColouring count L

/-- The scan of a layer at the head in a colouring of its target. -/
def scanRibbon {q : ℕ} : {L L' : List PUnit.{u + 1}} → RibbonLayer L L' →
    NestColouring q L' → NestScanned q L
  | _, _, .pants _, c => ⟨q, .keep, (c.1, c.1, c.2)⟩
  | _, _, .cup _, c => ⟨q, .keep, c.2⟩
  | _, _, .cap _, c => ⟨q + 1, .colour, (0, c.map Fin.succ)⟩
  | _, _, .pair _, c => ⟨q, .pair c.1 c.2.1, c.2.2⟩

/-- The scan of a layer in a colouring of its target. -/
def scanAct {q : ℕ} : {L L' : List PUnit.{u + 1}} → Layer RibbonLayer L L' →
    NestColouring q L' → NestScanned q L
  | _, _, .swap _ _ _, c => ⟨q, .keep, (c.2.1, c.1, c.2.2)⟩
  | _, _, .of g, c => scanRibbon g c
  | _, _, .cons _ f, c =>
    ⟨(scanAct f c.2).count, (scanAct f c.2).effect,
      ((scanAct f c.2).effect.shift c.1, (scanAct f c.2).colouring)⟩

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The 1-cell of slots of an effect. -/
def Effect.hom {q : ℕ} : {p : ℕ} → Effect q p →
    (Forest.slots D.obj p ⟶ Forest.slots D.obj q)
  | _, .keep => 𝟙 _
  | _, .colour => Forest.capHead D.counit (Forest.slots D.obj q)
  | _, .pair c d => Forest.pairAct D.mul (D.unit ≫ D.comul) c d

/-- An effect carries the colours present before it. -/
def Effect.carries {q : ℕ} : {p : ℕ} → (e : Effect q p) → (c : Fin q) →
    Forest.Carries (Forest.act D.mul p (e.shift c)) (Forest.act D.mul q c) (e.hom D)
  | _, .keep, _ => Forest.Carries.id _
  | _, .colour, c => Forest.capCarries D.counit (Forest.act D.mul q c)
  | _, .pair a b, c => Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) a b c

/-- The cell of the scan of a layer at the head. -/
def scanRibbonCell {q : ℕ} : {L L' : List PUnit.{u + 1}} →
    (g : RibbonLayer L L') → (c : NestColouring q L') →
    (layerValue D g ≫ Forest.openForest D.mul D.unit q c ≅
      Forest.openForest D.mul D.unit (scanRibbon g c).count (scanRibbon g c).colouring ≫
        (scanRibbon g c).effect.hom D)
  | _, _, .pants L, c =>
    whiskerRightIso (pantsLayerIso D L) _ ≪≫ Forest.mergeCell D.assoc c.1 c.2 ≪≫ (ρ_ _).symm
  | _, _, .cup L, c =>
    whiskerRightIso (cupLayerIso D L) _ ≪≫ Forest.unitCell D.leftUnit c.1 c.2 ≪≫ (ρ_ _).symm
  | _, _, .cap L, c =>
    whiskerRightIso (capLayerIso D L) _ ≪≫ Forest.capCell D.counit D.rightUnit c
  | _, _, .pair L, c =>
    whiskerRightIso (pairLayerIso D L) _ ≪≫
      Forest.pairCell (D.unit ≫ D.comul) c.1 c.2.1 c.2.2

/-- The cell of the scan of a layer. -/
def scanActCell {q : ℕ} : {L L' : List PUnit.{u + 1}} →
    (f : Layer RibbonLayer L L') → (c : NestColouring q L') →
    (f.eval (letterValue D) (fun g => layerValue D g) ≫ Forest.openForest D.mul D.unit q c ≅
      Forest.openForest D.mul D.unit (scanAct f c).count (scanAct f c).colouring ≫
        (scanAct f c).effect.hom D)
  | _, _, .swap _ _ _, c =>
    Forest.exchangeCell (Forest.pass D.mul D.assoc D.braid q c.2.1 c.1) c.2.2 ≪≫ (ρ_ _).symm
  | _, _, .of g, c => scanRibbonCell D g c
  | _, _, .cons _ f, c =>
    Forest.liftCellMap c.1 ((scanAct f c.2).effect.carries D c.1) (scanActCell f c.2)

end BordismPresentation.Push
