/-
States pulled back along paths of layers.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.ScanLayer
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.RibbonMoves

/-!
# The scan of states

The value of a state after a layer is the value of the state whose colouring is the scan of the
layer, the colour or pair of a cap or pair added.  Along a path this is done layer by layer from
the last one, so every path into a state has a state and an invertible cell.

## Main definitions

* `Push.Effect.pairs`, `Push.Effect.dropIso`: the pairs after an effect.
* `Push.scanState`, `Push.stateCell`: a state pulled back along a layer.
* `Push.scanPath`, `Push.pathCell`: a state pulled back along a path.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

/-- The pairs after an effect, in its colours. -/
def Effect.pairs {q : ℕ} : {p : ℕ} → Effect q p → List (Fin q × Fin q) → List (Fin p × Fin p)
  | _, .keep, ps => ps
  | _, .colour, ps => ps.map fun x => (x.1.succ, x.2.succ)
  | _, .pair c d, ps => (c, d) :: ps

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- Pairs of older colours pass the cap of the newest. -/
def capPairs {q : ℕ} : (ps : List (Fin q × Fin q)) →
    (Forest.capHead D.counit (Forest.slots D.obj q) ≫ pairsRun D ps ≅
      pairsRun D (ps.map fun x => (x.1.succ, x.2.succ)) ≫
        Forest.capHead D.counit (Forest.slots D.obj q))
  | [] => ρ_ _ ≪≫ (λ_ _).symm
  | p :: ps => (α_ _ _ _).symm ≪≫
      whiskerRightIso (pairPass D (Effect.colour.carries D p.1) (Effect.colour.carries D p.2)) _ ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ (capPairs ps) ≪≫ (α_ _ _ _).symm

/-- An effect in front of pairs and dropped colours adds its colour or pair. -/
def Effect.dropIso {q : ℕ} : {p : ℕ} → (e : Effect q p) → (ps : List (Fin q × Fin q)) →
    (e.hom D ≫ pairsRun D ps ≫ Forest.dropAll D.counit q ≅
      pairsRun D (e.pairs ps) ≫ Forest.dropAll D.counit p)
  | _, .keep, _ => λ_ _
  | _, .colour, ps => (α_ _ _ _).symm ≪≫ whiskerRightIso (capPairs D ps) _ ≪≫ α_ _ _ _
  | _, .pair _ _, _ => (α_ _ _ _).symm

/-- A state pulled back along a layer. -/
def scanState {L L' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L') (t : State L') : State L :=
  ⟨(scanAct f t.colouring).count, (scanAct f t.colouring).colouring,
    (scanAct f t.colouring).effect.pairs t.pairs⟩

/-- A state pulled back along a path, the last layer first. -/
def scanPath : {L L' : List PUnit.{u + 1}} → Layers RibbonLayer L L' → State L' → State L
  | _, _, .nil _, t => t
  | _, _, .cons f p, t => scanState f (scanPath p t)

/-- A layer followed by the value of a state is the value of the state pulled back. -/
def stateCell {L L' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L') (t : State L') :
    f.eval (letterValue D) (fun g => layerValue D g) ≫ t.value D ≅ (scanState f t).value D :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (scanActCell D f t.colouring) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ ((scanAct f t.colouring).effect.dropIso D t.pairs)

/-- A path followed by the value of a state is the value of the state pulled back. -/
def pathCell : {L L' : List PUnit.{u + 1}} → (p : Layers RibbonLayer L L') →
    (t : State L') → (pathValue D p ≫ t.value D ≅ (scanPath p t).value D)
  | _, _, .nil _, _ => λ_ _
  | _, _, .cons f p, t => α_ _ _ _ ≪≫ whiskerLeftIso _ (pathCell p t) ≪≫
      stateCell D f (scanPath p t)

end BordismPresentation.Push
