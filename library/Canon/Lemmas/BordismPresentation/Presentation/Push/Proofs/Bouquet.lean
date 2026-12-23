/-
The bouquet states and their standard closed composites.
-/
import Canon.Lemmas.BordismPresentation.Generation.NormalForm.ClosedStandard
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Paragraphs
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.PathScan
import Canon.Lemmas.BordismPresentation.Presentation.Rules.StandardCells

/-!
# Bouquets

The bouquet of a list of numbers has a colour for each entry, the first the newest, and as many
pairs of that colour as the entry says.  The path of a standard component scans to a new colour
with one pair for each torus, so the value of a bouquet is the standard closed composite of the
list, naturally in what stands behind each component.

## Main definitions

* `Push.pairsRunAppend`: the pairs of a concatenation.
* `Push.loops`, `Push.torusScan`, `Push.handlesScan`, `Push.componentScan`: the pairs of one
  component from the scans of its tori.
* `Push.componentState`: a component in front of the rest of a state.
* `Push.bouquet`, `Push.bouquetIso`: the bouquets and their values.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers)
open BordismPresentation.Generation

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The pairs of a concatenation are put in one list after the other. -/
def pairsRunAppend {q : ℕ} : (ps ps' : List (Fin q × Fin q)) →
    (pairsRun D (ps ++ ps') ≅ pairsRun D ps ≫ pairsRun D ps')
  | [], _ => (λ_ _).symm
  | _ :: ps, ps' => whiskerLeftIso _ (pairsRunAppend ps ps') ≪≫ (α_ _ _ _).symm

variable (h : D.RigidityLaw)

/-- The pairs of a component with `g` handles, of the newest colour. -/
abbrev loops (q g : ℕ) : List (Fin (q + 1) × Fin (q + 1)) :=
  List.replicate g (0, 0)

/-- The colouring of one circle by the newest colour. -/
abbrev newestLetter (q : ℕ) : NestColouring (q + 1) [letter.{u}] :=
  (0, PUnit.unit)

/-- The path of a torus. -/
abbrev torusPath : Layers RibbonLayer [letter.{u}] [letter.{u}] :=
  (ribbonReading D h).layers (toLayered (RibbonGen₁.m.comp RibbonGen₁.Δ)) []

/-- The path of a row of handles. -/
abbrev handlesPath (g : ℕ) : Layers RibbonLayer [letter.{u}] [letter.{u}] :=
  (ribbonReading D h).layers (toLayered (handles g)) []

/-- A torus scans to a pair of the colour of its circle. -/
def torusScan (q : ℕ) :
    pathValue D (torusPath.{w, v, u₁, u} D h) ≫
        Forest.openForest D.mul D.unit (q + 1) (newestLetter.{u} q) ≅
      Forest.openForest D.mul D.unit (q + 1) (newestLetter.{u} q) ≫
        Forest.pairAct D.mul (D.unit ≫ D.comul) 0 0 :=
  pathOpenCell D (torusPath D h) (newestLetter q) ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (λ_ _ ≪≫ λ_ _) ≪≫ ρ_ _)

/-- A row of handles scans to as many pairs of the colour of its circle. -/
def handlesScan (q : ℕ) : (g : ℕ) →
    (pathValue D (handlesPath.{w, v, u₁, u} D h g) ≫
        Forest.openForest D.mul D.unit (q + 1) (newestLetter.{u} q) ≅
      Forest.openForest D.mul D.unit (q + 1) (newestLetter.{u} q) ≫ pairsRun D (loops q g))
  | 0 => λ_ _ ≪≫ (ρ_ _).symm
  | g + 1 =>
    whiskerRightIso (Layers.evalAppend (letterValue D) (fun f => layerValue D f)
        (torusPath D h) (handlesPath D h g)) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (handlesScan q g) ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (torusScan D h q) _ ≪≫ α_ _ _ _

/-- The value of a standard component is its path. -/
def componentPathIso (g : ℕ) :
    MappingClass.surface D g ≅
      layerValue D (.cup ([] : List PUnit.{u + 1})) ≫
        pathValue D (handlesPath.{w, v, u₁, u} D h g) ≫ layerValue D (.cap []) :=
  (eqToIso (MappingClass.sentence_closedComponent.{w, v, u₁, u} D g).symm ≪≫
      closedPathIso h (closedComponentSentence g)) ≪≫
      Layers.evalAppend (letterValue D) (fun f => layerValue D f) _ _ ≪≫
      whiskerRightIso (ρ_ _) _ ≪≫
      whiskerLeftIso _ (Layers.evalAppend (letterValue D) (fun f => layerValue D f) _ _ ≪≫
        whiskerLeftIso _ (ρ_ _))

/-- A component added, given its pairs and dropped is its surface in front of the added colours. -/
def componentScan (q g : ℕ) :
    Forest.addAll D.unit q ≫ Forest.cupHead D.unit (Forest.slots D.obj q) ≫
        pairsRun D (loops q g) ≫ Forest.capHead D.counit (Forest.slots D.obj q) ≅
      MappingClass.surface D g ≫ Forest.addAll D.unit q :=
  (whiskerRightIso (componentPathIso.{w, v, u₁, u} D h g) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (α_ _ _ _ ≪≫
      whiskerLeftIso _ (scanActCell D (.of (.cap [])) (PUnit.unit : NestColouring q [])) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (handlesScan D h q g) _ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫
      whiskerRightIso (scanActCell D (.of (.cup [])) (newestLetter q) ≪≫ ρ_ _) _ ≪≫
    α_ _ _ _).symm

/-- A component in front of what stands behind it: its pairs, dropped before those of the rest,
are its surface. -/
def componentState (g : ℕ) (t : State.{u} []) :
    (⟨t.count + 1, PUnit.unit,
        loops t.count g ++ t.pairs.map fun x => (x.1.succ, x.2.succ)⟩ : State.{u} []).value D ≅
      MappingClass.surface D g ≫ t.value D :=
  α_ _ _ _ ≪≫
    whiskerLeftIso _
      (whiskerLeftIso _ (whiskerRightIso (pairsRunAppend D _ _) _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
            whiskerRightIso (capPairs D t.pairs).symm _ ≪≫ α_ _ _ _) ≪≫
          (α_ _ _ _).symm) ≪≫
        (α_ _ _ _).symm) ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso (componentScan.{w, v, u₁, u} D h t.count g) _ ≪≫
    α_ _ _ _

/-- The pairs of the bouquet of a list. -/
def bouquetPairs : (hs : List ℕ) → List (Fin hs.length × Fin hs.length)
  | [] => []
  | g :: hs => loops hs.length g ++ (bouquetPairs hs).map fun x => (x.1.succ, x.2.succ)

/-- The bouquet of a list. -/
abbrev bouquet (hs : List ℕ) : State.{u} [] :=
  ⟨hs.length, PUnit.unit, bouquetPairs hs⟩

/-- The value of a bouquet is the standard closed composite of its list. -/
def bouquetIso : (hs : List ℕ) →
    ((bouquet.{u} hs).value D ≅ StandardHandle.closed D hs)
  | [] => λ_ _ ≪≫ λ_ _
  | g :: hs => componentState D h g (bouquet hs) ≪≫ whiskerLeftIso _ (bouquetIso hs)

end BordismPresentation.Push
