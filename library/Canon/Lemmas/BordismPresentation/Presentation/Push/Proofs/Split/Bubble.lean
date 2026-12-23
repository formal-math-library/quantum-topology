/-
The loop of μ† and μ at the head scans to pair steps.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.BubbleFrame
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Split.Matched
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Split.PairSteps
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.RibbonLaws

/-!
# The bubble at the head

By the Modularity relation `μ†` followed by `μ` is the bubble with a twist and an inverse twist.
At the right frame it opens a unit, inserts a loop at its cup, reads the associator, twists the
two legs and reverses.  Each of these scans to a pair step, so the split of the newest colour
followed by the join does, at every state.

## Main results

* `Push.scansToSteps_muLoop`: `μ†` followed by `μ` at the head scans to pair steps.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare SymmetricMonoidalBicategoryData)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorHom tensorHom₂ tensorId)
open Canon.SymmetricMonoidalComputad (Word Sentence LayerReading)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

/-- The first input of a loop at a unit: a cell on the first of two inputs. -/
abbrev firstInput (f : Sentence LoopHom.{u} .unit circle) :
    Sentence LoopHom.{u} circle (.tensor circle circle) :=
  .comp (.leftUnitorInv circle) (.tensor f (.id circle))

/-- The right frame as a sentence. -/
abbrev rightFrameSentence : Sentence LoopHom.{u} circle (.tensor circle circle) :=
  .comp (.leftUnitorInv circle) (.comp (.tensor (.of LoopHom.pair) (.id circle))
    (.comp (.assoc circle circle circle) (.tensor (.id circle) loopPants)))

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}
  (hb : BalancedPseudomonoid.BalanceLaw N.symmetric.syllepsis D.mul D.braid D.twist)
  (ht : ∀ q, (Forest.ColourMap.transpose D.mul q).IsNatural D.assoc D.leftUnit)
  (hj : ∀ q, (Forest.ColourMap.join D.assoc D.braid q).IsBraidNatural D.unit D.braid D.assoc
    D.leftUnit)
  (ha : ∀ q, (Forest.ColourMap.add D.mul D.unit q).IsNatural D.assoc D.leftUnit)
  {h : D.RigidityLaw}

/-- The loop opened and the loop closed at the cup are matched in the pair steps. -/
theorem isMatchedLoop_loops :
    IsMatchedLoop h (stepCells (PairStep.{w, v, u₁, u} D)) (f := loopCup)
        (g := .comp (.of LoopHom.pair) loopPants) (loopAtCup D) ∧
      IsMatchedLoop h (stepCells (PairStep.{w, v, u₁, u} D))
        (f := .comp (.of LoopHom.pair) loopPants) (g := loopCup) (loopAtCupClose D) := by
  refine ⟨fun l => ⟨_, ?_, matches_loopHead h l⟩, fun l => ⟨_, ?_, matches_loopCloseHead h l⟩⟩
  · rintro ⟨q, ⟨c, cs⟩, ps⟩
    erw [conjugateCell_loopHead]
    exact mem_loopInsert c cs ps (.push cs (.loop c ps))
  · rintro ⟨q, ⟨c, cs⟩, ps⟩
    erw [conjugateCell_loopCloseHead]
    exact mem_loopDelete c cs ps (.pull cs (.loop c ps))

include hb ht hj ha

variable (hP : ∀ q, Forest.HeadPentagon D.assoc (Forest.slots D.obj q))
include hP

/-- The loop at a unit and the right frame followed by pants are matched in the pair steps. -/
theorem isMatchedLoop_loopFrame :
    IsMatchedLoop h (stepCells (PairStep.{w, v, u₁, u} D))
        (f := .comp (firstInput (.comp (.of LoopHom.pair) loopPants)) loopPants)
        (g := .comp rightFrameSentence loopPants) (loopFrameIso D).hom ∧
      IsMatchedLoop h (stepCells (PairStep.{w, v, u₁, u} D))
        (f := .comp rightFrameSentence loopPants)
        (g := .comp (firstInput (.comp (.of LoopHom.pair) loopPants)) loopPants)
        (loopFrameIso D).inv := by
  have hS := isScanStable_pairStep.{w, v, u₁, u} hb ht hj ha
  have hI := SymmetricMonoidalBicategoryData.isLayerCongruence_isIdentification
    (obj := letterValue.{w, v, u₁, u} D) (hom := fun f => layerValue D f)
  let U : Sentence LoopHom.{u} circle (.tensor .unit circle) := .leftUnitorInv circle
  let P : Sentence LoopHom.{u} (.tensor .unit circle) (.tensor (.tensor circle circle) circle) :=
    .tensor (.of LoopHom.pair) (.id circle)
  let A : Sentence LoopHom.{u} (.tensor (.tensor circle circle) circle)
    (.tensor circle (.tensor circle circle)) := .assoc circle circle circle
  let M₁ : Sentence LoopHom.{u} (.tensor (.tensor circle circle) circle) (.tensor circle circle) :=
    .tensor loopPants (.id circle)
  let M₂ : Sentence LoopHom.{u} (.tensor circle (.tensor circle circle)) (.tensor circle circle) :=
    .tensor (.id circle) loopPants
  have s₁ := isMatchedLoop_identification (h := h) hS
    ((((((LayerReading.matches_compTensorRight (R := loopReading D h) (.of LoopHom.pair) loopPants
        circle).symm hI).whiskerLeft hI U).trans hI
      ((LayerReading.isMatched_compAssoc (R := loopReading D h) hI U P M₁).symm hI)).whiskerRight
        hI loopPants).trans hI
      (LayerReading.isMatched_compAssoc (R := loopReading D h) hI (.comp U P) M₁ loopPants))
  have s₃ := isMatchedLoop_identification (h := h) hS
    (((((LayerReading.isMatched_compAssoc (R := loopReading D h) hI A M₂ loopPants).symm
        hI).whiskerLeft hI (.comp U P)).trans hI
      ((LayerReading.isMatched_compAssoc (R := loopReading D h) hI (.comp U P) (.comp A M₂)
        loopPants).symm hI)).trans hI
      ((LayerReading.isMatched_compAssoc (R := loopReading D h) hI U P (.comp A M₂)).whiskerRight
        hI loopPants))
  have s₂ := isMatchedLoop_of_trivial (h := h) hS (η := D.assoc)
    (f := .comp M₁ loopPants) (g := .comp A (.comp M₂ loopPants))
    (m := fun l => assocHead D l) (fun l => matches_assocHead D h l)
    (by
      rintro l ⟨q, ⟨c, cs⟩, ps⟩
      exact ⟨rfl, conjugateCell_assocHead c cs ps (Forest.isCompatible_merge_act hP ht _ c)⟩)
  have k := isMatchedLoop_comp hS (isMatchedLoop_comp hS s₁.1
    (isMatchedLoop_whiskerLeft hS (.comp U P) s₂.1)) s₃.1
  have k' := isMatchedLoop_comp hS (isMatchedLoop_comp hS s₃.2
    (isMatchedLoop_whiskerLeft hS (.comp U P) s₂.2)) s₁.2
  have ec : N.monoidal.tensorCompRight (D.unit ≫ D.comul) D.mul D.obj =
      (SymmetricMonoidalBicategoryData.compTensorRight (D.unit ≫ D.comul) D.mul D.obj).symm := by
    rfl
  refine ⟨(congrArg (IsMatchedLoop h (stepCells (PairStep.{w, v, u₁, u} D))) ?_).mp k,
    (congrArg (IsMatchedLoop h (stepCells (PairStep.{w, v, u₁, u} D))) ?_).mp k'⟩
  · simp only [loopFrameIso, ec, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Category.assoc]
    rfl
  · simp only [loopFrameIso, ec, Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv,
      Category.assoc]
    erw [Iso.trans_inv]
    simp only [Category.assoc]
    rfl

variable (hT : ∀ q, Forest.HeadTriangle D.assoc D.leftUnit D.rightUnit (Forest.slots D.obj q))
include hT

/-- The unit on the first input is matched in the pair steps. -/
theorem isMatchedLoop_unitSection :
    IsMatchedLoop h (stepCells (PairStep.{w, v, u₁, u} D))
        (f := .comp (firstInput loopCup) loopPants) (g := .id circle) (unitSection' D).hom ∧
      IsMatchedLoop h (stepCells (PairStep.{w, v, u₁, u} D))
        (f := .id circle) (g := .comp (firstInput loopCup) loopPants) (unitSection' D).inv := by
  have hS := isScanStable_pairStep.{w, v, u₁, u} hb ht hj ha
  have hI := SymmetricMonoidalBicategoryData.isLayerCongruence_isIdentification
    (obj := letterValue.{w, v, u₁, u} D) (hom := fun f => layerValue D f)
  let U : Sentence LoopHom.{u} circle (.tensor .unit circle) := .leftUnitorInv circle
  have s₁ := isMatchedLoop_identification (h := h) hS
    (LayerReading.isMatched_compAssoc (R := loopReading D h) hI U (.tensor loopCup (.id circle))
      loopPants)
  have s₃ := isMatchedLoop_identification (h := h) hS
    (LayerReading.isMatched_leftUnitorCounit (R := loopReading D h) hI circle)
  have s₂ := isMatchedLoop_of_trivial (h := h) hS (η := D.leftUnit)
    (f := .comp (.tensor loopCup (.id circle)) loopPants) (g := .leftUnitor circle)
    (m := fun l => leftUnitHead D l) (fun l => matches_leftUnitHead D h l)
    (by
      rintro l ⟨q, ⟨c, cs⟩, ps⟩
      exact ⟨rfl, conjugateCell_leftUnitHead c cs ps
        (Forest.isCompatible_absorb_act hP hT ht _ c)⟩)
  have k := isMatchedLoop_comp hS s₁.1
    (isMatchedLoop_comp hS (isMatchedLoop_whiskerLeft hS U s₂.1) s₃.1)
  have k' := isMatchedLoop_comp hS (isMatchedLoop_comp hS s₃.2
    (isMatchedLoop_whiskerLeft hS U s₂.2)) s₁.2
  exact ⟨k, k'⟩

/-- The bubble with a twist and an inverse twist is matched in the pair steps. -/
theorem isMatchedLoop_twistBubble (hD : D.IsRibbon) :
    IsMatchedLoop h (stepCells (PairStep.{w, v, u₁, u} D)) (f := .id circle) (g := .id circle)
      (D.bubble D.twist.hom D.twist.inv) := by
  have hS := isScanStable_pairStep.{w, v, u₁, u} hb ht hj ha
  have hI := SymmetricMonoidalBicategoryData.isLayerCongruence_isIdentification
    (obj := letterValue.{w, v, u₁, u} D) (hom := fun f => layerValue D f)
  have sec := isMatchedLoop_unitSection (h := h) hb ht hj ha hP hT
  have loops := isMatchedLoop_loops (D := D) (h := h)
  have frame := isMatchedLoop_loopFrame (h := h) hb ht hj ha hP
  have o₁ := isMatchedLoop_whiskerRight (isMatchedLoop_whiskerLeft hS (.leftUnitorInv circle)
    (isMatchedLoop_tensorLetter loops.1)) loopPants
  have o₂ := isMatchedLoop_whiskerRight (isMatchedLoop_whiskerLeft hS (.leftUnitorInv circle)
    (isMatchedLoop_tensorLetter loops.2)) loopPants
  have r := isMatchedLoop_identification (h := h) hS
    (LayerReading.isMatched_compId (R := loopReading D h) hI rightFrameSentence)
  have t := isMatchedLoop_whiskerRight (isMatchedLoop_comp hS r.2 (isMatchedLoop_comp hS
    (isMatchedLoop_whiskerLeft hS rightFrameSentence
      (isMatchedLoop_twists (h := h) hS (fun hz => PairStep.planar hz))) r.1)) loopPants
  have key := isMatchedLoop_comp hS sec.2 (isMatchedLoop_comp hS o₁ (isMatchedLoop_comp hS frame.1
    (isMatchedLoop_comp hS t (isMatchedLoop_comp hS frame.2
      (isMatchedLoop_comp hS o₂ sec.1)))))
  rw [bubble_rightFrame D hD]
  exact key

/-- **`μ†` followed by `μ` at the head scans to pair steps.** -/
theorem scansToSteps_muLoop (hD : D.IsRibbon) (hM : D.ModularityLaw) (L : List PUnit.{u + 1}) :
    ScansToSteps (PairStep.{w, v, u₁, u} D) (muDaggerHead D L ≫ muHead D L) := by
  have h₀ : D.RigidityLaw := rigidityLaw_of_isRibbon hD
  have k := isMatchedLoop_twistBubble (h := h₀) hb ht hj ha hP hT hD
  rw [hM.1] at k
  obtain ⟨m, hm, hl⟩ := k L
  have e : m = muDaggerHead D L ≫ muHead D L :=
    hl.move_eq ((matches_muDaggerHead h₀ L).trans (matches_muHead h₀ L))
  exact e ▸ hm

end BordismPresentation.Push
