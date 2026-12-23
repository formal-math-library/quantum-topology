/-
`u ◁ ε†` and `u ◁ ε` are matched in the steps.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.LoopSteps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.Loops
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.LoopFrame

/-!
# The cells of the loop at the cup are matched

The copants are read by their left frame, whose pair is no sentence of generators.  So the cells
are followed through sentences in the generators and a pair, read by the same paths: `ε†` at the
left frame opens a unit, opens a loop at its cup and reads the associator backwards, and behind a
cup the opened loop scans to steps.

## Main definitions

* `Push.LoopHom`, `Push.loopReading`: the generators with a pair, and their reading.

## Main results

* `Push.isMatchedParagraph_loopOpen`, `Push.isMatchedParagraph_loopClose`: the hypotheses on
  loops of `Push.HasStructuralMoves.isMatchedParagraph_epsilonDagger` and its dual.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare SymmetricMonoidalBicategoryData)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers IsLayerCongruence tensorHom
  tensorHom₂ tensorObj)
open Canon.SymmetricMonoidalComputad (Word Sentence PathReading LayerReading)

noncomputable section

namespace BordismPresentation.Push

/-- The stages of `ε†` at the left frame, behind a 1-cell, compose to it. -/
theorem openStages {B : Type u₁} [Bicategory.{w, v} B] {o a₀ b c c' d : B} (u : o ⟶ a₀)
    {r : a₀ ⟶ b} {t t' : b ⟶ d} {p : b ⟶ c} {q : c ⟶ d} {aI : c ⟶ c'} {k : c' ⟶ d}
    {m : d ⟶ a₀} {Δ : a₀ ⟶ d} (U : 𝟙 a₀ ⟶ (r ≫ t) ≫ m) (θ : t ⟶ t') (C : t' ≅ p ≫ q)
    (A : q ≫ m ⟶ aI ≫ k ≫ m) (I : r ≫ p ≫ aI ≫ k ≅ Δ) :
    u ◁ U ≫ u ◁ (r ◁ θ) ▷ m ≫
      u ◁ ((whiskerRightIso (whiskerLeftIso r C ≪≫ (α_ _ _ _).symm) m ≪≫ α_ _ _ _).hom ≫
        (r ≫ p) ◁ A ≫ (whiskerLeftIso (r ≫ p) (α_ aI k m).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (α_ r p (aI ≫ k)) m ≪≫ whiskerRightIso I m).hom) =
      u ◁ ((U ≫ (r ◁ (θ ≫ C.hom)) ▷ m ⊗≫ (r ≫ p) ◁ A ⊗≫ 𝟙 ((r ≫ p ≫ aI ≫ k) ≫ m)) ≫
        I.hom ▷ m) := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The stages of `ε` at the left frame, behind a 1-cell, compose to it. -/
theorem closeStages {B : Type u₁} [Bicategory.{w, v} B] {o a₀ b c c' d : B} (u : o ⟶ a₀)
    {r : a₀ ⟶ b} {t t' : b ⟶ d} {p : b ⟶ c} {q : c ⟶ d} {aI : c ⟶ c'} {k : c' ⟶ d}
    {m : d ⟶ a₀} {Δ : a₀ ⟶ d} (U : (r ≫ t) ≫ m ⟶ 𝟙 a₀) (θ : t' ⟶ t) (C : t' ≅ p ≫ q)
    (A : aI ≫ k ≫ m ⟶ q ≫ m) (I : r ≫ p ≫ aI ≫ k ≅ Δ) :
    u ◁ (((whiskerLeftIso (r ≫ p) (α_ aI k m).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (α_ r p (aI ≫ k)) m ≪≫ whiskerRightIso I m).inv ≫ (r ≫ p) ◁ A) ≫
        (whiskerRightIso (whiskerLeftIso r C ≪≫ (α_ _ _ _).symm) m ≪≫ α_ _ _ _).inv) ≫
      u ◁ (r ◁ θ) ▷ m ≫ u ◁ U =
      u ◁ (I.inv ▷ m ≫ 𝟙 ((r ≫ p ≫ aI ≫ k) ≫ m) ⊗≫ (r ≫ p) ◁ A ⊗≫
        (r ◁ (C.inv ≫ θ)) ▷ m ≫ U) := by
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv, whiskerRightIso_inv]
  bicategory

attribute [local instance] Canon.Bridge.symMon

/-- The generating 1-morphisms with a pair. -/
inductive LoopHom : Word PUnit.{u + 1} → Word PUnit.{u + 1} → Type u
  /-- A generator. -/
  | gen {x y : Word PUnit.{u + 1}} (g : GeneratorHom x y) : LoopHom x y
  /-- The pair. -/
  | pair : LoopHom .unit (.tensor circle circle)

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- The values of the generators and the pair. -/
@[reducible]
def loopValue : {a b : Word PUnit.{u + 1}} → LoopHom a b →
    (a.eval (letterValue D) ⟶ b.eval (letterValue D))
  | _, _, .gen g => generatorValue D g
  | _, _, .pair => D.unit ≫ D.comul

/-- The readings of the generators and the pair. -/
def loopGenerator (h : D.RigidityLaw) : {a b : Word PUnit.{u + 1}} → (g : LoopHom a b) →
    PathReading (letterValue D) RibbonLayer (fun f => layerValue D f) a b (loopValue D g)
  | _, _, .gen g => generatorReading D h g
  | _, _, .pair => pairReading D

/-- The reading of sentences in the generators and a pair. -/
abbrev loopReading (h : D.RigidityLaw) :
    LayerReading (letterValue D) (fun g => loopValue D g) RibbonLayer
      (fun f => layerValue D f) :=
  .ofGenerators (fun g => (loopGenerator D h g).path) (fun g => (loopGenerator D h g).square)

/-- The cup as a sentence. -/
abbrev loopCup : Sentence LoopHom.{u} .unit circle :=
  .of (.gen .cup)

/-- The pants as a sentence. -/
abbrev loopPants : Sentence LoopHom.{u} (.tensor circle circle) circle :=
  .of (.gen .pants)

/-- A 1-morphism put on a second input by the right unitor. -/
abbrev secondInput {y : Word PUnit.{u + 1}} (f : Sentence LoopHom.{u} .unit y) :
    Sentence LoopHom.{u} circle (.tensor circle y) :=
  .comp (.rightUnitor circle) (.tensor (.id circle) f)

/-- A cell put in front of a path behind one layer, along the values of the concatenations. -/
theorem member_behindLayer {L L' L'' L₃ : List PUnit.{u + 1}} (c : Layer RibbonLayer L L')
    {r r' : Layers RibbonLayer L' L''} (θ : pathValue D r ⟶ pathValue D r')
    (q : Layers RibbonLayer L'' L₃) :
    (Layers.evalAppend (letterValue D) (fun g => layerValue D g) (.cons c (.nil _))
        (r.append q)).hom ≫
      pathValue D (.cons c (.nil _)) ◁
        ((r.evalAppend (letterValue D) (fun g => layerValue D g) q).hom ≫
          ((Layers.evalAppend (letterValue D) (fun g => layerValue D g) (.nil _) r).hom ≫
            pathValue D (.nil _) ◁
              ((Layers.evalAppend (letterValue D) (fun g => layerValue D g) (.nil _) r).hom ≫
                pathValue D (.nil _) ◁ θ ≫
                (Layers.evalAppend (letterValue D) (fun g => layerValue D g) (.nil _) r').inv) ≫
            (Layers.evalAppend (letterValue D) (fun g => layerValue D g) (.nil _) r').inv) ▷
              pathValue D q ≫
          (r'.evalAppend (letterValue D) (fun g => layerValue D g) q).inv) ≫
      (Layers.evalAppend (letterValue D) (fun g => layerValue D g) (.cons c (.nil _))
        (r'.append q)).inv =
    (Layers.evalAppend (letterValue D) (fun g => layerValue D g) (.cons c r) q).hom ≫
      (c.eval (letterValue D) (fun g => layerValue D g) ◁ θ) ▷ pathValue D q ≫
        (Layers.evalAppend (letterValue D) (fun g => layerValue D g) (.cons c r') q).inv := by
  simp only [Layers.evalAppend, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp only [Layers.eval]
  bicategory

variable {D} (h : D.RigidityLaw)

/-- The loop opened at the cup matches its cell at the head. -/
theorem matches_loopHead (L : List PUnit.{u + 1}) :
    (loopReading D h).Matches (f := loopCup) (g := .comp (.of .pair) loopPants) (loopAtCup D) L
      (loopHead D L) :=
  isNatural_loopHead D L

/-- The loop closed at the cup matches its cell at the head. -/
theorem matches_loopCloseHead (L : List PUnit.{u + 1}) :
    (loopReading D h).Matches (f := .comp (.of .pair) loopPants) (g := loopCup) (loopAtCupClose D)
      L (loopCloseHead D L) :=
  isNatural_loopCloseHead D L

/-- The cup on the second input followed by pants. -/
abbrev loopStage₁ : Sentence LoopHom.{u} circle circle :=
  .comp (secondInput loopCup) loopPants

/-- The associator on the inputs behind a pair. -/
abbrev pairShift : Sentence LoopHom.{u} (.tensor circle (.tensor circle circle))
    (.tensor circle circle) :=
  .comp (.assocInv circle circle circle) (.tensor loopPants (.id circle))

variable {Q : CellClass.{w, v, u₁, u} D}

variable (Q) in
/-- A cell between sentences in the generators and a pair matches members of the class. -/
def IsMatchedLoop {x y : Word PUnit.{u + 1}} {f g : Sentence LoopHom x y}
    (η : f.eval (letterValue D) (fun z => loopValue D z) ⟶
      g.eval (letterValue D) (fun z => loopValue D z)) : Prop :=
  ∀ l : List PUnit.{u + 1}, ∃ m, Q (p := (loopReading D h).layers f l)
    (q := (loopReading D h).layers g l) m ∧ (loopReading D h).Matches η l m

section Matched

variable (hQ : HasStructuralMoves Q h)
include hQ

/-- The unit opened on the second input is matched. -/
theorem isMatchedLoop_unitOpen (hρi : IsMatchedParagraph Q h (.ofGen RibbonGen₂.rhoInv)) :
    IsMatchedLoop h Q (f := .id circle) (g := loopStage₁) (unitSection D).inv := fun l => by
  obtain ⟨m, hm, hl⟩ := hQ.isMatchedParagraph_unitOpenPara hρi l
  have e := eq_of_heq ((eval₂_translate D unitOpenPara.{u}).symm.trans (heq_normCell D _ rfl rfl
    HEq.rfl
    (by simp only [SymMonBicat.normIso]
        repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
        exact HEq.rfl)))
  rw [e, (dataValue_unitPara D).2] at hl
  exact ⟨m, hm, hl⟩

/-- The associator read backwards through the pants is matched. -/
theorem isMatchedLoop_assocInsert (hαi : IsMatchedParagraph Q h (.ofGen RibbonGen₂.alphaInv)) :
    IsMatchedLoop h Q (f := .comp (.tensor (.id circle) loopPants) loopPants)
      (g := .comp (.assocInv circle circle circle)
        (.comp (.tensor loopPants (.id circle)) loopPants))
      (Pseudomonoid.assocInv D.mul D.assoc).hom := fun l => by
  obtain ⟨m, hm, hl⟩ := hQ.isMatchedParagraph assocInsertPara
    (by repeat' first | exact hαi | constructor) l
  have e := eq_of_heq ((eval₂_translate D assocInsertPara.{u}).symm.trans (heq_normCell D _ rfl rfl
    (by simp only [SymMonBicat.normIso]
        repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
        exact HEq.rfl)
    (by simp only [SymMonBicat.normIso]
        repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
        exact HEq.rfl)))
  rw [e, (dataValue_assocShiftPara D).2] at hl
  exact ⟨m, hm, hl⟩

/-- The unit closed on the second input is matched. -/
theorem isMatchedLoop_unitClose (hρ : IsMatchedParagraph Q h (.ofGen RibbonGen₂.rho)) :
    IsMatchedLoop h Q (f := loopStage₁) (g := .id circle) (unitSection D).hom := fun l => by
  obtain ⟨m, hm, hl⟩ := hQ.isMatchedParagraph_unitClosePara hρ l
  have e := eq_of_heq ((eval₂_translate D unitClosePara.{u}).symm.trans (heq_normCell D _ rfl rfl
    (by simp only [SymMonBicat.normIso]
        repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
        exact HEq.rfl)
    HEq.rfl))
  rw [e, (dataValue_unitPara D).1] at hl
  exact ⟨m, hm, hl⟩

/-- The associator through the pants is matched. -/
theorem isMatchedLoop_assocCancel (hα : IsMatchedParagraph Q h (.ofGen RibbonGen₂.alpha)) :
    IsMatchedLoop h Q
      (f := .comp (.assocInv circle circle circle)
        (.comp (.tensor loopPants (.id circle)) loopPants))
      (g := .comp (.tensor (.id circle) loopPants) loopPants)
      (Pseudomonoid.assocInv D.mul D.assoc).inv := fun l => by
  obtain ⟨m, hm, hl⟩ := hQ.isMatchedParagraph assocCancelPara
    (by repeat' first | exact hα | constructor) l
  have e := eq_of_heq ((eval₂_translate D assocCancelPara.{u}).symm.trans (heq_normCell D _ rfl rfl
    (by simp only [SymMonBicat.normIso]
        repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
        exact HEq.rfl)
    (by simp only [SymMonBicat.normIso]
        repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
        exact HEq.rfl)))
  rw [e, (dataValue_assocShiftPara D).1] at hl
  exact ⟨m, hm, hl⟩

omit hQ in
/-- An invertible matched cell is matched in both directions. -/
theorem isMatchedLoop_of_isMatched {x y : Word PUnit.{u + 1}} {f g : Sentence LoopHom x y}
    {η : f.eval (letterValue D) (fun z => loopValue D z) ≅
      g.eval (letterValue D) (fun z => loopValue D z)}
    (hη : (loopReading D h).IsMatched (fun {_ _ _ _} m => IsInvertible Q m) η) :
    IsMatchedLoop h Q η.hom ∧ IsMatchedLoop h Q η.inv :=
  ⟨fun l => let ⟨m, hm, hl⟩ := hη l; ⟨m.hom, hm.1, hl⟩,
    fun l => let ⟨m, hm, hl⟩ := hη l; ⟨m.inv, hm.2, LayerReading.Matches.inv hl⟩⟩

/-- Composites of matched cells are matched. -/
theorem IsMatchedLoop.comp {x y : Word PUnit.{u + 1}} {f g k : Sentence LoopHom x y}
    {η : f.eval (letterValue D) (fun z => loopValue D z) ⟶
      g.eval (letterValue D) (fun z => loopValue D z)}
    {θ : g.eval (letterValue D) (fun z => loopValue D z) ⟶
      k.eval (letterValue D) (fun z => loopValue D z)}
    (hη : IsMatchedLoop h Q η) (hθ : IsMatchedLoop h Q θ) : IsMatchedLoop h Q (η ≫ θ) :=
  fun l =>
  let ⟨m, hm, hl⟩ := hη l
  let ⟨n, hn, hl'⟩ := hθ l
  ⟨m ≫ n, hQ.congruence.comp hm hn, hl.trans hl'⟩

/-- A matched cell behind a sentence is matched. -/
theorem IsMatchedLoop.whiskerLeft {x y z : Word PUnit.{u + 1}} (f : Sentence LoopHom x y)
    {g g' : Sentence LoopHom y z}
    {η : g.eval (letterValue D) (fun z => loopValue D z) ⟶
      g'.eval (letterValue D) (fun z => loopValue D z)}
    (hη : IsMatchedLoop h Q η) :
    IsMatchedLoop h Q (f := .comp f g) (g := .comp f g')
      (f.eval (letterValue D) (fun z => loopValue D z) ◁ η) := fun l => by
  obtain ⟨n, hn, hl⟩ := hη l
  refine ⟨_, hQ.congruence.prependPath _ hn, ?_⟩
  simpa using (LayerReading.Matches.refl (R := loopReading D h) f l).hcomp hl

end Matched

section Congruent

variable {P : ∀ {L L' : List PUnit.{u + 1}} {p q : Layers RibbonLayer L L'},
    (p.eval (letterValue D) (fun f => layerValue D f) ≅
      q.eval (letterValue D) (fun f => layerValue D f)) → Prop}
  (hc : IsLayerCongruence (obj := letterValue D) (hom := fun f => layerValue D f) P)
include hc

/-- The left frame is the copants by no move. -/
theorem isMatched_loopFrame :
    (loopReading D h).IsMatched P
      (f := .comp (.rightUnitor circle) (.comp (.tensor (.id circle) (.of LoopHom.pair)) pairShift))
      (g := .of (.gen .copants)) (MappingClass.leftFrameIso D h) :=
  LayerReading.isMatched_of_pathReading _ (r := frameReading D) rfl rfl fun l =>
    ⟨Iso.refl _, hc.refl _,
      BicatSquare.isNatural_changeSides ((frameReading D).square l) _ _⟩

/-- Behind a pair on the second input the comparisons with composites are matched. -/
theorem isMatched_secondInputComp :
    (loopReading D h).IsMatched P
      (f := .comp (secondInput (.comp (.of LoopHom.pair) loopPants)) loopPants)
      (g := .comp (.comp (.rightUnitor circle) (.tensor (.id circle) (.of LoopHom.pair)))
        (.comp (.tensor (.id circle) loopPants) loopPants))
      (whiskerRightIso (whiskerLeftIso _
        (N.monoidal.tensorCompLeft D.obj (D.unit ≫ D.comul) D.mul) ≪≫ (α_ _ _ _).symm) D.mul ≪≫
        α_ _ _ _) := by
  have hA := (((LayerReading.isMatched_idComp (R := loopReading D h) hc (.id circle)).symm
      hc).tensor hc (LayerReading.IsMatched.refl (R := loopReading D h) hc
        (.comp (.of LoopHom.pair) loopPants))).trans hc
    (LayerReading.isMatched_tensorComp (R := loopReading D h) hc (.id circle) (.of LoopHom.pair)
      loopPants (LayerReading.slides_id hc circle))
  exact (((hA.whiskerLeft hc (.rightUnitor circle)).trans hc
      ((LayerReading.isMatched_compAssoc (R := loopReading D h) hc _ _ _).symm hc)).whiskerRight hc
        loopPants).trans hc (LayerReading.isMatched_compAssoc (R := loopReading D h) hc _ _ _)

/-- The associator read backwards leads to the left frame and pants. -/
theorem isMatched_secondInputFrame :
    (loopReading D h).IsMatched P
      (f := .comp (.comp (.rightUnitor circle) (.tensor (.id circle) (.of LoopHom.pair)))
        (.comp (.assocInv circle circle circle) (.comp (.tensor loopPants (.id circle)) loopPants)))
      (g := .comp (.of (.gen .copants)) loopPants)
      (whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (α_ _ _ _) D.mul ≪≫
        whiskerRightIso (MappingClass.leftFrameIso D h) D.mul) := by
  have h₁ := ((LayerReading.isMatched_compAssoc (R := loopReading D h) hc
      (.assocInv circle circle circle) (.tensor loopPants (.id circle)) loopPants).symm
      hc).whiskerLeft hc (.comp (.rightUnitor circle) (.tensor (.id circle) (.of LoopHom.pair)))
  have h₂ := (LayerReading.isMatched_compAssoc (R := loopReading D h) hc
    (.comp (.rightUnitor circle) (.tensor (.id circle) (.of LoopHom.pair))) pairShift
      loopPants).symm hc
  have h₃ := (LayerReading.isMatched_compAssoc (R := loopReading D h) hc (.rightUnitor circle)
    (.tensor (.id circle) (.of LoopHom.pair)) pairShift).whiskerRight hc loopPants
  exact h₁.trans hc (h₂.trans hc (h₃.trans hc ((isMatched_loopFrame h hc).whiskerRight hc
    loopPants)))

end Congruent

/-- A cell between sentences in the generators and a pair matches cells which scan to steps. -/
def ScansLoop {x y : Word PUnit.{u + 1}} {f g : Sentence LoopHom x y}
    (η : f.eval (letterValue D) (fun z => loopValue D z) ⟶
      g.eval (letterValue D) (fun z => loopValue D z)) : Prop :=
  ∀ l : List PUnit.{u + 1}, ∃ m, ScansToSteps (Step.{w, v, u₁, u} D)
    (p := (loopReading D h).layers f l) (q := (loopReading D h).layers g l) m ∧
      (loopReading D h).Matches η l m

/-- A matched cell scans to steps. -/
theorem IsMatchedLoop.scansLoop {x y : Word PUnit.{u + 1}} {f g : Sentence LoopHom x y}
    {η : f.eval (letterValue D) (fun z => loopValue D z) ⟶
      g.eval (letterValue D) (fun z => loopValue D z)}
    (hη : IsMatchedLoop h (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) η) : ScansLoop h η :=
  fun l => let ⟨m, hm, hl⟩ := hη l; ⟨m, hm [], hl⟩

/-- Composites of cells scanning to steps scan to steps. -/
theorem ScansLoop.comp (hS : IsScanStable (Step.{w, v, u₁, u} D)) {x y : Word PUnit.{u + 1}}
    {f g k : Sentence LoopHom x y}
    {η : f.eval (letterValue D) (fun z => loopValue D z) ⟶
      g.eval (letterValue D) (fun z => loopValue D z)}
    {θ : g.eval (letterValue D) (fun z => loopValue D z) ⟶
      k.eval (letterValue D) (fun z => loopValue D z)}
    (hη : ScansLoop h η) (hθ : ScansLoop h θ) : ScansLoop h (η ≫ θ) := fun l =>
  let ⟨m, hm, hl⟩ := hη l
  let ⟨n, hn, hl'⟩ := hθ l
  ⟨m ≫ n, fun t => by rw [conjugateCell_comp]; exact hS.comp (hm t) (hn t), hl.trans hl'⟩

variable (hS : IsScanStable (Step.{w, v, u₁, u} D))
  (hQ : HasStructuralMoves (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) h)
include hS hQ

/-- A cell on the second input followed by pants, behind a cup, scans to steps when it does at
the head. -/
theorem scansLoop_behindCup {f g : Sentence LoopHom.{u} .unit circle}
    {η : f.eval (letterValue D) (fun z => loopValue D z) ⟶
      g.eval (letterValue D) (fun z => loopValue D z)}
    (hη : ScansLoop h η) :
    ScansLoop h (f := .comp loopCup (.comp (secondInput f) loopPants))
      (g := .comp loopCup (.comp (secondInput g) loopPants))
      (D.unit ◁ (((Sentence.rightUnitor circle : Sentence LoopHom _ _).eval (letterValue D)
        (fun z => loopValue D z) ◁ tensorHom₂ (𝟙 (𝟙 D.obj)) η) ▷ D.mul)) := fun l => by
  obtain ⟨m, hm, hl⟩ := hη l
  have hl' := (((LayerReading.Matches.refl (R := loopReading D h)
      (.rightUnitor circle) l).hcomp
    ((LayerReading.Matches.refl (R := loopReading D h) (.id circle) _).tensor hl)).hcomp
      (LayerReading.Matches.refl (R := loopReading D h) loopPants l))
  have hl'' := (LayerReading.Matches.refl (R := loopReading D h) loopCup l).hcomp hl'
  refine ⟨_, scansToSteps_append_nil ((loopReading D h).layers loopPants l)
    (scansToSteps_cupBehind hS hQ hm), ?_⟩
  dsimp only [LayerReading.Matches] at hl''
  simp only [id_whiskerRight, Category.id_comp, Bicategory.whiskerLeft_id, Category.comp_id]
    at hl''
  refine (congrArg₂ (fun e z => BicatSquare.IsNatural _ _ e z) rfl ?_).mp hl''
  exact member_behindLayer (D := D) (.of (.cup l))
    (liftOneCell letter m) ((loopReading D h).layers loopPants l)

omit hS hQ in
/-- The loop opened at the cup scans to steps. -/
theorem scansLoop_loopHead :
    ScansLoop h (f := loopCup) (g := .comp (.of LoopHom.pair) loopPants) (loopAtCup D) :=
  fun l => ⟨_, scansToSteps_loopHead l, matches_loopHead h l⟩

variable (hD : D.IsRibbon)
  (hρi : IsMatchedParagraph (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) h
    (.ofGen RibbonGen₂.rhoInv))
  (hαi : IsMatchedParagraph (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) h
    (.ofGen RibbonGen₂.alphaInv))

include hD hρi hαi in
/-- `u ◁ ε†` is matched in the tracked steps. -/
theorem isMatchedParagraph_loopOpen :
    IsMatchedParagraph (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) h
      (Paragraph.whiskerRight (.ofGen RibbonGen₂.epsilonDagger) RibbonGen₁.u) := by
  have h₁ := ((isMatchedLoop_unitOpen h hQ hρi).whiskerLeft h hQ loopCup).scansLoop
  have h₂ := scansLoop_behindCup h hS hQ (scansLoop_loopHead h)
  have hc := hQ.congruence.isLayerCongruence
  have h₃ := ((isMatchedLoop_of_isMatched h (isMatched_secondInputComp h hc)).1.comp h hQ
    (((isMatchedLoop_assocInsert h hQ hαi).whiskerLeft h hQ _).comp h hQ
      (isMatchedLoop_of_isMatched h (isMatched_secondInputFrame h hc)).1))
  have key := h₁.comp h hS (h₂.comp h hS (h₃.whiskerLeft h hQ loopCup).scansLoop)
  have e := eq_of_heq ((eval₂_translate D
      (Paragraph.whiskerRight (.ofGen RibbonGen₂.epsilonDagger) RibbonGen₁.u)).symm.trans
    (heq_normCell D _ rfl rfl
    (by simp only [SymMonBicat.normIso]
        repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
        exact HEq.rfl)
    (by simp only [SymMonBicat.normIso]
        repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
        exact HEq.rfl)))
  have ev : dataValue D (Paragraph.whiskerRight (.ofGen RibbonGen₂.epsilonDagger.{u})
      RibbonGen₁.u) = D.unit ◁ D.epsilonDagger := by
    refine Eq.trans (ParagraphCalculus.evalParagraph_whiskerRight ..) ?_
    exact congrArg (D.unit ◁ ·) (ParagraphCalculus.evalParagraph_ofGen ..)
  choose m hm hl using key
  have hl' : ∀ l, (ribbonReading D h).Matches ((interpretation D).eval₂ (translate
      (Paragraph.whiskerRight (.ofGen RibbonGen₂.epsilonDagger) RibbonGen₁.u))) l (m l) := by
    intro l
    rw [e, ev]
    refine (congrArg (fun η => (loopReading D h).Matches
      (f := .comp loopCup (.id circle)) (g := .comp loopCup (.comp (.of (.gen .copants)) loopPants))
      η l (m l)) ?_).mp (hl l)
    have hf : D.epsilonDagger = (D.epsilonDagger ≫
        (MappingClass.leftFrameIso D h).inv ▷ D.mul) ≫
          (MappingClass.leftFrameIso D h).hom ▷ D.mul := by simp
    conv_rhs => rw [hf, epsilonDagger_leftFrame D hD]
    exact openStages D.unit _ _ _ _ (MappingClass.leftFrameIso D h)
  exact fun l => ⟨m l, tracked_of_scansToSteps hS hQ hl' hm l, hl' l⟩

omit hS hQ in
/-- The loop closed at the cup scans to steps. -/
theorem scansLoop_loopCloseHead :
    ScansLoop h (f := .comp (.of LoopHom.pair) loopPants) (g := loopCup) (loopAtCupClose D) :=
  fun l => ⟨_, scansToSteps_loopCloseHead l, matches_loopCloseHead h l⟩

variable (hρ : IsMatchedParagraph (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) h
    (.ofGen RibbonGen₂.rho))
  (hα : IsMatchedParagraph (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) h
    (.ofGen RibbonGen₂.alpha))

include hD hρ hα in
/-- `u ◁ ε` is matched in the tracked steps. -/
theorem isMatchedParagraph_loopClose :
    IsMatchedParagraph (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) h
      (Paragraph.whiskerRight (.ofGen RibbonGen₂.epsilon) RibbonGen₁.u) := by
  have h₁ := ((isMatchedLoop_unitClose h hQ hρ).whiskerLeft h hQ loopCup).scansLoop
  have h₂ := scansLoop_behindCup h hS hQ (scansLoop_loopCloseHead h)
  have hc := hQ.congruence.isLayerCongruence
  have h₃ := ((isMatchedLoop_of_isMatched h (isMatched_secondInputFrame h hc)).2.comp h hQ
    ((isMatchedLoop_assocCancel h hQ hα).whiskerLeft h hQ _)).comp h hQ
      (isMatchedLoop_of_isMatched h (isMatched_secondInputComp h hc)).2
  have key := (h₃.whiskerLeft h hQ loopCup).scansLoop.comp h hS (h₂.comp h hS h₁)
  have e := eq_of_heq ((eval₂_translate D
      (Paragraph.whiskerRight (.ofGen RibbonGen₂.epsilon) RibbonGen₁.u)).symm.trans
    (heq_normCell D _ rfl rfl
    (by simp only [SymMonBicat.normIso]
        repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
        exact HEq.rfl)
    (by simp only [SymMonBicat.normIso]
        repeat (first | erw [SymMonBicat.tensorHomIso_refl] | erw [SymMonBicat.whiskerIso_refl])
        exact HEq.rfl)))
  have ev : dataValue D (Paragraph.whiskerRight (.ofGen RibbonGen₂.epsilon.{u})
      RibbonGen₁.u) = D.unit ◁ D.epsilon := by
    refine Eq.trans (ParagraphCalculus.evalParagraph_whiskerRight ..) ?_
    exact congrArg (D.unit ◁ ·) (ParagraphCalculus.evalParagraph_ofGen ..)
  choose m hm hl using key
  have hl' : ∀ l, (ribbonReading D h).Matches ((interpretation D).eval₂ (translate
      (Paragraph.whiskerRight (.ofGen RibbonGen₂.epsilon) RibbonGen₁.u))) l (m l) := by
    intro l
    rw [e, ev]
    refine (congrArg (fun η => (loopReading D h).Matches
      (f := .comp loopCup (.comp (.of (.gen .copants)) loopPants)) (g := .comp loopCup (.id circle))
      η l (m l)) ?_).mp (hl l)
    have hf : D.epsilon = (MappingClass.leftFrameIso D h).inv ▷ D.mul ≫
        (MappingClass.leftFrameIso D h).hom ▷ D.mul ≫ D.epsilon := by simp
    conv_rhs => rw [hf, epsilon_leftFrame D hD]
    exact closeStages D.unit _ _ _ _ (MappingClass.leftFrameIso D h)
  exact fun l => ⟨m l, tracked_of_scansToSteps hS hQ hl' hm l, hl' l⟩

end BordismPresentation.Push
