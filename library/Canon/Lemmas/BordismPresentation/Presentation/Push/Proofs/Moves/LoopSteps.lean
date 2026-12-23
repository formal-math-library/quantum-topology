/-
A loop at the cup, and behind a cup, scans to steps.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.LoopConj
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.Pairless

/-!
# Loops at cups scan to steps

The loop at the head of a cup scans to the step inserting a pair of one colour at every state.
A cell of paths passes a slid 1-cell by the naturality of exchanges in the path, so the loop at
the second of two cups scans to steps as soon as the cup slides.

## Main results

* `Push.exchange_natural_path`: exchanges are natural in the path.
* `Push.scansToSteps_loopHead`, `Push.scansToSteps_loopCloseHead`: loops scan to steps.
* `Push.scansToSteps_cupBehind`: so does a cell behind a cup which slides past its paths.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare SymmetricMonoidalBicategoryData)
open Canon.SymmetricMonoidalBicategoryData (nest Layer Layers tensorHom tensorHom₂)
open Canon.SymmetricMonoidalComputad (Word Sentence LayerReading)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- The exchange of squares past a path is natural in the path. -/
theorem exchange_natural_path {x y : Word PUnit.{u + 1}}
    {g : x.eval (letterValue D) ⟶ y.eval (letterValue D)} {k k' : List PUnit.{u + 1}}
    {p : Layers RibbonLayer (x.flatten k) (y.flatten k)}
    {p' : Layers RibbonLayer (x.flatten k') (y.flatten k')}
    (s : BicatSquare (x.reading (letterValue D) k) (y.reading (letterValue D) k)
      (tensorHom g (𝟙 (nest (letterValue D) k))) (pathValue D p))
    (s' : BicatSquare (x.reading (letterValue D) k') (y.reading (letterValue D) k')
      (tensorHom g (𝟙 (nest (letterValue D) k'))) (pathValue D p'))
    {r r' : Layers RibbonLayer k k'} (η : pathValue D r ⟶ pathValue D r') :
    pathValue D p ◁ y.liftCell η ≫ (LayerReading.exchange s s' r').hom =
      (LayerReading.exchange s s' r).hom ≫ x.liftCell η ▷ pathValue D p' := by
  have h₁ := ((BicatSquare.isNatural_refl s).comp (y.isNatural_slide η)).trans
    (LayerReading.isNatural_exchange s s' r')
  have h₂ := (LayerReading.isNatural_exchange s s' r).trans
    ((x.isNatural_slide η).comp (BicatSquare.isNatural_refl s'))
  simp only [Bicategory.whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp,
    Canon.HomFunctor.interchange_natural] at h₁ h₂
  rw [BicatSquare.IsNatural] at h₁ h₂
  refine Canon.whiskerLeft_injective_of_iso (x.readingInverse (letterValue D) k).counit ?_
  rw [← cancel_epi (BicatSquare.comp s
    (y.slide (letterValue D) (fun f => layerValue D f) r)).hom]
  exact h₁.symm.trans h₂

/-- The loop opened at the cup scans to steps. -/
theorem scansToSteps_loopHead (L : List PUnit.{u + 1}) :
    ScansToSteps (Step.{w, v, u₁, u} D) (loopHead D L) := by
  rintro ⟨q, ⟨c, cs⟩, ps⟩
  rw [conjugateCell_loopHead]
  exact step_loopInsert c cs ps

/-- The loop closed at the cup scans to steps. -/
theorem scansToSteps_loopCloseHead (L : List PUnit.{u + 1}) :
    ScansToSteps (Step.{w, v, u₁, u} D) (loopCloseHead D L) := by
  rintro ⟨q, ⟨c, cs⟩, ps⟩
  rw [conjugateCell_loopCloseHead]
  exact step_loopDelete c cs ps

/-- A cell behind one layer, along the values of the concatenations. -/
theorem evalAppend_single_whiskerLeft {L L' L'' : List PUnit.{u + 1}} (f : Layer RibbonLayer L L')
    {q q' : Layers RibbonLayer L' L''} (θ : pathValue D q ⟶ pathValue D q') :
    (Layers.evalAppend (letterValue D) (fun g => layerValue D g) (.cons f (.nil _)) q).hom ≫
        pathValue D (.cons f (.nil _)) ◁ θ ≫
          (Layers.evalAppend (letterValue D) (fun g => layerValue D g) (.cons f (.nil _)) q').inv =
      f.eval (letterValue D) (fun g => layerValue D g) ◁ θ := by
  simp only [Layers.evalAppend, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp only [Layers.eval]
  bicategory

variable {S : StepClass.{w, v, u₁, u} D}

/-- A cell in front of the cup that slides past its paths scans to steps once it does at the
head. -/
theorem scansToSteps_cupBehind (hS : IsScanStable S) {h : D.RigidityLaw}
    (hQ : HasStructuralMoves (Tracked.{w, v, u₁, u} S) h) {L : List PUnit.{u + 1}}
    {r r' : Layers RibbonLayer L (letter :: L)} {m : pathValue D r ⟶ pathValue D r'}
    (hm : ScansToSteps S m) :
    ScansToSteps S (p := .cons (.of (.cup L)) (r.lift letter))
      (q := .cons (.of (.cup L)) (r'.lift letter))
      ((Layer.of (RibbonLayer.cup L)).eval (letterValue D) (fun g => layerValue D g) ◁
        liftOneCell letter m) := by
  intro t
  obtain ⟨hr, -⟩ := hQ.slides GeneratorHom.cup r
  obtain ⟨-, hr'⟩ := hQ.slides GeneratorHom.cup r'
  have key := hS.comp (hr [] t) (hS.comp
    (scansToSteps_append_nil (.cons (.of (.cup (letter :: L))) (.nil _)) hm t) (hr' [] t))
  simp only [liftAllCell] at key
  refine Eq.mp ?_ key
  refine congrArg _ ?_
  erw [← conjugateCell_comp, ← conjugateCell_comp]
  refine congrArg (fun k => conjugateCell k t) ?_
  have e := exchange_natural_path ((ribbonReading D h).square (.of GeneratorHom.cup) L)
    ((ribbonReading D h).square (.of GeneratorHom.cup) (letter :: L)) m
  exact (exchanged_eq _ _ _ _ _ _ e).trans
    (evalAppend_single_whiskerLeft (.of (.cup L)) (liftOneCell letter m))

end BordismPresentation.Push
