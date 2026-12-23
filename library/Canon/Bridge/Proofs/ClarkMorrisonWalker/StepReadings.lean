/-
The values of steps from readings of their maps.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.CodeMaps
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ColourValue
import Canon.Bridge.Proofs.ClarkMorrisonWalker.DressedMaps
import Canon.Bridge.Proofs.ClarkMorrisonWalker.MovieClasses

/-!
# The values of steps from readings of their maps

A step between records is read on the codes with fixed slots as a step between two relabellings.
If the composites of the disoriented maps of such a reading, read between the records, are maps of
the step, and every map of the step has the class of one of them, then shown steps have maps, and
their class is the value of the cobordism that shows them, read between the records.

## Main results

* `ClarkMorrisonWalker.IsReadMap`, `ClarkMorrisonWalker.HasStepReading`: the hypothesis.
* `ClarkMorrisonWalker.stepValues_of_hasStepReading`: the values of steps.
-/

noncomputable section

open CategoryTheory
open BarNatan (OrientedTangleDiagram MovieStep)
open Canon.LinkHomology (DressedStep)

namespace ClarkMorrisonWalker

/-- A composite of disoriented maps of the three steps of a reading, read between the records. -/
def IsReadMap {X Y : OrientedTangleDiagram []} (μ : DressedStep X.linkCode Y.linkCode)
    (φ : recordComplex GaussianInt gaussianI X ⟶
      recordComplex GaussianInt gaussianI Y) : Prop :=
  ∃ (a : Canon.ClarkMorrisonWalker.disorientedComplex X.linkCode
        (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt
          Canon.ClarkMorrisonWalker.gaussianUnitI _) ⟶
      Canon.ClarkMorrisonWalker.disorientedComplex μ.source
        (Canon.ClarkMorrisonWalker.isSquareZero _ _ _))
    (b : Canon.ClarkMorrisonWalker.disorientedComplex μ.source
        (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt
          Canon.ClarkMorrisonWalker.gaussianUnitI _) ⟶
      Canon.ClarkMorrisonWalker.disorientedComplex μ.target
        (Canon.ClarkMorrisonWalker.isSquareZero _ _ _))
    (c : Canon.ClarkMorrisonWalker.disorientedComplex μ.target
        (Canon.ClarkMorrisonWalker.isSquareZero GaussianInt
          Canon.ClarkMorrisonWalker.gaussianUnitI _) ⟶
      Canon.ClarkMorrisonWalker.disorientedComplex Y.linkCode
        (Canon.ClarkMorrisonWalker.isSquareZero _ _ _)),
    (Canon.LinkHomology.MovieStep.relabel μ.pre).IsDisorientedStepMap a ∧
      μ.step.IsDisorientedStepMap b ∧
      (Canon.LinkHomology.MovieStep.relabel μ.post).IsDisorientedStepMap c ∧
      φ = Diagram.PD.readChainMap (ω := gaussianI) (o := X.toCode.2) (o' := Y.toCode.2)
        (a ≫ b ≫ c)

/-- The maps of a step are, up to homotopy, the read maps of one of its readings with points off
the bigon and agreeing colours. -/
def HasStepReading {X Y : OrientedTangleDiagram []}
    (σ : MovieStep X Y) : Prop :=
  X.linkTangle.IsPlanar → Y.linkTangle.IsPlanar →
    ∃ μ : DressedStep X.linkCode Y.linkCode,
      μ.Underlies σ.toKnot ∧ μ.HasOuterPoints ∧ μ.Compat X.leftColour Y.leftColour ∧
        (∀ φ, IsReadMap μ φ → IsStepMap σ φ) ∧
        ∀ φ, IsStepMap σ φ → ∃ ψ, IsReadMap μ ψ ∧
          (HomotopyCategory.quotient _ _).map φ = (HomotopyCategory.quotient _ _).map ψ

/-- **Steps with readings have their values.** -/
def stepValues_of_hasStepReading
    (hread : ∀ {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y), HasStepReading σ) :
    StepValues where
  read {X Y} Φ := Diagram.PD.readClass (ω := gaussianI) (o := X.toCode.2) (o' := Y.toCode.2) Φ
  read_id _ := Diagram.PD.readClass_id
  read_comp Φ Ψ := Diagram.PD.readClass_comp Φ Ψ
  exists_map {X Y} σ F G E _ := by
    obtain ⟨μ, -, ho, hc, hmk, -⟩ := hread σ F.toDrawing.isPlanar_ofLinkDiagram
      G.toDrawing.isPlanar_ofLinkDiagram
    obtain ⟨a, b, c, ha, hb, hc'⟩ := μ.exists_disorientedMaps
      (F.toDrawing.pullback (Canon.LinkDiagram.Relabelling.between
        (Canon.LinkHomology.identityRelabelling X.linkCode) μ.pre)).isPlanar_ofLinkDiagram
      (G.toDrawing.pullback μ.post).isPlanar_ofLinkDiagram
      X.isLeftColouring_leftColour Y.isLeftColouring_leftColour hc ho
    exact ⟨_, hmk _ ⟨a, b, c, ha, hb, hc', rfl⟩⟩
  step {X Y} σ F G E h φ hφ := by
    obtain ⟨μ, hu, ho, hc, -, hall⟩ := hread σ F.toDrawing.isPlanar_ofLinkDiagram
      G.toDrawing.isPlanar_ofLinkDiagram
    obtain ⟨_, ⟨a, b, c, ha, hb, hc', rfl⟩, he⟩ := hall φ hφ
    exact ⟨_, h.isDisorientedValue μ hu ho X.isLeftColouring_leftColour
      Y.isLeftColouring_leftColour hc ha hb hc',
      he.trans (Diagram.PD.readClass_quotient_map _).symm⟩

end ClarkMorrisonWalker

end
