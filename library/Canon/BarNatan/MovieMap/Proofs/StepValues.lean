/-
The values of steps from their formal maps and the twisted values of shown steps.
-/
import Canon.BarNatan.MovieMap.Proofs.Descent
import Canon.Bridge.Proofs.BarNatan.Bracket
import Canon.Bridge.Proofs.BarNatan.RecordColour
import Canon.Bridge.Proofs.BarNatan.StepValue

/-!
# Identifications through which every shown step has its value

The bracket of a record with a frame is identified with the bracket of the drawn code by the
renaming of its states followed by the twist by where the colours of the regions differ from
those of the winding parity.

## Main results

* `BarNatan.twistedIso`: the identification.
* `BarNatan.stepValues_of_twistedValues`: its steps have their values, given the formal maps of
  the steps between records and the twisted values of shown steps.
-/

open CategoryTheory
open Canon.LinkHomology (colourTwist colourTwist_mul_self DressedStep)
open Canon.BarNatan (toKobUpToSign)

noncomputable section

namespace BarNatan

variable (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))

/-- The bracket of a record with a frame as that of the drawn code, twisted by the difference of
the two colourings. -/
def twistedIso (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode) :
    bracketClass so X ≅ frameClass X F :=
  (toKobUpToSign ℤ).mapIso (X.bracketIso F.toDrawing.isPlanar_ofLinkDiagram (so X)) ≪≫
    ⟨colourTwist F.toDrawing.isPlanar_ofLinkDiagram X.isLeftColouring_leftColour
        F.isLeftColouring_leftColour,
      colourTwist F.toDrawing.isPlanar_ofLinkDiagram X.isLeftColouring_leftColour
        F.isLeftColouring_leftColour,
      colourTwist_mul_self _ _ _, colourTwist_mul_self _ _ _⟩

variable {so}

/-- Steps have their values through the twisted identifications. -/
def stepValues_of_twistedValues
    (hentry : ∀ {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y)
      (hX : X.linkTangle.IsPlanar) (hY : Y.linkTangle.IsPlanar),
      ∃ (μ : DressedStep X.linkCode Y.linkCode) (g : _), μ.Underlies σ.toKnot ∧ μ.HasOuterPoints ∧
        μ.Compat X.leftColour Y.leftColour ∧ μ.IsKobMap hX hY g ∧
        (toKobUpToSign ℤ).map (komToUndotted.map (σ.map (so X) (so Y))) =
          (toKobUpToSign ℤ).map (X.bracketIso hX (so X)).hom ≫ g ≫
            (toKobUpToSign ℤ).map (Y.bracketIso hY (so Y)).inv)
    (hvalue : ∀ {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) (F : Knot.Frame X.toCode)
      (G : Knot.Frame Y.toCode) (E : Knot.LinkCobordism F.link G.link),
      σ.toKnot.IsShownBy F G E → σ.toKnot.HasTwistedValue F G E) : StepValues so where
  iso := twistedIso so
  step {X Y} σ F G E h := by
    obtain ⟨μ, g, hμ, ho, hc, hg, he⟩ :=
      hentry σ F.toDrawing.isPlanar_ofLinkDiagram G.toDrawing.isPlanar_ofLinkDiagram
    obtain ⟨v, hv, hgv⟩ := hvalue σ F G E h μ g _ _ X.isLeftColouring_leftColour
      Y.isLeftColouring_leftColour hμ ho hc hg
    refine ⟨v, hv, ?_⟩
    rw [he, hgv]
    exact (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).trans (Category.assoc _ _ _).symm

end BarNatan

end
