import Canon.Bridge.Proofs.Export.LinkHom.ColourEntries
import Canon.Bridge.Proofs.Export.LinkHom.MovieEntries
import Canon.Bridge.Proofs.Export.LinkHom.OlderComparisons
import Canon.Bridge.Proofs.Export.LinkHom.WindingColours
import Canon.Export.LinkHom.RegionColour
import Canon.Export.LinkHom.ScalarLift
import Canon.Lemmas.Export.LinkHom.BracketEntries

/-!
# Scalar lifts of movie maps

Colours read from the winding of a frame are the left colours of the code, and their weights are
those of the colour cycles.

## Main results

* `Export.IsWindingColour.eq_frameColour`;
* `Export.colourWeight_eq_weight`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory
open BarNatan (OrientedTangleDiagram Cob3l)
open Canon.ClarkMorrisonWalker (plainFunctor gaussianUnitI)
open ClarkMorrisonWalker

attribute [local instance] Mat_.linear

attribute [local instance] DisorientedSmoothing.circleFintype
  DisorientedSmoothing.sourceFintype DisorientedSmoothing.sinkFintype

namespace Export

variable {X Y : OrientedTangleDiagram []}

/-- A winding colour is the colour on the left in the frame, read on the code. -/
theorem IsWindingColour.eq_frameColour {F : Knot.Frame X.toCode}
    {k : CodePoint X.toCode → Bool} (hk : IsWindingColour F k) :
    (fun p => k (codePoint X p)) = F.leftColour := by
  funext p
  rw [hk.eq_leftColour F]
  exact congrArg F.leftColour ((codePoint X).symm_apply_apply p)

/-- The weight of a canonical colouring is that of its colour cycle. -/
theorem colourWeight_eq_weight {hD : X.linkTangle.IsPlanar} {k : CodePoint X.toCode → Bool}
    {k₀ : Canon.LinkHomology.PointColouring X.linkCode} (e : (fun p => k (codePoint X p)) = k₀)
    (hk : Canon.LinkHomology.IsCanonicalColour X.linkCode
      (Canon.VirtualTangleDiagram.ofLinkDiagram X.linkCode).orientedLayer.1 k₀) :
    colourWeight X k = (hk.colourCycle hD).weight := by
  classical
  subst e
  have key : ∀ B, X.stateSet (X.toCode.1.orientedState X.toCode.2) = B →
      Canon.LinkHomology.IsColoured X.linkCode B (fun p => k (codePoint X p)) →
      colourWeight X k = (Finset.univ.filter fun C =>
        Canon.LinkHomology.circleValue hD B (fun p => k (codePoint X p)) C = true).card := by
    rintro B rfl hB
    rw [colourWeight, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
    refine Fintype.card_congr ((X.loopCircleEquiv hD _).subtypeEquiv fun l => ?_)
    obtain ⟨p, hp⟩ := Canon.UnorientedVirtualTangleDiagram.closedCircleOf_surjective hD
      (X.loopCircleEquiv hD (X.toCode.1.orientedState X.toCode.2) l)
    rw [← hp, hB.circleValue_closedCircleOf p]
    simp only [loopColour, decide_eq_true_iff]
    refine ⟨fun h => h _ ((X.loopCircleEquiv hD _).injective ?_), fun h q hq => ?_⟩
    · rw [loopCircleEquiv_loopThrough hD, Equiv.symm_apply_apply, hp]
    · rw [← h]
      refine (congrArg k ((codePoint X).apply_symm_apply q)).symm.trans
        (hB.eq_of_closedCircleOf_eq (hD := hD) ?_)
      rw [hp, ← hq, loopCircleEquiv_loopThrough hD]
  exact key _ stateSet_orientedState_eq hk.toIsColoured

end Export

end
