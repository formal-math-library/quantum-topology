/-
Coloured comparisons of drawn diagrams at the states of the tangle diagram.
-/
import Canon.Bridge.Proofs.Export.LinkHom.TwistedInverse
import Canon.Bridge.Proofs.BarNatan.DrawnColour
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.DrawnComparison

/-!
# Comparisons of drawn diagrams

A drawn diagram has a comparison that is coloured at every state by the parity of the winding on
the left and is, at the oriented state, the class of the coloured cylinder.

## Main results

* `Export.exists_formalComparison_leftColour`.
-/


noncomputable section
open BarNatan (OrientedTangleDiagram)
open ClarkMorrisonWalker (DisCob DisorientedSmoothing DisorientedSurface homEquivOfRelabellings)
open Canon.ClarkMorrisonWalker (plainFunctor FormalComparison gaussianUnitI)
open Canon.ClarkMorrisonWalker.DisorientedSurface (colourCylinder)

attribute [local instance]
  ClarkMorrisonWalker.DisorientedSmoothing.circleFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sourceFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sinkFintype

namespace Export
variable (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode)

include F in
/-- A frame makes the tangle of a diagram planar. -/
theorem isPlanar_linkTangle_of_frame : X.linkTangle.IsPlanar :=
  F.toDrawing.isPlanar_ofLinkDiagram

/-- At the oriented state no crossing is resolved in the disoriented way. -/
theorem isEmpty_mark_stateFinset_orientedState :
    IsEmpty (Canon.ClarkMorrisonWalker.disorientedSmoothing
      (X.toCode.1.toLinkDiagram X.toCode.2)
        (X.toCode.1.stateFinset (X.toCode.1.orientedState X.toCode.2))).Mark := by
  refine ⟨fun m => ?_⟩
  obtain ⟨⟨c, hc⟩, -⟩ := m
  exact ((X.toCode.1.isDisorientedAt_toLinkDiagram X.toCode.2
    (X.toCode.1.mem_stateFinset _) c).1 hc) rfl

/-- At the oriented state no crossing is resolved in the disoriented way. -/
theorem isEmpty_mark_stateSet_orientedState :
    IsEmpty (Canon.ClarkMorrisonWalker.disorientedSmoothing
      (X.toCode.1.toLinkDiagram X.toCode.2)
        (X.stateSet (X.toCode.1.orientedState X.toCode.2))).Mark :=
  isEmpty_mark_stateFinset_orientedState X

attribute [local instance] isEmpty_mark_stateFinset_orientedState isEmpty_mark_stateSet_orientedState
  isEmpty_mark_orientedState ClarkMorrisonWalker.isEmpty_mark_ofCircles

/-- **A drawn diagram has a coloured comparison, the coloured cylinder at the oriented state.** -/
theorem exists_formalComparison_leftColour :
    ∃ κ : FormalComparison (D := X.toCode.1.toLinkDiagram X.toCode.2)
        (plainFunctor GaussianInt gaussianUnitI) (isPlanar_linkTangle_of_frame X F),
      (∀ s : X.State, κ.IsColouredAt F.leftColour (X.stateSet s)) ∧
      ∀ (e : (Canon.ClarkMorrisonWalker.disorientedSmoothing
            (X.toCode.1.toLinkDiagram X.toCode.2)
            (X.stateSet (X.toCode.1.orientedState X.toCode.2))).Circle ≃
          (Canon.UnorientedVirtualTangleDiagram.stateSmoothing (isPlanar_linkTangle_of_frame X F)
            (X.stateSet (X.toCode.1.orientedState X.toCode.2))).Circle),
        (∀ c, e c = Canon.ClarkMorrisonWalker.stateCircle (isPlanar_linkTangle_of_frame X F)
          (Sum.inl c)) →
        ∃ Y : DisorientedSurface
            (DisorientedSmoothing.ofCircles
              (X.smoothing (X.toCode.1.orientedState X.toCode.2)).Loop)
            (X.toCode.1.disorientedSmoothing X.toCode.2
              (X.toCode.1.orientedState X.toCode.2)),
          (stateComparisonIso X κ (X.toCode.1.orientedState X.toCode.2)).hom =
              DisCob.ofSurface Y ∧
            (stateComparisonIso X κ (X.toCode.1.orientedState X.toCode.2)).inv =
              DisCob.ofSurface Y.upsideDown ∧
            (Y.toOther.relabel
              (stateRelabelling X (isPlanar_linkTangle_of_frame X F)
                (X.toCode.1.orientedState X.toCode.2))
              (X.toCode.1.codeRelabelling X.toCode.2 (X.toCode.1.mem_stateFinset _))).IsHomeomorphic
              (colourCylinder e fun c => Canon.ClarkMorrisonWalker.stateColour F.leftColour _
                (Sum.inl c)) := by
  obtain ⟨κ, hκ, hcyl⟩ := Canon.ClarkMorrisonWalker.exists_formalComparison
    (ω := gaussianUnitI) (hD := isPlanar_linkTangle_of_frame X F) (by decide)
    (Canon.LinkHomology.isCanonicalColour_windingColour F.drawnDiagram)
    (Canon.ClarkMorrisonWalker.eq_zero_of_smul_map_edgeEntry_comp
      fun c hc => by simpa using hc)
    (X.stateSet (X.toCode.1.orientedState X.toCode.2))
  refine ⟨κ, fun s => hκ _, fun e he => ?_⟩
  obtain ⟨Y, hY⟩ := exists_surface_relabel
    (stateRelabelling X (isPlanar_linkTangle_of_frame X F)
      (X.toCode.1.orientedState X.toCode.2))
    (X.toCode.1.codeRelabelling X.toCode.2
      (X.toCode.1.mem_stateFinset (X.toCode.1.orientedState X.toCode.2)))
    (colourCylinder e fun c => Canon.ClarkMorrisonWalker.stateColour F.leftColour _ (Sum.inl c))
  refine ⟨Y, ?_, ?_, hY⟩
  · refine (homEquivOfRelabellings GaussianInt gaussianUnitI _ _).injective
      ((homEquiv_stateComparisonIso_hom X κ _).trans ?_)
    refine (congrArg Canon.ClarkMorrisonWalker.dottedMap
      (@hcyl (isEmpty_mark_stateSet_orientedState X) e he)).trans ?_
    refine Eq.trans ?_ (ClarkMorrisonWalker.homEquivOfRelabellings_ofSurface _ _ Y).symm
    exact congrArg ClarkMorrisonWalker.otherClass (Quotient.sound hY.symm)
  obtain ⟨hu, hinv⟩ := inv_eq_ofSurface_reverse e _
    (@hcyl (isEmpty_mark_stateSet_orientedState X) e he)
  refine (homEquivOfRelabellings GaussianInt gaussianUnitI _ _).injective
    ((homEquiv_stateComparisonIso_inv X κ _).trans ?_)
  refine (congrArg Canon.ClarkMorrisonWalker.dottedMap hinv).trans ?_
  refine Eq.trans ?_ (ClarkMorrisonWalker.homEquivOfRelabellings_ofSurface _ _ Y.upsideDown).symm
  exact congrArg ClarkMorrisonWalker.otherClass
    (Quotient.sound (isHomeomorphic_upsideDown_relabel hY).symm)

end Export

end
