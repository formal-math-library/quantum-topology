/-
Coloured comparisons of drawn diagrams in the form of comparisons of link diagrams.
-/
import Canon.Bridge.Proofs.BarNatan.StepSurface
import Canon.Bridge.Proofs.Export.LinkHom.SeamlessReading
import Canon.Bridge.Proofs.Export.LinkHom.TwistedStates
import Canon.Export.LinkHom.FormalComparison
import Canon.Lemmas.Export.LinkHom.FormalComparison

/-!
# Comparisons of drawn diagrams

A comparison of the code of a diagram that is coloured at every state gives a comparison of the
diagram coloured by the same colours.  So a drawn diagram has one coloured by the colour on the
left, twisted at the oriented state.

## Main results

* `Export.exists_comparison_of_codeComparison`;
* `Export.exists_comparison_leftColour`;
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory Sum
open BarNatan (OrientedTangleDiagram)
open ClarkMorrisonWalker (DisCob DisorientedSmoothing DisorientedSurface gaussianI)

attribute [local instance]
  ClarkMorrisonWalker.DisorientedSmoothing.circleFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sourceFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sinkFintype
  ClarkMorrisonWalker.isEmpty_mark_ofCircles

namespace Export

attribute [local instance] isEmpty_mark_orientedState

variable {R : Type} [CommRing R] {ω : Rˣ} {X : OrientedTangleDiagram []}

/-- The circle through the point of a cell is the loop on which the cell lies. -/
theorem loopThrough_cellPointOf (hD : X.linkTangle.IsPlanar) (s : X.State)
    (a : (X.toCode.1.disorientedSmoothing X.toCode.2 s).Circle ⊕
      (X.toCode.1.disorientedSmoothing X.toCode.2 s).Mark × Bool) :
    loopThrough X s (cellPointOf X s a) = cellLoop X hD s a := by
  refine (X.loopCircleEquiv hD s).injective
    (Eq.trans ?_ ((X.loopCircleEquiv hD s).apply_symm_apply _).symm)
  rw [show cellPointOf X s a = cellPoint X.toCode.1 X.toCode.2 a by
    rcases a with C | ⟨m, b⟩ <;> rfl]
  rcases cellPoint X.toCode.1 X.toCode.2 a with ⟨c, v⟩ | l
  · refine (OrientedTangleDiagram.loopCircleEquiv_dartLoop X hD s c v).trans ?_
    refine congrArg (fun x => Canon.UnorientedVirtualTangleDiagram.closedCircleOf hD (X.stateSet s)
      (Sum.inl x)) ?_
    exact (Equiv.eq_symm_apply _).2 (OrientedTangleDiagram.slotDart_dartSlot X c v)
  · exact OrientedTangleDiagram.loopCircleEquiv_inl X hD s l

/-- All points of a circle without marks of a state have one colour and one circle through them. -/
theorem colour_loopThrough_eq_of_liesOn (hD : X.linkTangle.IsPlanar)
    {k : Canon.LinkHomology.PointColouring (X.toCode.1.toLinkDiagram X.toCode.2)}
    (hk : Canon.LinkHomology.IsColoured (X.toCode.1.toLinkDiagram X.toCode.2)
      (Finset.univ.filter fun c => (X.toCode.1.toLinkDiagram X.toCode.2).isPositive c = false) k)
    (s : X.State) (C : (X.toCode.1.disorientedSmoothing X.toCode.2 s).Circle)
    (p : ClarkMorrisonWalker.CodePoint X.toCode)
    (hp : X.toCode.1.LiesOnPiece X.toCode.2 s p (inl C)) :
    k ((X.toCode.1.codeDartPoint X.toCode.2).symm (cellPointOf X s (inl C))) =
        k ((X.toCode.1.codeDartPoint X.toCode.2).symm p) ∧
      loopThrough X s (cellPointOf X s (inl C)) = loopThrough X s p := by
  have key : ∀ q, X.toCode.1.LiesOnPiece X.toCode.2 s q (inl C) →
      Canon.ClarkMorrisonWalker.LiesOn (X.toCode.1.toLinkDiagram X.toCode.2)
        (X.toCode.1.stateFinset s) ((X.toCode.1.codeDartPoint X.toCode.2).symm q)
        (inl ((X.toCode.1.codeRelabelling X.toCode.2 (X.toCode.1.mem_stateFinset s)).circle C)) :=
    fun q hq => by
      refine (X.toCode.1.cellLiesOn_iff X.toCode.2 (X.toCode.1.mem_stateFinset s) _ (inl C)).2 ?_
      rw [Equiv.apply_symm_apply]
      exact hq
  have h₀ := key (cellPointOf X s (inl C))
    (Diagram.PD.liesOn_pieceRep (D := X.toCode.1) (o := X.toCode.2) (s := s) (inl C))
  have hl : ∀ q, X.loopCircleEquiv hD s (loopThrough X s q) =
      Canon.UnorientedVirtualTangleDiagram.closedCircleOf hD (X.stateSet s)
        ((X.toCode.1.codeDartPoint X.toCode.2).symm q) := by
    rintro (⟨c, v⟩ | l)
    · refine (OrientedTangleDiagram.loopCircleEquiv_dartLoop X hD s c v).trans ?_
      refine congrArg (fun x => Canon.UnorientedVirtualTangleDiagram.closedCircleOf hD
        (X.stateSet s) (Sum.inl x)) ?_
      exact (Equiv.eq_symm_apply _).2 (OrientedTangleDiagram.slotDart_dartSlot X c v)
    · exact OrientedTangleDiagram.loopCircleEquiv_inl X hD s l
  refine ⟨(Canon.ClarkMorrisonWalker.stateColour_eq hk h₀).symm.trans
    (Canon.ClarkMorrisonWalker.stateColour_eq hk (key p hp)),
    (X.loopCircleEquiv hD s).injective ?_⟩
  exact ((hl _).trans
    (Canon.ClarkMorrisonWalker.stateCircle_eq h₀).symm).trans
    ((Canon.ClarkMorrisonWalker.stateCircle_eq (key p hp)).trans
      (hl p).symm)

/-- **A coloured comparison of the code is one of the diagram.** -/
theorem exists_comparison_of_codeComparison {hD : X.linkTangle.IsPlanar}
    (κ₀ : Canon.ClarkMorrisonWalker.FormalComparison (D := X.toCode.1.toLinkDiagram X.toCode.2)
      (Canon.ClarkMorrisonWalker.plainFunctor R ω) hD)
    {k : Canon.LinkHomology.PointColouring (X.toCode.1.toLinkDiagram X.toCode.2)}
    (hk : Canon.LinkHomology.IsColoured (X.toCode.1.toLinkDiagram X.toCode.2)
      (Finset.univ.filter fun c => (X.toCode.1.toLinkDiagram X.toCode.2).isPositive c = false) k)
    (hκ₀ : ∀ s : X.State, κ₀.IsColouredAt k (X.stateSet s)) :
    ∃ κ : FormalComparison R ω X, (∀ s, κ.iso s = stateComparisonIso X κ₀ s) ∧
      κ.IsColouredBy fun q => k ((X.toCode.1.codeDartPoint X.toCode.2).symm q) := by
  refine ⟨{ iso := fun s => stateComparisonIso X κ₀ s
            hom_mem := fun s => (stateComparisonIso_mem_ofDegree X κ₀ s).1
            inv_mem := fun s => (stateComparisonIso_mem_ofDegree X κ₀ s).2
            comm := fun s t _ => ?_ }, fun s => rfl,
    FormalComparison.isColouredBy_of_surfaces (colour_loopThrough_eq_of_liesOn hD hk)
      fun s => ⟨?_, ?_⟩⟩
  · exact (congrArg (· ≫ (stateComparisonIso X κ₀ t).hom)
      (seamlessCob_map_eq_plainHomRead _)).trans (plainHomRead_comp_stateComparisonIso X κ₀ s t)
  · obtain ⟨Y, w, hw, hd, hdeg, hcol, hbij, hcell⟩ :=
      exists_colouredSurface_stateComparisonIso_hom X κ₀ hk s (hκ₀ s)
    refine ⟨w, Y, hw, hd, hdeg, hcol, hbij, fun a => ?_⟩
    refine Eq.trans ?_ (congrArg (fun l => Y.compOf (Y.regionOf (inl l)))
      (loopThrough_cellPointOf hD s a).symm)
    rcases a with C | ⟨m, b⟩
    exacts [hcell (inl C), hcell (inr (m, b))]
  · obtain ⟨Y, w, hw, hd, hdeg, hcol, hbij, hcell⟩ :=
      exists_colouredSurface_stateComparisonIso_inv X κ₀ hk s (hκ₀ s)
    refine ⟨w, Y, hw, hd, hdeg, hcol, hbij, fun a => ?_⟩
    refine Eq.trans ?_ (congrArg (fun l => Y.compOf (Y.regionOf (inr (inl l))))
      (loopThrough_cellPointOf hD s a).symm)
    rcases a with C | ⟨m, b⟩
    exacts [hcell (inl C), hcell (inr (m, b))]

/-- **A drawn diagram has a comparison coloured by the colour on the left and twisted at the
oriented state.** -/
theorem exists_comparison_leftColour (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode) :
    ∃ κ : FormalComparison GaussianInt gaussianI X,
      κ.IsColouredBy (fun q => F.leftColour ((X.toCode.1.codeDartPoint X.toCode.2).symm q)) ∧
      ∃ Y : DisorientedSurface
          (DisorientedSmoothing.ofCircles
            (X.smoothing (X.toCode.1.orientedState X.toCode.2)).Loop)
          (X.toCode.1.disorientedSmoothing X.toCode.2 (X.toCode.1.orientedState X.toCode.2)),
        (κ.iso (X.toCode.1.orientedState X.toCode.2)).hom = DisCob.ofSurface Y ∧
          (κ.iso (X.toCode.1.orientedState X.toCode.2)).inv = DisCob.ofSurface Y.upsideDown ∧
          (∀ r, Y.dots r = 0) ∧ Y.degree = 0 ∧
          Y.IsColouredBy (fun _ => false) (X.toCode.1.endColour X.toCode.2 _ fun q =>
            F.leftColour ((X.toCode.1.codeDartPoint X.toCode.2).symm q)) ∧
          Function.Bijective (fun l => Y.compOf (Y.regionOf (inl l))) ∧
          (∀ C, Y.compOf (Y.regionOf (inr (inl C))) = Y.compOf (Y.regionOf (inl
            (cellLoop X (isPlanar_linkTangle_of_frame X F) _ (inl C))))) ∧
          ∃ σ : Y.Seam ≃ {C : (X.toCode.1.disorientedSmoothing X.toCode.2
                (X.toCode.1.orientedState X.toCode.2)).Circle //
              X.toCode.1.endColour X.toCode.2 _ (fun q =>
                F.leftColour ((X.toCode.1.codeDartPoint X.toCode.2).symm q)) (inl C) = true},
            ∀ z, Y.regionOf (inr (inr (z, true))) = Y.regionOf (inl
                (cellLoop X (isPlanar_linkTangle_of_frame X F) _ (inl (σ z).1))) ∧
              Y.regionOf (inr (inr (z, false))) = Y.regionOf (inr (inl (σ z).1)) := by
  obtain ⟨κ₀, hκ₀, Y, hY, hY', hrest⟩ := exists_twistedComparison X F
  obtain ⟨κ, hiso, hcol⟩ := exists_comparison_of_codeComparison κ₀
    (Canon.LinkHomology.isCanonicalColour_windingColour F.drawnDiagram).toIsColoured hκ₀
  exact ⟨κ, hcol, Y, (congrArg Iso.hom (hiso _)).trans hY,
    (congrArg Iso.inv (hiso _)).trans hY', hrest⟩

end Export

end
