/-
Comparisons of drawn link diagrams: the proof.
-/
import Canon.Bridge.Proofs.Export.LinkHom.DrawnComparisons
import Canon.Bridge.Proofs.Export.LinkHom.WindingColours
import Canon.Export.LinkHom.DrawnComparison.Statements
import Canon.Lemmas.ClarkMorrisonWalker.UpsideDown
import Canon.Lemmas.Export.LinkHom.ColourCylinder
import Canon.Lemmas.Export.LinkHom.ColouredByLaws

/-!
# Proof that drawn diagrams have comparisons

The colour on the left of a frame is its winding colour.  The code of the frame
has a comparison with the formal bracket coloured by it at every state and equal, at the oriented
state, to the coloured cylinders, backwards to the same upside down; read on the diagram this is
the comparison asked for.
-/

noncomputable section

open BarNatan Sum

attribute [local instance]
  ClarkMorrisonWalker.DisorientedSmoothing.circleFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sourceFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sinkFintype
  ClarkMorrisonWalker.isEmpty_mark_ofCircles Export.isEmpty_mark_orientedState

namespace Export

/-- Proof of `Export.exists_drawnComparison`.

Route: `Canon.ClarkMorrisonWalker.exists_formalComparison` at the left colour of each frame, the
construction of `Canon.ClarkMorrisonWalker.exists_drawnComparison`, carried to the states of the
diagram (`exists_comparison_leftColour`). The left colour is the winding colour
(`isWindingColour_leftColour`). -/
theorem exists_drawnComparison_proved :
    ∃ κ : ∀ (X : OrientedTangleDiagram []), Knot.Frame X.toCode →
        FormalComparison GaussianInt ClarkMorrisonWalker.gaussianI X,
      ∀ (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode),
        ∃ k : (Fin X.toCode.1.numCrossings × ZMod 4) ⊕ Fin X.toCode.1.loops → Bool,
          IsWindingColour F k ∧
          (κ X F).IsColouredBy k ∧ (κ X F).IsTwistedBy k := by
  choose κ hκ using fun (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode) =>
    exists_comparison_leftColour X F
  refine ⟨κ, fun X F => ?_⟩
  let k : ClarkMorrisonWalker.CodePoint X.toCode → Bool := fun q =>
    F.leftColour ((X.toCode.1.codeDartPoint X.toCode.2).symm q)
  obtain ⟨hcol, Y, hY, hY', hd, hdeg, -, hbij, hcell, σ, hσ⟩ := hκ X F
  have hover : ∀ C, loopThrough X (X.toCode.1.orientedState X.toCode.2)
      (cellPointOf X (X.toCode.1.orientedState X.toCode.2) (inl C)) =
      cellLoop X (isPlanar_linkTangle_of_frame X F) (X.toCode.1.orientedState X.toCode.2) (inl C) :=
    fun C => loopThrough_cellPointOf (isPlanar_linkTangle_of_frame X F) _ (inl C)
  let ov := fun C => loopThrough X (X.toCode.1.orientedState X.toCode.2)
    (cellPointOf X (X.toCode.1.orientedState X.toCode.2) (inl C))
  let c := fun C => k (X.toCode.1.pieceRep X.toCode.2
    (X.toCode.1.orientedState X.toCode.2) (inl C))
  have hov : ∀ p C, X.toCode.1.LiesOnPiece X.toCode.2 _ p (inl C) → loopThrough X _ p = ov C :=
    fun p C hp => loopThrough_eq_of_liesOn hp (Diagram.PD.liesOn_pieceRep _)
  have hseam : ∃ e : Y.Seam ≃ {C // c C = true}, ∀ z,
      Y.regionOf (inr (inr (z, true))) = Y.regionOf (inl (ov (e z).1)) ∧
        Y.regionOf (inr (inr (z, false))) = Y.regionOf (inr (inl (e z).1)) :=
    ⟨σ, fun z => ⟨(hσ z).1.trans
      (congrArg (fun l => Y.regionOf (inl l)) (hover _).symm), (hσ z).2⟩⟩
  have hcell' := fun C => (hcell C).trans
    (congrArg (fun l => Y.compOf (Y.regionOf (inl l))) (hover C).symm)
  refine ⟨k, isWindingColour_leftColour F, hcol, Y, ov, c, fun p C hp => ⟨hov p C hp,
      colour_eq_of_liesOn hcol.edge_eq hcol.smooth_eq hp (Diagram.PD.liesOn_pieceRep _)⟩, hY,
    isColourCylinder_of_degree_eq_zero (bijective_over hov) (fun _ _ => inl_ne_inr)
      (fun _ _ => inl_ne_inr) (fun _ _ e => inl_ne_inr (inr_injective e)) hd hdeg hbij hcell' hseam,
    Y.upsideDown, hY', isColourCylinder_of_degree_eq_zero (bijective_over hov)
      (fun _ _ => inr_ne_inl) (fun _ _ e => inl_ne_inr (inr_injective e)) (fun _ _ => inl_ne_inr)
      hd (Y.degree_upsideDown.trans hdeg) hbij hcell' hseam⟩

end Export

end
