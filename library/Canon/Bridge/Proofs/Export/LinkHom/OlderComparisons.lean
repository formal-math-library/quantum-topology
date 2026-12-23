/-
The comparisons of link diagrams as comparisons of their drawn codes.
-/
import Canon.Bridge.Proofs.BarNatan.StepSurface
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ActJoins
import Canon.Bridge.Proofs.Diagram.CodeInvariants
import Canon.Bridge.Proofs.Export.LinkHom.FormalOfStates
import Canon.Export.LinkHom.FormalComparison
import Canon.Lemmas.Export.LinkHom.ColouredByLaws
import Canon.Lemmas.Export.LinkHom.FormalComparison

/-!
# Comparisons of link diagrams, read on the codes

The colour of a coloured comparison is canonical on the code of the diagram with slots counted from
the incoming lower strand, and the comparison comes from a coloured comparison of that code.

## Main results

* `Export.FormalComparison.IsColouredBy.isCanonicalColour`;
* `Export.FormalComparison.exists_codeComparison`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory
open BarNatan (OrientedTangleDiagram)
open ClarkMorrisonWalker (CodePoint codePoint)

attribute [local instance]
  ClarkMorrisonWalker.DisorientedSmoothing.circleFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sourceFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sinkFintype

namespace Export

variable {X : OrientedTangleDiagram []} {R : Type} [CommRing R] {ω : Rˣ}

/-- The colour of a coloured comparison is canonical on the code. -/
theorem FormalComparison.IsColouredBy.isCanonicalColour {κ : FormalComparison R ω X}
    {k : CodePoint X.toCode → Bool} (hκ : κ.IsColouredBy k) :
    Canon.LinkHomology.IsCanonicalColour X.linkCode
      (Finset.univ.filter fun c => X.linkCode.isPositive c = false)
      fun p => k (codePoint X p) := by
  let P := X.toCode.1
  let o := X.toCode.2
  have hB : (fun c => decide (c ∈ Finset.univ.filter
      fun c => X.linkCode.isPositive c = false)) = P.orientedState o := funext fun c => by
    have hd := P.isDisorientedAt_toLinkDiagram o (B := P.stateFinset (P.orientedState o))
      (P.mem_stateFinset (P.orientedState o)) c
    have hne : ¬Canon.ClarkMorrisonWalker.IsDisorientedAt (P.toLinkDiagram o)
        (P.stateFinset (P.orientedState o)) c := fun e => hd.1 e rfl
    have hm := P.mem_stateFinset (P.orientedState o) c
    unfold Canon.ClarkMorrisonWalker.IsDisorientedAt at hne
    have key : ∀ s p : Bool, s ≠ p → decide (p = false) = s := by decide
    refine (decide_eq_decide.2 ((Finset.mem_filter).trans (and_iff_right (Finset.mem_univ c)))).trans
      (key _ _ fun e => hne ?_)
    exact ((decide_eq_decide.2 hm).trans (Bool.decide_coe _)).trans e
  refine { edge := fun x => ?_, smoothPartner := fun x => ?_, ne := fun c => ?_ }
  · exact (congrArg (fun d => k (Sum.inl d)) (P.slotDart_toLinkDiagram_edge o x)).trans (hκ.edge_eq _)
  · refine (congrArg (fun d => k (Sum.inl d)) ((P.slotDart_smoothPartner o _ x).trans
      (congrArg (fun s => P.smooth s (P.slotDart o x)) hB))).trans (hκ.smooth_eq _)
  · intro e
    exact hκ.opp_ne _ ((congrArg (fun d => k (Sum.inl d)) (P.slotDart_opposite o (c, 0)).symm).trans
      e.symm)

/-- The circle through a point, read on the code. -/
theorem loopCircleEquiv_loopThrough (hD : X.linkTangle.IsPlanar) (s : X.State)
    (p : CodePoint X.toCode) :
    X.loopCircleEquiv hD s (loopThrough X s p) =
      Canon.UnorientedVirtualTangleDiagram.closedCircleOf hD (X.stateSet s)
        ((codePoint X).symm p) := by
  rcases p with ⟨c, v⟩ | l
  · refine (OrientedTangleDiagram.loopCircleEquiv_dartLoop X hD s c v).trans ?_
    refine congrArg (fun x => Canon.UnorientedVirtualTangleDiagram.closedCircleOf hD (X.stateSet s)
      (Sum.inl x)) ?_
    exact (Equiv.eq_symm_apply _).2 (OrientedTangleDiagram.slotDart_dartSlot X c v)
  · exact OrientedTangleDiagram.loopCircleEquiv_inl X hD s l

/-- **A coloured comparison comes from one of the code.** -/
theorem FormalComparison.exists_codeComparison (κ : FormalComparison R ω X)
    (hω : (ω : R) ^ 2 = -1) (hD : X.linkTangle.IsPlanar) (k : CodePoint X.toCode → Bool)
    (hκ : κ.IsColouredBy k) :
    ∃ κ₀ : Canon.ClarkMorrisonWalker.FormalComparison (D := X.linkCode)
        (Canon.ClarkMorrisonWalker.plainFunctor R ω) hD,
      (∀ B, κ₀.IsColouredAt (fun p => k (codePoint X p)) B) ∧
        ∀ s, stateComparisonIso X κ₀ s = κ.iso s := by
  refine exists_formalComparison_of_states X hω hκ.isCanonicalColour κ.iso (fun s t => ?_)
    fun s => ?_
  · exact (congrArg (· ≫ (κ.iso t).hom) (seamlessCob_map_eq_plainHomRead _)).symm.trans
      (κ.comm_all s t)
  · obtain ⟨⟨u, Y, hu, hd, hdeg, hcol, hbij, hcell⟩, -⟩ := hκ.exists_surfaces s
    refine ⟨Y, u, hu, hd, hdeg, ?_, hbij, fun a => ?_⟩
    · refine cast (congrArg (fun f => Y.IsColouredBy _ (X.toCode.1.endColour X.toCode.2 s f))
        (funext fun q => ?_)) hcol
      exact (congrArg k ((codePoint X).apply_symm_apply q)).symm
    · refine Eq.trans ?_ ((hcell a).trans (congrArg (fun l => Y.compOf (Y.regionOf (Sum.inl l))) ?_))
      · rcases a with C | ⟨m, b⟩ <;> rfl
      · refine (X.loopCircleEquiv hD s).injective ((loopCircleEquiv_loopThrough hD s _).trans ?_)
        refine Eq.trans ?_ ((X.loopCircleEquiv hD s).apply_symm_apply _).symm
        rcases a with C | ⟨m, b⟩ <;> rfl

end Export

end
