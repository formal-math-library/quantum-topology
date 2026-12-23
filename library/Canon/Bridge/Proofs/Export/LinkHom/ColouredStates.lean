/-
Coloured comparisons at the states of a tangle diagram without ends.
-/
import Canon.Bridge.Proofs.Export.LinkHom.StateCells
import Canon.Bridge.Proofs.Export.LinkHom.StateSurfaces
import Canon.Bridge.Proofs.Export.LinkHom.SurfaceColours
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.StateComparison

/-!
# Coloured comparisons at a state

Where a comparison is coloured, its isomorphism between the circles of a smoothing and the
disoriented smoothing of the state is, forwards, a unit times a coloured surface of degree zero
without dots in each component of which there is one circle, with the circles and sides of marks
that lie on it.

## Main results

* `Export.exists_colouredSurface_stateComparisonIso_hom`.
-/

noncomputable section

open Sum
open BarNatan (OrientedTangleDiagram)
open ClarkMorrisonWalker (DisCob DisorientedSmoothing DisorientedSurface homEquivOfRelabellings
  sidePiece)
open Canon.ClarkMorrisonWalker (plainFunctor FormalComparison)

attribute [local instance]
  ClarkMorrisonWalker.DisorientedSmoothing.circleFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sourceFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sinkFintype

namespace Export

/-- The piece of boundary at a cell of the upper end. -/
def upperPiece {S T : DisorientedSmoothing} (Y : DisorientedSurface S T) :
    T.Circle ⊕ T.Mark × Bool → ClarkMorrisonWalker.BoundaryPiece S T Y.Seam
  | inl C => inr (inl C)
  | inr (m, b) => sidePiece Y.seamOf (inr m) b

/-- A surface without dots in the other form has none in this one. -/
theorem dots_eq_zero_of_relabel {S T : DisorientedSmoothing}
    {S' T' : Canon.ClarkMorrisonWalker.DisorientedSmoothing}
    {α : Canon.ClarkMorrisonWalker.Relabelling S.toOther S'}
    {β : Canon.ClarkMorrisonWalker.Relabelling T.toOther T'} {Y : DisorientedSurface S T}
    {f : Canon.ClarkMorrisonWalker.DisorientedSurface S' T'}
    (h : (Y.toOther.relabel α β).IsHomeomorphic f) (hf : f.IsUndotted) (r : Y.Region) :
    Y.dots r = 0 := by
  classical
  obtain ⟨e, -, hreg⟩ := h
  have h₁ : Y.otherRegion r ∈ Y.toOther.regions := by
    rw [ClarkMorrisonWalker.DisorientedSurface.regions_toOther]
    exact Multiset.mem_map_of_mem _ (@Finset.mem_univ_val _ (Fintype.ofFinite _) r)
  refine hf _ (hreg ▸ Multiset.mem_map_of_mem
    (Canon.BarNatan.ComponentData.map (Canon.ClarkMorrisonWalker.DisorientedSurface.renameSeams e))
    (Multiset.mem_map_of_mem (Canon.BarNatan.ComponentData.map
      (Sum.map α.circle (Sum.map β.circle id))) h₁))

section relabelled

variable {S T : DisorientedSmoothing} {S' T' : Canon.ClarkMorrisonWalker.DisorientedSmoothing}
  {α : Canon.ClarkMorrisonWalker.Relabelling S.toOther S'}
  {β : Canon.ClarkMorrisonWalker.Relabelling T.toOther T'} {Y : DisorientedSurface S T}
  {f : Canon.ClarkMorrisonWalker.DisorientedSurface S' T'}
  (h : (Y.toOther.relabel α β).IsHomeomorphic f)

include h in
/-- A surface of degree zero has degree zero however it is relabelled. -/
theorem degree_eq_zero_of_relabel (hf : f.IsUndotted) (hχ : f.eulerChar = 0) : Y.degree = 0 := by
  rw [← ClarkMorrisonWalker.degree_toOtherCob,
    ← Canon.ClarkMorrisonWalker.DisorientedSurface.degree_relabel Y.toOther α β, h.degree_eq]
  unfold Canon.ClarkMorrisonWalker.DisorientedSurface.degree
  rw [Multiset.map_congr rfl hf, hχ]
  simp

include h in
/-- Labels that are those of circles of the lower end are so however the surface is relabelled. -/
theorem isLabelledBy_iff_of_relabel {π : T'.Circle ⊕ T'.Mark → S'.Circle}
    (hf : ∀ a b, f.IsLabelledBy a b ↔ ∀ x, b x = a (inl (π x)))
    {π' : T.Circle ⊕ T.Mark → S.Circle}
    (hπ : ∀ y, α.circle (π' y) = π (Sum.map β.circle β.mark y))
    (a : S.Circle ⊕ S.Mark → Bool) (b : T.Circle ⊕ T.Mark → Bool) :
    Y.toOther.IsLabelledBy a b ↔ ∀ y, b y = a (inl (π' y)) := by
  have ha : (a ∘ Sum.map α.circle.symm α.mark.symm) ∘ Sum.map α.circle α.mark = a := funext
    fun x => congrArg a (by
      rcases x with x | x
      exacts [congrArg inl (α.circle.symm_apply_apply x),
        congrArg inr (α.mark.symm_apply_apply x)])
  have hb : (b ∘ Sum.map β.circle.symm β.mark.symm) ∘ Sum.map β.circle β.mark = b := funext
    fun x => congrArg b (by
      rcases x with x | x
      exacts [congrArg inl (β.circle.symm_apply_apply x),
        congrArg inr (β.mark.symm_apply_apply x)])
  have hr := Canon.ClarkMorrisonWalker.DisorientedSurface.isLabelledBy_relabel_iff
    (Y := Y.toOther) α β (a := a ∘ Sum.map α.circle.symm α.mark.symm)
    (b := b ∘ Sum.map β.circle.symm β.mark.symm)
  rw [ha, hb] at hr
  refine hr.symm.trans (Iff.trans ⟨isLabelledBy_of_isHomeomorphic h,
    isLabelledBy_of_isHomeomorphic h.symm⟩ ((hf _ _).trans ?_))
  have key : ∀ y, (a ∘ Sum.map α.circle.symm α.mark.symm)
      (inl (π (Sum.map β.circle β.mark y))) = a (inl (π' y)) := fun y => by
    rw [← hπ y]
    exact congrArg a (congrArg inl (α.circle.symm_apply_apply _))
  constructor
  · intro hx y
    exact ((congrFun hb y).symm.trans (hx _)).trans (key y)
  · intro hy x
    obtain ⟨y, rfl⟩ : ∃ y, Sum.map β.circle β.mark y = x :=
      ⟨Sum.map β.circle.symm β.mark.symm x, by
        rcases x with x | x
        exacts [congrArg inl (β.circle.apply_symm_apply x),
          congrArg inr (β.mark.apply_symm_apply x)]⟩
    exact ((congrFun hb y).trans (hy y)).trans (key y).symm

end relabelled

variable {R : Type} [CommRing R] {ω : Rˣ} (X : OrientedTangleDiagram [])
  {hD : X.linkTangle.IsPlanar}
  (κ : FormalComparison (D := X.toCode.1.toLinkDiagram X.toCode.2) (plainFunctor R ω) hD)

/-- The loop of the smoothing on which a cell of the state lies. -/
def cellLoop (hD : X.linkTangle.IsPlanar) (s : X.State)
    (a : (X.toCode.1.disorientedSmoothing X.toCode.2 s).Circle ⊕
      (X.toCode.1.disorientedSmoothing X.toCode.2 s).Mark × Bool) : (X.smoothing s).Loop :=
  (X.loopCircleEquiv hD s).symm (Canon.UnorientedVirtualTangleDiagram.closedCircleOf hD
    (X.stateSet s) ((X.toCode.1.codeDartPoint X.toCode.2).symm
      (cellPoint X.toCode.1 X.toCode.2 a)))

variable {X} in
/-- The two sides of a mark lie on one loop. -/
theorem cellLoop_mark (s : X.State) (m : (X.toCode.1.disorientedSmoothing X.toCode.2 s).Mark)
    (b : Bool) : cellLoop X hD s (inr (m, b)) = cellLoop X hD s (inr (m, true)) := by
  cases b
  · refine congrArg (X.loopCircleEquiv hD s).symm ?_
    refine Eq.trans (stateCircle_cell X.toCode.1 X.toCode.2
      (X.toCode.1.mem_stateFinset s) hD (inr (m, false))).symm (Eq.trans ?_
        (stateCircle_cell X.toCode.1 X.toCode.2 (X.toCode.1.mem_stateFinset s) hD (inr (m, true))))
    exact Canon.ClarkMorrisonWalker.stateCircle_mark_not (b := true) _
  · rfl

/-- **A coloured comparison is forwards a unit times a coloured surface**: of degree zero and
without dots, each of its components holding one loop with the cells on it. -/
theorem exists_colouredSurface_stateComparisonIso_hom
    {k : Canon.LinkHomology.PointColouring (X.toCode.1.toLinkDiagram X.toCode.2)}
    (hk : Canon.LinkHomology.IsColoured (X.toCode.1.toLinkDiagram X.toCode.2)
      (Finset.univ.filter fun c => (X.toCode.1.toLinkDiagram X.toCode.2).isPositive c = false) k)
    (s : X.State) (hκ : κ.IsColouredAt k (X.stateSet s)) :
    ∃ (Y : DisorientedSurface (DisorientedSmoothing.ofCircles (X.smoothing s).Loop)
        (X.toCode.1.disorientedSmoothing X.toCode.2 s)) (w : Rˣ),
      (stateComparisonIso X κ s).hom = (w : R) • DisCob.ofSurface Y ∧
      (∀ r, Y.dots r = 0) ∧ Y.degree = 0 ∧
      Y.IsColouredBy (fun _ => false)
        (X.toCode.1.endColour X.toCode.2 s fun q =>
          k ((X.toCode.1.codeDartPoint X.toCode.2).symm q)) ∧
      Function.Bijective (fun l => Y.compOf (Y.regionOf (inl l))) ∧
      ∀ a, Y.compOf (Y.regionOf (upperPiece Y a)) =
        Y.compOf (Y.regionOf (inl (cellLoop X hD s a))) := by
  obtain ⟨P, Q, h, ⟨w, hw⟩, -⟩ := hκ
  let α := stateRelabelling X hD s
  let β := X.toCode.1.codeRelabelling X.toCode.2 (X.toCode.1.mem_stateFinset s)
  obtain ⟨Y, hY⟩ := exists_surface_relabel α β P
  have hlab := isLabelledBy_iff_of_relabel hY h.isLabelledBy_hom_iff
    (π' := fun y => cellLoop X hD s (y.map id fun m => (m, true))) fun y => by
      refine ((X.loopCircleEquiv hD s).apply_symm_apply _).trans ?_
      refine Eq.trans (stateCircle_cell X.toCode.1 X.toCode.2
        (X.toCode.1.mem_stateFinset s) hD (y.map id fun m => (m, true))).symm ?_
      rcases y with y | y <;> rfl
  refine ⟨Y, w, ?_, dots_eq_zero_of_relabel hY h.isUndotted_hom,
    degree_eq_zero_of_relabel hY h.isUndotted_hom h.eulerChar_hom, ?_, ?_, ?_⟩
  · refine (homEquivOfRelabellings R ω α β).injective
      ((homEquiv_stateComparisonIso_hom X κ s).trans ?_)
    refine ((congrArg Canon.ClarkMorrisonWalker.dottedMap hw).trans
      (Canon.ClarkMorrisonWalker.dottedMap_smul (w : R) _)).trans ?_
    refine Eq.trans ?_ ((homEquivOfRelabellings R ω α β).map_smul (w : R) _).symm
    refine congrArg ((w : R) • ·) ?_
    refine Eq.trans ?_ (ClarkMorrisonWalker.homEquivOfRelabellings_ofSurface α β Y).symm
    exact congrArg ClarkMorrisonWalker.otherClass (Quotient.sound hY.symm)
  · have hc := isColouredBy_of_toOther (isColouredBy_of_relabel
      (isColouredBy_of_isHomeomorphic hY.symm h.isColouredBy_hom))
    refine cast (congrArg₂ Y.IsColouredBy rfl (funext fun a => ?_)) hc
    exact stateColour_cell X.toCode.1 X.toCode.2 (X.toCode.1.mem_stateFinset s) hk a
  · have : IsEmpty (DisorientedSmoothing.ofCircles (X.smoothing s).Loop).Mark :=
      ⟨fun m => m.elim PEmpty.elim PEmpty.elim⟩
    exact bijective_circleComponent (S := DisorientedSmoothing.ofCircles (X.smoothing s).Loop)
      (T := X.toCode.1.disorientedSmoothing X.toCode.2 s) (Y := Y) hlab
      (spans_of_relabel (spans_of_isHomeomorphic hY.symm h.spans_hom))
  · rintro (C | ⟨m, b⟩)
    · exact component_upperCircle (S := DisorientedSmoothing.ofCircles (X.smoothing s).Loop)
        (T := X.toCode.1.disorientedSmoothing X.toCode.2 s) (Y := Y) hlab C
    · refine (Y.compOf_side (Y.seamOf (inr m)) b).trans
        ((component_upperMark (S := DisorientedSmoothing.ofCircles (X.smoothing s).Loop)
          (T := X.toCode.1.disorientedSmoothing X.toCode.2 s) (Y := Y) hlab m).trans ?_)
      rw [cellLoop_mark s m b]
      rfl

end Export

end
