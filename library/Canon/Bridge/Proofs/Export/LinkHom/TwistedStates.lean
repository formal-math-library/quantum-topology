/-
The twist of a comparison of a drawn diagram at the oriented state.
-/
import Canon.Bridge.Proofs.Export.LinkHom.FrameComparisons

/-!
# The twist at the oriented state

A drawn diagram has comparisons that are coloured at every state by the winding colour and are at
the oriented state a surface itself, with one closed seam on the cylinder of each circle coloured
true and none on the others.

## Main results

* `Export.exists_seamEquiv_of_colourCylinder`;
* `Export.exists_twistedComparison`.
-/

noncomputable section

open Sum
open BarNatan (OrientedTangleDiagram)
open ClarkMorrisonWalker (DisCob DisorientedSmoothing DisorientedSurface)
open Canon.ClarkMorrisonWalker (plainFunctor FormalComparison gaussianUnitI)
open Canon.ClarkMorrisonWalker.DisorientedSurface (colourCylinder cylinderPiece renameSeams)

attribute [local instance]
  ClarkMorrisonWalker.DisorientedSmoothing.circleFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sourceFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sinkFintype
  ClarkMorrisonWalker.isEmpty_mark_ofCircles

namespace Export

attribute [local instance] isEmpty_mark_orientedState

/-- A surface of the shape of a coloured cylinder has a seam for each circle coloured true, its
fringe towards the circle of the source under that circle and its other side towards the circle
itself. -/
theorem exists_seamEquiv_of_colourCylinder {S T : DisorientedSmoothing}
    {T' : Canon.ClarkMorrisonWalker.DisorientedSmoothing} [IsEmpty T'.Mark] {A : Type} [Fintype A]
    [DecidableEq A] {α : Canon.ClarkMorrisonWalker.Relabelling S.toOther
      (Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles A)}
    {β : Canon.ClarkMorrisonWalker.Relabelling T.toOther T'} {Y : DisorientedSurface S T}
    {e : T'.Circle ≃ A} {c : T'.Circle → Bool} {col : T.Circle → Bool}
    {π : T.Circle → S.Circle} (hπ : ∀ C, α.circle (π C) = e (β.circle C))
    (hcol : ∀ C, c (β.circle C) = col C)
    (h : (Y.toOther.relabel α β).IsHomeomorphic (colourCylinder e c)) :
    ∃ σ : Y.Seam ≃ {C : T.Circle // col C = true},
      ∀ z, Y.regionOf (inr (inr (z, true))) = Y.regionOf (inl (π (σ z).1)) ∧
        Y.regionOf (inr (inr (z, false))) = Y.regionOf (inr (inl (σ z).1)) := by
  classical
  obtain ⟨ε, -, hreg⟩ := h
  have key : ∀ a b, cylinderPiece (S := T') e c (renameSeams ε (Sum.map α.circle
        (Sum.map β.circle id) a)) =
      cylinderPiece e c (renameSeams ε (Sum.map α.circle (Sum.map β.circle id) b)) →
      Y.regionOf a = Y.regionOf b := by
    intro a b hab
    obtain ⟨R, hR, h₁, h₂⟩ : ∃ R ∈ (colourCylinder e c).regions,
        renameSeams ε (Sum.map α.circle (Sum.map β.circle id) a) ∈ R.boundary ∧
          renameSeams ε (Sum.map α.circle (Sum.map β.circle id) b) ∈ R.boundary :=
      Canon.ClarkMorrisonWalker.DisorientedSurface.exists_mem_regions_ofPieces _ _ _ hab
    rw [← hreg] at hR
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hR
    obtain ⟨Q', hQ', rfl⟩ := Multiset.mem_map.1 hQ
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hQ'
    have hinj : Function.Injective fun p => renameSeams (S :=
        Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles A) (T := T') ε
          (Sum.map α.circle (Sum.map β.circle id) p) :=
      (Function.Injective.sumMap Function.injective_id (Function.Injective.sumMap
        Function.injective_id (Function.Injective.prodMap ε.injective Function.injective_id))).comp
          (α.circle.injective.sumMap (β.circle.injective.sumMap Function.injective_id))
    have hmem : ∀ p, renameSeams ε (Sum.map α.circle (Sum.map β.circle id) p) ∈
        (Canon.BarNatan.ComponentData.map (renameSeams (S :=
          Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles A) (T := T') ε)
          (Canon.BarNatan.ComponentData.map (Sum.map α.circle (Sum.map β.circle id))
            (Y.otherRegion r))).boundary → Y.regionOf p = r := by
      intro p hp
      obtain ⟨u, hu, eu⟩ := Finset.mem_image.1 hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
      obtain rfl : v = p := hinj eu
      exact Y.mem_otherRegion.1 hv
    exact (hmem a h₁).trans (hmem b h₂).symm
  refine ⟨(ε : Y.Seam ≃ {s : T'.Circle // c s = true}).trans
    (Equiv.subtypeEquiv β.circle.symm fun s => ?_), fun z => ?_⟩
  · rw [← hcol, Equiv.apply_symm_apply]
  set w : {s : T'.Circle // c s = true} := ε z with hw
  refine ⟨key (inr (inr (z, true))) (inl (π (β.circle.symm w.1))) ?_,
    key (inr (inr (z, false))) (inr (inl (β.circle.symm w.1))) ?_⟩
  · show cylinderPiece e c (inr (inr (w, true))) =
      cylinderPiece e c (inl (α.circle (π (β.circle.symm w.1))))
    rw [hπ, Equiv.apply_symm_apply]
    simp [Canon.ClarkMorrisonWalker.DisorientedSurface.cylinderPiece]
  · show cylinderPiece e c (inr (inr (w, false))) =
      cylinderPiece e c (inr (inl (β.circle (β.circle.symm w.1))))
    rw [Equiv.apply_symm_apply]
    simp [Canon.ClarkMorrisonWalker.DisorientedSurface.cylinderPiece, w.2]

/-- **A drawn diagram has a comparison coloured by the winding colour and twisted at the oriented
state.** -/
theorem exists_twistedComparison (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode) :
    ∃ κ : FormalComparison (D := X.toCode.1.toLinkDiagram X.toCode.2)
        (plainFunctor GaussianInt gaussianUnitI) (isPlanar_linkTangle_of_frame X F),
      (∀ s : X.State, κ.IsColouredAt F.leftColour (X.stateSet s)) ∧
      ∃ Y : DisorientedSurface
          (DisorientedSmoothing.ofCircles
            (X.smoothing (X.toCode.1.orientedState X.toCode.2)).Loop)
          (X.toCode.1.disorientedSmoothing X.toCode.2 (X.toCode.1.orientedState X.toCode.2)),
        (stateComparisonIso X κ (X.toCode.1.orientedState X.toCode.2)).hom =
            DisCob.ofSurface Y ∧
          (stateComparisonIso X κ (X.toCode.1.orientedState X.toCode.2)).inv =
            DisCob.ofSurface Y.upsideDown ∧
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
  obtain ⟨κ, hκ, hcyl⟩ := exists_formalComparison_leftColour X F
  have : IsEmpty (Canon.ClarkMorrisonWalker.disorientedSmoothing X.linkCode
      (X.stateSet (X.toCode.1.orientedState X.toCode.2))).Mark :=
    isEmpty_mark_stateSet_orientedState X
  let e := Equiv.ofBijective _ (Canon.ClarkMorrisonWalker.bijective_stateCircle
    (hD := isPlanar_linkTangle_of_frame X F)
    (B := X.stateSet (X.toCode.1.orientedState X.toCode.2)))
  have : IsEmpty (Canon.ClarkMorrisonWalker.disorientedSmoothing
      (X.toCode.1.toLinkDiagram X.toCode.2)
      (X.toCode.1.stateFinset (X.toCode.1.orientedState X.toCode.2))).Mark :=
    isEmpty_mark_stateFinset_orientedState X
  obtain ⟨Y, hY, hY', hhom⟩ := hcyl e fun c => rfl
  refine ⟨κ, hκ, Y, hY, hY', dots_eq_zero_of_relabel hhom
      (Canon.ClarkMorrisonWalker.DisorientedSurface.isUndotted_colourCylinder e _),
    degree_eq_zero_of_relabel hhom
      (Canon.ClarkMorrisonWalker.DisorientedSurface.isUndotted_colourCylinder e _)
      (Canon.ClarkMorrisonWalker.DisorientedSurface.eulerChar_colourCylinder e _),
    ?_, ?_, ?_, exists_seamEquiv_of_colourCylinder (π := fun C =>
      cellLoop X (isPlanar_linkTangle_of_frame X F) _ (inl C)) (fun C => ?_) (fun C => ?_) hhom⟩
  · have hk := (Canon.LinkHomology.isCanonicalColour_windingColour F.drawnDiagram).toIsColoured
    refine cast (congrArg₂ Y.IsColouredBy rfl (funext fun a => ?_))
      (isColouredBy_of_toOther (isColouredBy_of_relabel (isColouredBy_of_isHomeomorphic hhom.symm
        (Canon.ClarkMorrisonWalker.DisorientedSurface.isColouredBy_colourCylinder e _))))
    rcases a with C | ⟨m, i⟩
    · exact stateColour_cell X.toCode.1 X.toCode.2
        (X.toCode.1.mem_stateFinset (X.toCode.1.orientedState X.toCode.2)) hk (inl C)
    · exact isEmptyElim ((X.toCode.1.codeRelabelling X.toCode.2
        (X.toCode.1.mem_stateFinset (X.toCode.1.orientedState X.toCode.2))).mark m)
  pick_goal 4
  · exact stateColour_cell X.toCode.1 X.toCode.2
      (X.toCode.1.mem_stateFinset (X.toCode.1.orientedState X.toCode.2))
      (Canon.LinkHomology.isCanonicalColour_windingColour F.drawnDiagram).toIsColoured (inl C)
  pick_goal 3
  · exact ((X.loopCircleEquiv (isPlanar_linkTangle_of_frame X F) _).apply_symm_apply _).trans
      (stateCircle_cell X.toCode.1 X.toCode.2 (X.toCode.1.mem_stateFinset
        (X.toCode.1.orientedState X.toCode.2)) (isPlanar_linkTangle_of_frame X F) (inl C)).symm
  all_goals
    have hlab := isLabelledBy_iff_of_relabel hhom
      (π := fun x => Sum.elim e (fun m => isEmptyElim m) x)
      (fun a b => (Canon.ClarkMorrisonWalker.DisorientedSurface.isLabelledBy_colourCylinder_iff
        e _).trans ⟨fun h x => x.rec h fun m => isEmptyElim m, fun h C => h (inl C)⟩)
      (π' := fun y => cellLoop X (isPlanar_linkTangle_of_frame X F)
        (X.toCode.1.orientedState X.toCode.2) (y.map id fun m => (m, true))) fun y => by
        rcases y with C | m
        · refine ((X.loopCircleEquiv (isPlanar_linkTangle_of_frame X F) _).apply_symm_apply _).trans
            ?_
          exact (stateCircle_cell X.toCode.1 X.toCode.2 (X.toCode.1.mem_stateFinset
            (X.toCode.1.orientedState X.toCode.2)) (isPlanar_linkTangle_of_frame X F) (inl C)).symm
        · exact isEmptyElim ((X.toCode.1.codeRelabelling X.toCode.2
            (X.toCode.1.mem_stateFinset (X.toCode.1.orientedState X.toCode.2))).mark m)
  · have : IsEmpty (DisorientedSmoothing.ofCircles
        (X.smoothing (X.toCode.1.orientedState X.toCode.2)).Loop).Mark :=
      ⟨fun m => m.elim PEmpty.elim PEmpty.elim⟩
    exact bijective_circleComponent
      (S := DisorientedSmoothing.ofCircles
        (X.smoothing (X.toCode.1.orientedState X.toCode.2)).Loop)
      (T := X.toCode.1.disorientedSmoothing X.toCode.2
        (X.toCode.1.orientedState X.toCode.2)) (Y := Y) hlab (spans_of_relabel (spans_of_isHomeomorphic hhom.symm
      (Canon.ClarkMorrisonWalker.DisorientedSurface.spans_colourCylinder e _)))
  · exact component_upperCircle
      (S := DisorientedSmoothing.ofCircles
        (X.smoothing (X.toCode.1.orientedState X.toCode.2)).Loop)
      (T := X.toCode.1.disorientedSmoothing X.toCode.2
        (X.toCode.1.orientedState X.toCode.2)) (Y := Y) hlab

end Export

end
