/-
Coloured comparisons at the states of a tangle diagram without ends, backwards.
-/
import Canon.Bridge.Proofs.Export.LinkHom.ColouredStates

/-!
# Coloured comparisons at a state, backwards

Where a comparison is coloured, its isomorphism is backwards too a unit times a coloured surface
of degree zero without dots with one circle in each component.

## Main results

* `Export.exists_colouredSurface_stateComparisonIso_inv`.
-/

noncomputable section

open Sum
open BarNatan (OrientedTangleDiagram)
open ClarkMorrisonWalker (DisCob DisorientedSmoothing DisorientedSurface homEquivOfRelabellings
  sidePiece)
open Canon.ClarkMorrisonWalker (plainFunctor FormalComparison)
open Canon.ClarkMorrisonWalker.DisorientedSurface (atomLabel)

attribute [local instance]
  ClarkMorrisonWalker.DisorientedSmoothing.circleFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sourceFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sinkFintype

namespace Export

/-- The piece of boundary at a cell of the lower end. -/
def lowerPiece {S T : DisorientedSmoothing} (Y : DisorientedSurface S T) :
    S.Circle ⊕ S.Mark × Bool → ClarkMorrisonWalker.BoundaryPiece S T Y.Seam
  | inl C => inl C
  | inr (m, b) => sidePiece Y.seamOf (inl m) b

section labels

variable {S T : DisorientedSmoothing} {Y : DisorientedSurface S T}
  {π : S.Circle ⊕ S.Mark → T.Circle}
  (hlab : ∀ a b, Y.toOther.IsLabelledBy b a ↔ ∀ x, b x = a (inl (π x)))

include hlab in
/-- A circle of the lower end lies in the component of its image. -/
theorem component_lowerCircle (x : S.Circle) :
    Y.compOf (Y.regionOf (inl x)) = Y.compOf (Y.regionOf (inr (inl (π (inl x))))) := by
  classical
  have h := (hlab _ _).1 (isLabelledBy_toOther_of_component
    fun C => decide (C = Y.compOf (Y.regionOf (inl x)))) (inl x)
  exact (of_decide_eq_true (h.symm.trans (decide_eq_true rfl))).symm

include hlab in
/-- A mark of the lower end lies in the component of its image. -/
theorem component_lowerMark (m : S.Mark) :
    Y.seamComp (Y.seamOf (inl m)) = Y.compOf (Y.regionOf (inr (inl (π (inr m))))) := by
  classical
  have h := (hlab _ _).1 (isLabelledBy_toOther_of_component
    fun C => decide (C = Y.seamComp (Y.seamOf (inl m)))) (inr m)
  exact (of_decide_eq_true (h.symm.trans (decide_eq_true rfl))).symm

variable [IsEmpty T.Mark]

include hlab in
/-- **Every component has exactly one circle of the upper end.** -/
theorem bijective_upperCircleComponent (hspans : Y.toOther.Spans) :
    Function.Bijective fun c : T.Circle => Y.compOf (Y.regionOf (inr (inl c))) := by
  classical
  refine ⟨fun c c' h => ?_, fun C => ?_⟩
  · obtain ⟨f, -, hf⟩ := exists_component_of_isLabelledBy_toOther
      ((hlab (Sum.elim (fun x => decide (x = c)) isEmptyElim)
        (fun x => decide (π x = c))).2 fun x => rfl)
    have := ((hf c').symm.trans (congrArg f h.symm)).trans (hf c)
    exact (of_decide_eq_true (this.trans (decide_eq_true rfl))).symm
  · by_contra hC
    push Not at hC
    let f : Y.Component → Bool := fun D => decide (D = C)
    have hup : ∀ c, f (Y.compOf (Y.regionOf (inr (inl c)))) = false :=
      fun c => decide_eq_false (hC c)
    have hseam : ∀ z, f (Y.seamComp z) = false := by
      refine hspans.eq_false (fun z => f (Y.seamComp z)) ?_ ?_
      · intro R hR x hx y hy
        obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hR
        have key : ∀ p, Y.regionOf p = r → atomLabel (S := S.toOther) (T := T.toOther)
            (fun _ => false) (fun _ => false) (fun z => f (Y.seamComp z)) p =
              f (Y.compOf r) := by
          rintro (p | p | ⟨z, i⟩) rfl
          · exact ((congrArg f (component_lowerCircle hlab p)).trans (hup _)).symm
          · exact (hup p).symm
          · exact congrArg f (Y.compOf_side z i).symm
        exact (key x (Y.mem_otherRegion.1 hx)).trans (key y (Y.mem_otherRegion.1 hy)).symm
      · rintro (m | m)
        · exact (congrArg f (component_lowerMark hlab m)).trans (hup _)
        · exact isEmptyElim (α := T.Mark) m
    induction C using Quot.ind with
    | mk r =>
      obtain ⟨p, hp⟩ := hspans.nonempty _ (Multiset.mem_map_of_mem Y.otherRegion
        (@Finset.mem_univ_val _ (Fintype.ofFinite _) r))
      rw [Y.mem_otherRegion] at hp
      subst hp
      rcases p with p | p | ⟨z, i⟩
      · exact hC _ (component_lowerCircle hlab p).symm
      · exact hC p rfl
      · have := hseam z
        rw [decide_eq_false_iff_not] at this
        exact this (Y.compOf_side z i).symm

end labels

section relabelled

variable {S T : DisorientedSmoothing} {S' T' : Canon.ClarkMorrisonWalker.DisorientedSmoothing}
  {α : Canon.ClarkMorrisonWalker.Relabelling S.toOther S'}
  {β : Canon.ClarkMorrisonWalker.Relabelling T.toOther T'} {Y : DisorientedSurface S T}
  {f : Canon.ClarkMorrisonWalker.DisorientedSurface S' T'}
  (h : (Y.toOther.relabel α β).IsHomeomorphic f)

include h in
/-- Labels that are those of circles of the upper end are so however the surface is relabelled. -/
theorem isLabelledBy_upper_iff_of_relabel {π : S'.Circle ⊕ S'.Mark → T'.Circle}
    (hf : ∀ a b, f.IsLabelledBy b a ↔ ∀ x, b x = a (inl (π x)))
    {π' : S.Circle ⊕ S.Mark → T.Circle}
    (hπ : ∀ y, β.circle (π' y) = π (Sum.map α.circle α.mark y))
    (a : T.Circle ⊕ T.Mark → Bool) (b : S.Circle ⊕ S.Mark → Bool) :
    Y.toOther.IsLabelledBy b a ↔ ∀ y, b y = a (inl (π' y)) := by
  have ha : (a ∘ Sum.map β.circle.symm β.mark.symm) ∘ Sum.map β.circle β.mark = a := funext
    fun x => congrArg a (by
      rcases x with x | x
      exacts [congrArg inl (β.circle.symm_apply_apply x),
        congrArg inr (β.mark.symm_apply_apply x)])
  have hb : (b ∘ Sum.map α.circle.symm α.mark.symm) ∘ Sum.map α.circle α.mark = b := funext
    fun x => congrArg b (by
      rcases x with x | x
      exacts [congrArg inl (α.circle.symm_apply_apply x),
        congrArg inr (α.mark.symm_apply_apply x)])
  have hr := Canon.ClarkMorrisonWalker.DisorientedSurface.isLabelledBy_relabel_iff
    (Y := Y.toOther) α β (a := b ∘ Sum.map α.circle.symm α.mark.symm)
    (b := a ∘ Sum.map β.circle.symm β.mark.symm)
  rw [ha, hb] at hr
  refine hr.symm.trans (Iff.trans ⟨isLabelledBy_of_isHomeomorphic h,
    isLabelledBy_of_isHomeomorphic h.symm⟩ ((hf _ _).trans ?_))
  have key : ∀ y, (a ∘ Sum.map β.circle.symm β.mark.symm)
      (inl (π (Sum.map α.circle α.mark y))) = a (inl (π' y)) := fun y => by
    rw [← hπ y]
    exact congrArg a (congrArg inl (β.circle.symm_apply_apply _))
  constructor
  · intro hx y
    exact ((congrFun hb y).symm.trans (hx _)).trans (key y)
  · intro hy x
    obtain ⟨y, rfl⟩ : ∃ y, Sum.map α.circle α.mark y = x :=
      ⟨Sum.map α.circle.symm α.mark.symm x, by
        rcases x with x | x
        exacts [congrArg inl (α.circle.apply_symm_apply x),
          congrArg inr (α.mark.apply_symm_apply x)]⟩
    exact ((congrFun hb y).trans (hy y)).trans (key y).symm

end relabelled

variable {R : Type} [CommRing R] {ω : Rˣ} (X : OrientedTangleDiagram [])
  {hD : X.linkTangle.IsPlanar}
  (κ : FormalComparison (D := X.toCode.1.toLinkDiagram X.toCode.2) (plainFunctor R ω) hD)

/-- **A coloured comparison is backwards a unit times a coloured surface**: of degree zero and
without dots, each of its components holding one loop with the cells on it. -/
theorem exists_colouredSurface_stateComparisonIso_inv
    {k : Canon.LinkHomology.PointColouring (X.toCode.1.toLinkDiagram X.toCode.2)}
    (hk : Canon.LinkHomology.IsColoured (X.toCode.1.toLinkDiagram X.toCode.2)
      (Finset.univ.filter fun c => (X.toCode.1.toLinkDiagram X.toCode.2).isPositive c = false) k)
    (s : X.State) (hκ : κ.IsColouredAt k (X.stateSet s)) :
    ∃ (Y : DisorientedSurface (X.toCode.1.disorientedSmoothing X.toCode.2 s)
        (DisorientedSmoothing.ofCircles (X.smoothing s).Loop)) (w : Rˣ),
      (stateComparisonIso X κ s).inv = (w : R) • DisCob.ofSurface Y ∧
      (∀ r, Y.dots r = 0) ∧ Y.degree = 0 ∧
      Y.IsColouredBy
        (X.toCode.1.endColour X.toCode.2 s fun q =>
          k ((X.toCode.1.codeDartPoint X.toCode.2).symm q)) (fun _ => false) ∧
      Function.Bijective (fun l => Y.compOf (Y.regionOf (inr (inl l)))) ∧
      ∀ a, Y.compOf (Y.regionOf (lowerPiece Y a)) =
        Y.compOf (Y.regionOf (inr (inl (cellLoop X hD s a)))) := by
  obtain ⟨P, Q, h, -, ⟨w, hw⟩⟩ := hκ
  let β := stateRelabelling X hD s
  let α := X.toCode.1.codeRelabelling X.toCode.2 (X.toCode.1.mem_stateFinset s)
  obtain ⟨Y, hY⟩ := exists_surface_relabel α β Q
  have hlab := isLabelledBy_upper_iff_of_relabel hY
    (fun a b => h.isLabelledBy_inv_iff a b)
    (π' := fun y => cellLoop X hD s (y.map id fun m => (m, true))) fun y => by
      refine ((X.loopCircleEquiv hD s).apply_symm_apply _).trans ?_
      refine Eq.trans (stateCircle_cell X.toCode.1 X.toCode.2
        (X.toCode.1.mem_stateFinset s) hD (y.map id fun m => (m, true))).symm ?_
      rcases y with y | y <;> rfl
  refine ⟨Y, w, ?_, dots_eq_zero_of_relabel hY h.isUndotted_inv,
    degree_eq_zero_of_relabel hY h.isUndotted_inv h.eulerChar_inv, ?_, ?_, ?_⟩
  · refine (homEquivOfRelabellings R ω α β).injective
      ((homEquiv_stateComparisonIso_inv X κ s).trans ?_)
    refine ((congrArg Canon.ClarkMorrisonWalker.dottedMap hw).trans
      (Canon.ClarkMorrisonWalker.dottedMap_smul (w : R) _)).trans ?_
    refine Eq.trans ?_ ((homEquivOfRelabellings R ω α β).map_smul (w : R) _).symm
    refine congrArg ((w : R) • ·) ?_
    refine Eq.trans ?_ (ClarkMorrisonWalker.homEquivOfRelabellings_ofSurface α β Y).symm
    exact congrArg ClarkMorrisonWalker.otherClass (Quotient.sound hY.symm)
  · have hc := isColouredBy_of_toOther (isColouredBy_of_relabel
      (isColouredBy_of_isHomeomorphic hY.symm h.isColouredBy_inv))
    refine cast (congrArg₂ Y.IsColouredBy (funext fun a => ?_) rfl) hc
    exact stateColour_cell X.toCode.1 X.toCode.2 (X.toCode.1.mem_stateFinset s) hk a
  · have : IsEmpty (DisorientedSmoothing.ofCircles (X.smoothing s).Loop).Mark :=
      ⟨fun m => m.elim PEmpty.elim PEmpty.elim⟩
    exact bijective_upperCircleComponent (S := X.toCode.1.disorientedSmoothing X.toCode.2 s)
      (T := DisorientedSmoothing.ofCircles (X.smoothing s).Loop) (Y := Y) hlab
      (spans_of_relabel (spans_of_isHomeomorphic hY.symm h.spans_inv))
  · rintro (C | ⟨m, b⟩)
    · exact component_lowerCircle (S := X.toCode.1.disorientedSmoothing X.toCode.2 s)
        (T := DisorientedSmoothing.ofCircles (X.smoothing s).Loop) (Y := Y) hlab C
    · refine (Y.compOf_side (Y.seamOf (inl m)) b).trans
        ((component_lowerMark (S := X.toCode.1.disorientedSmoothing X.toCode.2 s)
          (T := DisorientedSmoothing.ofCircles (X.smoothing s).Loop) (Y := Y) hlab m).trans ?_)
      rw [cellLoop_mark s m b]
      rfl

end Export

end
