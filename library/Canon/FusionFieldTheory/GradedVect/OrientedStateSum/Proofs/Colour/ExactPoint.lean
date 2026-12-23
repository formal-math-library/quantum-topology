/-
The exact lifts on the curves without points.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ExactValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.FamilyCurves

/-!
# Exact lifts on empty curves

Let shifted cells with parameters and the rows of a theory both come from the point on the curves
without points. Then so do the cells with constant paths over them, their transposes, and so the
strict values of the exact lifts read in two directions: on empty curves these are one point,
whatever the parameter. The family of lifts of a selected point is constant at the collapsed point,
so this applies to it.

## Main results

* `FusionFieldTheory.CircleValue.exists_pointValue_exactLifts`: **the value on empty curves.**
* `FusionFieldTheory.CircleValue.strictHom_exactLifts_rowTheories_comp`, `pointValue_eq`: the
  values along a map of parameters, and that point as a value.
* `FusionFieldTheory.LiftFamily.exists_joinCells_point`: the family comes from the point there.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord CobordismLow
open Canon.Bordism (frameType)
open CobordismLow.DimensionOne (constPower)
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (rowCells onLevels shiftLevels decalage decalageMap pointIndex
  joinTranspose joinIndex joinRight lifts proj)
open FusionFieldTheory.TwoDim (emptyCurves pointDiagram)

noncomputable section

namespace FusionFieldTheory

namespace Extension

variable {J : Type} [SmallCategory J] {X X' Y : J ⥤ SSet.{0}} {K : SSet.{0}}

/-- Families of maps into a power are natural in the source. -/
theorem whiskerRight_uncurryFamily (g : X' ⟶ X) (V : X ⟶ Y ⋙ ihom K) :
    Functor.whiskerRight g (tensorRight K) ≫ uncurryFamily V = uncurryFamily (g ≫ V) := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  change g.app d ▷ K ≫ (β_ _ K).hom ≫ MonoidalClosed.uncurry (V.app d) =
    (β_ _ K).hom ≫ MonoidalClosed.uncurry (g.app d ≫ V.app d)
  rw [BraidedCategory.braiding_naturality_left_assoc, MonoidalClosed.uncurry_natural_left]

end Extension

namespace CircleValue

/-- The empty curves read in two directions, as the empty curves of one. -/
def toEmptyLines : emptyCurves.toDiagram ⟶ forgetLast ⋙ emptyLines where
  app _ :=
    { app := fun _ ↦ ↾fun x ↦ ⟨x.1, x.2⟩
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }
  naturality _ _ _ := SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- The inclusion of the empty curves with parameters. -/
abbrev emptyFamilyIncl (K : SSet.{0}) : emptyLines ⋙ tensorRight K ⟶ curves ⋙ tensorRight K :=
  Functor.whiskerRight (Rotation.emptyPart (frameType 1 1)).ι (tensorRight K)

/-- The empty curves with parameters to the point. -/
abbrev emptyFamilyPoint (K : SSet.{0}) : emptyLines ⋙ tensorRight K ⟶ pointLines :=
  Canon.mapSpace.proj emptyLines K ≫ toPointLines emptyLines

variable {K : SSet.{0}}

/-- The unit interval at a parameter. -/
def pointSection (t₀ : K _⦋0⦌) : pointLines ⟶ emptyLines ⋙ tensorRight K where
  app d := lift (unitLines.app d) (SSet.const t₀)
  naturality d d' f := by
    change pointLines.map f ≫ lift (unitLines.app d') (SSet.const t₀) =
      lift (unitLines.app d) (SSet.const t₀) ≫ emptyLines.map f ▷ K
    rw [lift_whiskerRight, comp_lift, SSet.comp_const, unitLines.naturality]

/-- The empty curves moved to the unit interval at one parameter. -/
abbrev emptyRetraction (t₀ : K _⦋0⦌) : emptyLines ⋙ tensorRight K ⟶ emptyLines ⋙ tensorRight K :=
  emptyFamilyPoint K ≫ pointSection t₀

variable {C B L : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  (ρ : model C ⟶ Functor.uncurry.obj B) {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌}
  (W : joinCurves ⋙ tensorRight K ⟶ onLevels shiftLevels ⋙ model C)
  {φ : forgetLast ⋙ curves ⟶ model C}
  (hh : W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
  (ht : W ≫ tailRestrict (model C) = Canon.mapSpace.proj joinCurves K ≫ rowTrack φ)
  {e : joinIndex ⋙ pointLines ⟶ onLevels shiftLevels ⋙ model C}
  (hW : Functor.whiskerLeft joinIndex (emptyFamilyIncl K) ≫ W =
    Functor.whiskerLeft joinIndex (emptyFamilyPoint K) ≫ e)
  {π₀ : forgetLast ⋙ pointLines ⟶ model C}
  (hφ : Functor.whiskerLeft forgetLast (Rotation.emptyPart (frameType 1 1)).ι ≫ φ =
    Functor.whiskerLeft forgetLast (toPointLines emptyLines) ≫ π₀)

include hh ht hW hφ in
/-- The cells with constant paths come from the point on empty curves. -/
theorem emptyRetraction_strictCells (t₀ : K _⦋0⦌) :
    Functor.whiskerLeft joinIndex (emptyRetraction t₀ ≫ emptyFamilyIncl K) ≫
        strictCells W hh ht =
      Functor.whiskerLeft joinIndex (emptyFamilyIncl K) ≫ strictCells W hh ht := by
  refine NatTrans.ext (funext fun d ↦ ?_)
  have hp : ∀ x, (emptyRetraction t₀).app x ≫ (emptyFamilyPoint K).app x =
      (emptyFamilyPoint K).app x := fun x ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have h₁ : (emptyRetraction t₀ ≫ emptyFamilyIncl K).app (joinIndex.obj d) ≫ W.app d =
      (emptyFamilyIncl K).app (joinIndex.obj d) ≫ W.app d := by
    have h := NatTrans.congr_app hW d
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Eq.trans ?_ h.symm))
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.app d) (hp _))
  have hr : (Rotation.emptyPart (frameType 1 1)).ι.app (joinIndex.obj d) ≫ (rowsAt φ).app d =
      (toPointLines emptyLines).app (joinIndex.obj d) ≫
        pointLines.map ((joinRight ≫ rowForget).app d) ≫
          π₀.app ((onLevels Codiagonal.rowLevels).obj d) ≫
            (cellsOfModel C Codiagonal.rowLevels).app d := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((Rotation.emptyPart (frameType 1 1)).ι.naturality _).symm).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine Eq.trans ?_ (congrArg (· ≫ π₀.app _ ≫ _)
      ((toPointLines emptyLines).naturality ((joinRight ≫ rowForget).app d)))
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (NatTrans.congr_app hφ _)).trans (Category.assoc _ _ _)))).trans ?_
    exact (Category.assoc _ _ _).symm
  have h₂ : (emptyRetraction t₀ ≫ emptyFamilyIncl K).app (joinIndex.obj d) ≫
        fst _ _ ≫ (rowsAt φ).app d =
      (emptyFamilyIncl K).app (joinIndex.obj d) ≫ fst _ _ ≫ (rowsAt φ).app d := by
    have hf : (emptyFamilyIncl K).app (joinIndex.obj d) ≫ fst _ _ =
        fst _ _ ≫ (Rotation.emptyPart (frameType 1 1)).ι.app (joinIndex.obj d) :=
      whiskerRight_fst _ _
    have hc : (emptyRetraction t₀).app (joinIndex.obj d) ≫
        fst _ _ ≫ (toPointLines emptyLines).app (joinIndex.obj d) =
      fst (emptyLines.obj (joinIndex.obj d)) K ≫ (toPointLines emptyLines).app (joinIndex.obj d) :=
      hp _
    rw [NatTrans.comp_app, Category.assoc, reassoc_of% hf, hr]
    exact (reassoc_of% hc) _
  refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans
    (Eq.trans ?_ (congrArg (_ ≫ ·) (Category.comp_id _)).symm)
  refine (hoPullback.comp_lift (NatTrans.congr_app (strictCells_spec W hh ht) d) _).trans
    (Eq.trans (hoPullback.lift_congr _ ?_ ?_)
      (hoPullback.comp_lift (NatTrans.congr_app (strictCells_spec W hh ht) d) _).symm)
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _))
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · have hf := NatTrans.congr_app (lift_fst (Canon.mapSpace.proj joinCurves K ≫ rowsAt φ)
        (pointFrom (joinCurves ⋙ tensorRight K) ≫
          (Functor.const (Local.Index 2)).map (SSet.const (modelUnit p)))) d
      rw [Category.assoc, Category.assoc]
      refine (congrArg (_ ≫ ·) hf).trans (Eq.trans ?_ (congrArg (_ ≫ ·) hf).symm)
      exact h₂
    · have hu := NatTrans.congr_app (lift_snd (Canon.mapSpace.proj joinCurves K ≫ rowsAt φ)
        (pointFrom (joinCurves ⋙ tensorRight K) ≫
          (Functor.const (Local.Index 2)).map (SSet.const (modelUnit p)))) d
      rw [Category.assoc, Category.assoc]
      refine (congrArg (_ ≫ ·) hu).trans (Eq.trans ?_ (congrArg (_ ≫ ·) hu).symm)
      rw [NatTrans.comp_app]
      refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
      refine congrArg (· ≫ _) ?_
      exact toUnit_unique _ _

/-- Transposes of cells which come from a retraction come from it. -/
theorem whiskerLeft_comp_joinTranspose {E F : Local.Index 1 ⥤ SSet.{0}}
    {T : Local.Index 2 ⥤ SSet.{0}} {C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {r : E ⟶ E} {i : E ⟶ F} {S : joinIndex ⋙ F ⟶ T}
    (h : Functor.whiskerLeft joinIndex (r ≫ i) ≫ S = Functor.whiskerLeft joinIndex i ≫ S)
    (v : T ⟶ model C') {Z : Local.Index 1 ⥤ SSet.{0}} (w : _ ⟶ Z) :
    r ≫ i ≫ joinTranspose (F := F) (S ≫ v) ≫ w = i ≫ joinTranspose (F := F) (S ≫ v) ≫ w := by
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc i, Codiagonal.comp_joinTranspose,
    Codiagonal.comp_joinTranspose, ← Category.assoc, h, Category.assoc]

include hW hφ in
/-- The strict values of the exact lifts come from the point on empty curves. -/
theorem emptyRetraction_strictHom_exactLifts (t₀ : K _⦋0⦌) :
    emptyRetraction t₀ ≫ emptyFamilyIncl K ≫
        strictHom (familyTheory (exactLifts ρ W hh ht ≫ hoFiber.ι _ _)) =
      emptyFamilyIncl K ≫ strictHom (familyTheory (exactLifts ρ W hh ht ≫ hoFiber.ι _ _)) := by
  rw [exactLifts_ι, strictTheories, pushUnder, familyOfHom_postcomp, Category.assoc,
    strictHom_familyOfHom]
  simpa only [Category.assoc] using whiskerLeft_comp_joinTranspose
    (emptyRetraction_strictCells W hh ht hW hφ t₀) (Canon.InjectiveReplacement.unit _)
    (toTotal _ ≫ Functor.uncurry.map (Codiagonal.map (decalageMap (pushModel ρ))) ≫
      Canon.InjectiveReplacement.unit _)

include hW hφ in
/-- **The value on empty curves.** Read in two directions the strict values of the exact lifts,
along a map of parameters, are one point on empty curves, whatever the parameter. -/
theorem exists_pointValue_exactLifts (t₀ : K _⦋0⦌)
    (f : Codiagonal.obj (decalage B) ⟶ rowCells L) {T : SSet.{0}} (l : T ⟶ K) :
    ∃ π : pointDiagram ⟶ model L,
      Functor.whiskerRight emptyCurves.ι (tensorRight T) ≫
          strictHom (familyTheory (l ≫ exactLifts ρ W hh ht ≫ hoFiber.ι _ _ ≫
            Colour.rowTheories f)) =
        Canon.mapSpace.proj _ T ≫ toPoint emptyCurves.toDiagram ≫ π := by
  let β : forgetLast ⋙ Functor.uncurry.obj (Codiagonal.obj (decalage B)) ⟶
      Functor.uncurry.obj L :=
    Functor.whiskerLeft forgetLast (Functor.uncurry.map f) ≫ Colour.rowDegeneracy L
  let S := strictHom (familyTheory (exactLifts ρ W hh ht ≫ hoFiber.ι _ _))
  let β' := Canon.InjectiveReplacement.reindex forgetLast _ ≫ Canon.InjectiveReplacement.map β
  have e : strictHom (F := (forgetLast ⋙ curves) ⋙ tensorRight K)
      (familyTheory (exactLifts ρ W hh ht ≫ hoFiber.ι _ _ ≫ Colour.rowTheories f)) =
      Functor.whiskerLeft forgetLast S ≫ β' := by
    rw [← Category.assoc]
    refine ((congrArg (fun t ↦ strictHom (F := (forgetLast ⋙ curves) ⋙ tensorRight K)
      (familyTheory t)) (Category.assoc _ _ _).symm).trans
        (strictHom_familyTheory_postcomp β _)).trans ?_
    exact (congrArg (· ≫ _) (strictHom_familyTheory_reindex forgetLast _)).trans
      (Category.assoc _ _ _)
  let V := emptyFamilyIncl K ≫ S
  have hV : V = emptyFamilyPoint K ≫ pointSection t₀ ≫ V := by
    rw [← Category.assoc]
    exact (emptyRetraction_strictHom_exactLifts ρ W hh ht hW hφ t₀).symm
  refine ⟨Functor.whiskerLeft forgetLast (pointSection t₀ ≫ V) ≫ β', ?_⟩
  rw [strictHom_familyTheory_comp, e]
  refine NatTrans.ext (funext fun d ↦ ?_)
  change emptyCurves.ι.app d ▷ T ≫ _ ◁ l ≫ S.app (forgetLast.obj d) ≫ β'.app d =
    fst _ _ ≫ (toPoint emptyCurves.toDiagram).app d ≫
      ((pointSection t₀).app _ ≫ V.app (forgetLast.obj d)) ≫ β'.app d
  rw [show emptyCurves.ι.app d = toEmptyLines.app d ≫
      (Rotation.emptyPart (frameType 1 1)).ι.app (forgetLast.obj d) from rfl, comp_whiskerRight,
    Category.assoc, ← whisker_exchange_assoc]
  refine (congrArg (fun v ↦ toEmptyLines.app d ▷ T ≫ _ ◁ l ≫ v)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ β'.app d)
      (NatTrans.congr_app hV (forgetLast.obj d))))).trans ?_
  refine (congrArg (fun v ↦ toEmptyLines.app d ▷ T ≫ _ ◁ l ≫ v) (Category.assoc _ _ _)).trans ?_
  simp only [← Category.assoc]
  refine congrArg (fun v ↦ (v ≫ _) ≫ _) ?_
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

omit hW hφ in
/-- The strict values, along a map of parameters, are the values at the curves read in two
directions. -/
theorem strictHom_exactLifts_rowTheories_comp (f : Codiagonal.obj (decalage B) ⟶ rowCells L)
    {T : SSet.{0}} (l : T ⟶ K) (d : Local.Index 2) (y : ((forgetLast ⋙ curves).obj d) _⦋0⦌) :
    lift (SSet.const y) (𝟙 T) ≫ (strictHom (F := (forgetLast ⋙ curves) ⋙ tensorRight T)
        (familyTheory (l ≫ exactLifts ρ W hh ht ≫ hoFiber.ι _ _ ≫ Colour.rowTheories f))).app d =
      l ≫ (exactLifts ρ W hh ht ≫ hoFiber.ι _ _ ≫ coherentNat.evalAt (forgetLast.obj d) y) ≫
        (Functor.uncurry.map f).app (forgetLast.obj d) ≫ (Colour.rowDegeneracy L).app d ≫
          (Canon.InjectiveReplacement.unit (Functor.uncurry.obj L)).app d := by
  rw [strictHom_familyTheory_comp, ← strictHom_exactLifts_rowTheories]
  change lift (SSet.const y) (𝟙 T) ≫ _ ◁ l ≫ _ = _
  rw [lift_whiskerLeft_assoc, Category.id_comp]
  refine Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _)
  rw [comp_lift, SSet.comp_const, Category.comp_id]

omit hW hφ in
/-- A point which is the value on empty curves is at an index the value at any empty curve. -/
theorem pointValue_eq (f : Codiagonal.obj (decalage B) ⟶ rowCells L) {T : SSet.{0}} (l : T ⟶ K)
    {π : pointDiagram ⟶ model L}
    (hπ : Functor.whiskerRight emptyCurves.ι (tensorRight T) ≫
        strictHom (familyTheory (l ≫ exactLifts ρ W hh ht ≫ hoFiber.ι _ _ ≫
          Colour.rowTheories f)) =
      Canon.mapSpace.proj _ T ≫ toPoint emptyCurves.toDiagram ≫ π)
    (d : Local.Index 2) (y : (emptyCurves.toDiagram.obj d) _⦋0⦌) :
    (SSet.const ((π.app d).app (op ⦋0⦌) pointVertex) : T ⟶ _) =
      l ≫ (exactLifts ρ W hh ht ≫ hoFiber.ι _ _ ≫ coherentNat.evalAt (forgetLast.obj d)
          ((emptyCurves.ι.app d).app (op ⦋0⦌) y)) ≫
        (Functor.uncurry.map f).app (forgetLast.obj d) ≫ (Colour.rowDegeneracy L).app d ≫
          (Canon.InjectiveReplacement.unit (Functor.uncurry.obj L)).app d := by
  rw [← strictHom_exactLifts_rowTheories_comp ρ W hh ht f l d]
  have h := congrArg (lift (SSet.const y) (𝟙 T) ≫ ·) (NatTrans.congr_app hπ d)
  refine Eq.trans ?_ (h.symm.trans ?_)
  · change _ = lift (SSet.const y) (𝟙 T) ≫ fst _ _ ≫ (toPoint emptyCurves.toDiagram).app d ≫
      π.app d
    rw [lift_fst_assoc, ← Category.assoc, SSet.const_comp]
    exact ((congrArg (· ≫ π.app d) (show SSet.const (((toPoint emptyCurves.toDiagram).app d).app
      (op ⦋0⦌) y) = SSet.const pointVertex from
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).trans
        (SSet.const_comp _ _)).symm
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      ((lift_whiskerRight _ _ _).trans (congrArg (lift · _) (SSet.const_comp _ _))))

end CircleValue

namespace LiftFamily

open CircleValue (emptyLines pointLines toPointLines emptyFamilyIncl emptyFamilyPoint joinCurves)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {u : (coherentNat (forgetLast ⋙ CircleValue.curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {G : Type} [Mul G] (LF : LiftFamily u p G)

/-- **The family comes from the point on empty curves.** -/
theorem exists_joinCells_point :
    ∃ e : joinIndex ⋙ pointLines ⟶ onLevels shiftLevels ⋙ model C,
      Functor.whiskerLeft joinIndex (emptyFamilyIncl _) ≫ LF.joinCells =
        Functor.whiskerLeft joinIndex (emptyFamilyPoint _) ≫ e := by
  obtain ⟨e, he⟩ := LF.collapsed_point
  let i := Functor.whiskerLeft joinIndex (Rotation.emptyPart (frameType 1 1)).ι
  let c := Functor.whiskerLeft joinIndex (toPointLines emptyLines)
  have h : i ≫ Functor.whiskerLeft joinIndex CircleValue.collapse ≫ LF.collapsed =
      (c ≫ e) ≫ constPower (onLevels shiftLevels ⋙ model C) _ := by
    rw [Category.assoc, ← he, ← Category.assoc, ← Category.assoc, ← Functor.whiskerLeft_comp,
      ← Functor.whiskerLeft_comp, Limits.pushout.condition]
  refine ⟨e, (Extension.whiskerRight_uncurryFamily (Y := onLevels shiftLevels ⋙ model C) i _).trans
    ((congrArg Extension.uncurryFamily h).trans
      ((Extension.uncurryFamily_constPower (c ≫ e)).trans ?_))⟩
  exact NatTrans.ext (funext fun d ↦ (Category.assoc _ _ _).symm)

end LiftFamily

end FusionFieldTheory
