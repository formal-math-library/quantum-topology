/-
The value on a circle with the colours of a loop from that on the halves of a reference circle.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.LoopPoints
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.RecolouredCircle
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.ReferenceCircle
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.StillJoined
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.StillTransport

/-!
# Circles transported to coloured boundaries

Let cells on coloured curves whose rows forget the colours be joined, over still rows and on curves
with parameters, to cells whose rows forget the parameters.  The cells of the still cuts carry the
values on the halves of a constant circle from the second to the first and conjugate the cell of a
loop of parameters to that of the loop of colours.  So the value on the circle with these colours is
the pasting of the two halves with the move of one point between them.

The two ends of a circle are different cuts without points, so they get a boundary each.

## Main results

* `FusionFieldTheory.CircleValue.δ_middlePath_plainCurves`: the two points at a parameter.
* `FusionFieldTheory.CircleValue.conjugate_pasting`: pastings at conjugate 1-morphisms.
* `FusionFieldTheory.CircleValue.exists_rowValue_transportedCircle`: **transported circles.**
-/

open CategoryTheory Simplicial Opposite Canon.Bordism CobordismLow CobordismLow.Slices
open MonoidalCategory (tensorRight tensoringRight)
open HigherCat hiding cellIndex
open HigherCat.Bridge
open HigherBord (ExtSimplex)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (Index IsTarget model)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex joinRight lineIndex)
open FusionFieldTheory.Extension
open SimplexCategory (δ const)
open scoped unitInterval Bicategory

noncomputable section

namespace FusionFieldTheory.CircleValue

/-- The curve of the two middle points at a parameter. -/
theorem δ_middlePath_plainCurves {K : SSet.{0}} (s : K _⦋0⦌) :
    ((curves ⋙ tensorRight K).obj (lineIndex 2 ⦋0⦌)).δ 1
        (middlePath (plainCurves s) (ContinuousMap.const I PUnit.unit)) =
      ((((Extension.forgetColour ℝ).app (lineIndex 2 ⦋0⦌)).app (op ⦋0⦌) lineEndsVertex), s) :=
  (NatTrans.naturality_apply ((plainCurves s).app _) (δ (1 : Fin 2)).op _).symm.trans
    ((congrArg _ (δ_colourEdge _ _).1).trans ((plainCurves_app_zero s _).trans
      (Prod.ext (StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl) rfl)))

/-- A pasting of two halves with a move between them, read at conjugate 1-morphisms. -/
theorem conjugate_pasting {B : Type*} [Bicategory B] {e a b : B} {F₀ F₀' F₂ : e ⟶ a}
    {F F' : e ⟶ b} (wa : F₀ ≅ F₀') (wb : F ≅ F') (wc : F₀ ≅ F₂) {f : a ⟶ b} {g : b ⟶ a}
    {Vf : F₀ ≫ f ⟶ F} {Vg : F ≫ g ⟶ F₀} {M : F ⟶ F} {M' : F' ⟶ F'}
    (hM : wb.hom ≫ M' = M ≫ wb.hom) {θ : f ≫ g ⟶ 𝟙 a}
    (hθ : (α_ F₀ f g).inv ≫ (Vf ≫ M) ▷ g ≫ Vg = F₀ ◁ θ ≫ (ρ_ F₀).hom) {l : a ⟶ a}
    (i : l ⟶ f ≫ g) :
    F₀' ◁ i ≫ (α_ F₀' f g).inv ≫ ((wa.inv ▷ f ≫ Vf ≫ wb.hom) ≫ M') ▷ g ≫
        wb.inv ▷ g ≫ Vg ≫ wc.hom =
      F₀' ◁ (i ≫ θ) ≫ (ρ_ F₀').hom ≫ (wa.symm ≪≫ wc).hom := by
  rw [show (wa.inv ▷ f ≫ Vf ≫ wb.hom) ≫ M' = wa.inv ▷ f ≫ (Vf ≫ M) ≫ wb.hom by
    simp only [Category.assoc, hM]]
  rw [Bicategory.comp_whiskerRight, Bicategory.comp_whiskerRight]
  simp only [Category.assoc, Bicategory.hom_inv_whiskerRight_assoc, Iso.trans_hom, Iso.symm_hom]
  rw [← Bicategory.associator_inv_naturality_left_assoc, reassoc_of% hθ,
    ← Bicategory.whisker_exchange_assoc, Bicategory.rightUnitor_naturality_assoc,
    Bicategory.whiskerLeft_comp, Category.assoc]

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
  {K L : SSet.{0}} {Y : Type} [TopologicalSpace Y] {φ : forgetLast ⋙ curves ⟶ model C}
  {W : joinIndex ⋙ (curves ⋙ tensorRight K) ⟶ onLevels shiftLevels ⋙ model C}
  {W' : joinIndex ⋙ Opens.fieldBord (colouredFrameType Y) ⟶ onLevels shiftLevels ⋙ model C}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C))}
  {u₁ : levelPoint (pinned (labelCells (model C) 1)) 0}
  {u₂ : levelPoint (pinned (labelCells (model C) 2)) 0}

set_option maxHeartbeats 1000000 in
/-- **Transported circles.**  Let values on the halves of the constant circle at a parameter,
pasted with the move of one middle point along a loop of parameters, be those of a 2-morphism `θ`.
Then coloured boundaries joined to these over still rows have, on the circle with the colours of
the loop, the value of `θ` along a comparison of its row with the halves and the comparisons of
the boundaries at its two ends. -/
theorem exists_rowValue_transportedCircle (hC : IsTarget C)
    (hh' : W' ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (ht' : W' ≫ tailRestrict (model C) = Functor.whiskerRight joinRight _ ≫
      Functor.whiskerLeft forgetLast (Extension.forgetColour Y) ≫ φ)
    (k : L ⟶ extComplex Y) (l : L ⟶ K)
    (hj : IsJoinedStill p (Functor.whiskerLeft forgetLast (Canon.mapSpace.proj curves L) ≫ φ)
      (Functor.whiskerLeft joinIndex (colourCurves k) ≫ W')
      (Functor.whiskerLeft joinIndex
        (Functor.whiskerLeft curves ((tensoringRight SSet.{0}).map l)) ≫ W))
    (hu₁ : imageAt (pinnedι _) u₁ = headValue ((unitVertices C p).app
      (Index.mk 1 (cellIndex 0 0)) ≫ (model C).map (headCell 1 0 0)) 0)
    (hu₂ : imageAt (pinnedι _) u₂ = headValue ((unitVertices C p).app
      (Index.mk 2 (cellIndex 0 0)) ≫ (model C).map (headCell 2 0 0)) 0)
    (hfst : labelPin fstLabel u₂ = u₁) (hsnd : labelPin sndLabel u₂ = u₁)
    (hfold : labelPin gammaFold u₂ = u₁)
    (d : C(I, Y)) (hd : d 0 = d 1) {sL : L _⦋0⦌} {eL : L _⦋1⦌} (heL : ∀ j, L.δ j eL = sL)
    (hsk : k.app (op ⦋0⦌) sL =
      (ContinuousMap.const (ExtSimplex 0) (d 0) : C(ExtSimplex 0, Y)))
    (hek : ∀ t : I,
      (show C(ExtSimplex 1, Y) from k.app (op ⦋1⦌) eL) (ExtSimplex.edgePoint t) = d t)
    {xP : levelPoint (pinned (labelCells (model C) 2)) 0}
    (hxP : imageAt (pinnedι _) xP =
      (curveCells (Functor.whiskerLeft forgetLast (Canon.mapSpace.proj curves K) ≫ φ) 2 0 0).app
        (op ⦋0⦌) (((curves ⋙ tensorRight K).obj (lineIndex 2 ⦋0⦌)).δ 1
          (middlePath (plainCurves (l.app (op ⦋0⦌) sL)) (ContinuousMap.const I PUnit.unit))))
    {e₁ e₂ e b₁ b₂ b a : LabelBicat hM oneLabel} (t : TensorObj hM e₁ e₂ e)
    (t' : TensorObj hM b₁ b₂ b) {Fm : t.pair ⟶ t'.pair}
    (hFm : IsBoundary W u₂ (((curves ⋙ tensorRight K).obj (lineIndex 2 ⦋0⦌)).δ 1
      (middlePath (plainCurves (l.app (op ⦋0⦌) sL)) (ContinuousMap.const I PUnit.unit)))
      xP Fm.edge)
    {f : a ⟶ b} {g : b ⟶ a}
    (hf : mapPoint (pinnedι _) f.edge =
      (curveCells (Functor.whiskerLeft forgetLast (Canon.mapSpace.proj curves K) ≫ φ) 1 1 0).app
        (op ⦋0⦌) (cutsAt (δ (2 : Fin 3))
          (circleChain (plainCurves (l.app (op ⦋0⦌) sL))
            (ContinuousMap.const UnitCircle PUnit.unit))))
    (hg : mapPoint (pinnedι _) g.edge =
      (curveCells (Functor.whiskerLeft forgetLast (Canon.mapSpace.proj curves K) ≫ φ) 1 1 0).app
        (op ⦋0⦌) (cutsAt (δ (0 : Fin 3))
          (circleChain (plainCurves (l.app (op ⦋0⦌) sL))
            (ContinuousMap.const UnitCircle PUnit.unit))))
    (hfe : endOf f.edge = labelPin gammaFold xP) (hgs : startOf g.edge = labelPin gammaFold xP)
    {Fa : e ⟶ a} {Vf : Fa ≫ f ⟶ (labelHom hM gammaFold t.fold_eq t'.fold_eq).obj Fm}
    {Vg : (labelHom hM gammaFold t.fold_eq t'.fold_eq).obj Fm ≫ g ⟶ Fa}
    (hVf : IsRowValue W u₁ (cutsAt (δ (2 : Fin 3))
      (circleChain (plainCurves (l.app (op ⦋0⦌) sL))
        (ContinuousMap.const UnitCircle PUnit.unit))) Vf)
    (hVg : IsRowValue W u₁ (cutsAt (δ (0 : Fin 3))
      (circleChain (plainCurves (l.app (op ⦋0⦌) sL))
        (ContinuousMap.const UnitCircle PUnit.unit))) Vg)
    {w₁ : (labelHom hM fstLabel t.fst_eq t'.fst_eq).obj Fm ≅
      (labelHom hM fstLabel t.fst_eq t'.fst_eq).obj Fm}
    (hw₁ : IsBoundaryIso W u₁
      ((((curves.obj (lineIndex 1 ⦋0⦌)).σ 0
        (((Extension.forgetColour PUnit.{1}).app _).app (op ⦋0⦌) (middlePoint 0))),
          l.app (op ⦋1⦌) eL) : ((curves ⋙ tensorRight K).obj (lineIndex 1 ⦋0⦌)) _⦋1⦌)
      (((pinned (labelCells (model C) 1) _⦋0⦌) _⦋0⦌).σ 0 (labelPin fstLabel xP)) w₁)
    {θ : f ≫ g ⟶ 𝟙 a}
    (hθ : (α_ Fa f g).inv ≫ (Vf ≫ ((TensorObj.pairIso t t').app Fm).inv ≫
      (TensorObj.tensor t t').map (Prod.mkHom w₁.inv (𝟙 _)) ≫
        ((TensorObj.pairIso t t').app Fm).hom) ▷ g ≫ Vg = Fa ◁ θ ≫ (ρ_ Fa).hom) :
    ∃ (Fa' Fb' : e ⟶ a) (wa : Fa ≅ Fa') (wc : Fa ≅ Fb') (l' : a ⟶ a) (i : l' ≅ f ≫ g),
      mapPoint (pinnedι _) l'.edge =
        (curveCells (Functor.whiskerLeft forgetLast (Extension.forgetColour Y) ≫ φ) 1 1 0).app
          (op ⦋0⦌) (cutsAt (δ (1 : Fin 3)) (circleChain (𝟙 _) (loopColour d hd))) ∧
        startOf l'.edge = startOf f.edge ∧ endOf l'.edge = endOf g.edge ∧
        IsRowValue W' u₁ (cutsAt (δ (1 : Fin 3)) (circleChain (𝟙 _) (loopColour d hd)))
          (Fa' ◁ (i.hom ≫ θ) ≫ (ρ_ Fa').hom ≫ (wa.symm ≪≫ wc).hom) := by
  obtain ⟨H, h₀, h₁, hh, ht⟩ := hj.symm hC
  set φ' := Functor.whiskerLeft forgetLast (Extension.forgetColour Y) ≫ φ
  set φK := Functor.whiskerLeft forgetLast (Canon.mapSpace.proj curves K) ≫ φ
  set φL := Functor.whiskerLeft forgetLast (Canon.mapSpace.proj curves L) ≫ φ
  let A := Functor.whiskerLeft joinIndex
    (Functor.whiskerLeft curves ((tensoringRight SSet.{0}).map l)) ≫ W
  let i₀ := colourCurves k
  have hH : ∀ m, IsStrictBoundary (Functor.whiskerLeft forgetLast
      (Canon.mapSpace.proj (curves ⋙ tensorRight L) Δ[1]) ≫ φL) H m
      ((unitVertices C p).app (Index.mk m (cellIndex 0 0)) ≫ (model C).map (headCell m 0 0)) :=
    fun m ↦ isStrictBoundary_of_eq _ H _ hh ht m
  have hW' : ∀ m, IsStrictBoundary φ' W' m
      ((unitVertices C p).app (Index.mk m (cellIndex 0 0)) ≫ (model C).map (headCell m 0 0)) :=
    fun m ↦ isStrictBoundary_of_eq φ' W' _ hh' ht' m
  -- the three rows are one
  have hK : ∀ {m n : ℕ} (x : ((curves ⋙ tensorRight L).obj (lineIndex m ⦋n⦌)) _⦋0⦌),
      (curveCells φL m n 0).app (op ⦋0⦌) x = (curveCells φK m n 0).app (op ⦋0⦌)
        (imageCurve (Functor.whiskerLeft curves ((tensoringRight SSet.{0}).map l)) x) := by
    intro m n x
    simp only [φL, φK, curveCells_whiskerLeft]
    rfl
  have hY : ∀ {m n : ℕ} (x : ((curves ⋙ tensorRight L).obj (lineIndex m ⦋n⦌)) _⦋0⦌),
      (curveCells φ' m n 0).app (op ⦋0⦌) (imageCurve i₀ x) =
        (curveCells φL m n 0).app (op ⦋0⦌) x := by
    intro m n x
    have e : Functor.whiskerLeft forgetLast i₀ ≫ φ' = φL := by
      rw [← Category.assoc, ← Functor.whiskerLeft_comp, colourCurves_forgetColour]
    rw [← e, curveCells_whiskerLeft i₀]
    rfl
  -- the circle and the two points at the parameter
  set γ₀ := ContinuousMap.const I PUnit.unit.{1}
  set cL := circleChain (plainCurves sL) (ContinuousMap.const UnitCircle PUnit.unit)
  set zL := ((curves ⋙ tensorRight L).obj (lineIndex 2 ⦋0⦌)).δ 1 (middlePath (plainCurves sL) γ₀)
  have hzL := δ_middlePath_plainCurves sL
  have hcK : imageCurve (Functor.whiskerLeft curves ((tensoringRight SSet.{0}).map l)) cL =
      circleChain (plainCurves (l.app (op ⦋0⦌) sL))
        (ContinuousMap.const UnitCircle PUnit.unit) :=
    (congrArg (imageCurve _) (plainCurves_app_zero sL _)).trans (plainCurves_app_zero _ _).symm
  have hzK : imageCurve (Functor.whiskerLeft curves ((tensoringRight SSet.{0}).map l)) zL =
      ((curves ⋙ tensorRight K).obj (lineIndex 2 ⦋0⦌)).δ 1
        (middlePath (plainCurves (l.app (op ⦋0⦌) sL)) γ₀) :=
    (congrArg (imageCurve _) hzL).trans (δ_middlePath_plainCurves _).symm
  have hcY : imageCurve i₀ cL = circleChain (𝟙 _) (ContinuousMap.const UnitCircle (d 0)) :=
    (congrArg (imageCurve _) (plainCurves_app_zero sL _)).trans (colourCurves_circle k hsk _)
  have hzY : imageCurve i₀ zL = ((Opens.fieldBord (colouredFrameType Y)).obj
      (lineIndex 2 ⦋0⦌)).δ 1 (middlePath (𝟙 _) d) :=
    (congrArg (imageCurve _) hzL).trans (colourCurves_lineEnds k hsk rfl)
  have hmid : cutsAt (const ⦋0⦌ ⦋2⦌ 1) cL = labelCut gammaFold zL :=
    cutsAt_circleChain_middle (plainCurves sL) γ₀
  have hm₂ : cutsAt (const ⦋0⦌ ⦋1⦌ 1) (cutsAt (δ (2 : Fin 3)) cL) = labelCut gammaFold zL :=
    ((cutsAt_cutsAt _ _ cL).trans (congrArg (cutsAt · cL) (by decide))).trans hmid
  have hm₀ : cutsAt (const ⦋0⦌ ⦋1⦌ 0) (cutsAt (δ (0 : Fin 3)) cL) = labelCut gammaFold zL :=
    ((cutsAt_cutsAt _ _ cL).trans (congrArg (cutsAt · cL) (by decide))).trans hmid
  -- the data on the curves with parameters
  have hf' : mapPoint (pinnedι _) f.edge =
      (curveCells φL 1 1 0).app (op ⦋0⦌) (cutsAt (δ (2 : Fin 3)) cL) := by
    rw [hK, ← cutsAt_imageCurve, hcK]
    exact hf
  have hg' : mapPoint (pinnedι _) g.edge =
      (curveCells φL 1 1 0).app (op ⦋0⦌) (cutsAt (δ (0 : Fin 3)) cL) := by
    rw [hK, ← cutsAt_imageCurve, hcK]
    exact hg
  have hx : imageAt (pinnedι _) xP = (curveCells φL 2 0 0).app (op ⦋0⦌) zL := by
    rw [hK, hzK]
    exact hxP
  have hFmA : IsBoundary A u₂ zL xP Fm.edge :=
    (isBoundary_whiskerLeft_iff _ W).2 (by rw [hzK]; exact hFm)
  have hVfA : IsRowValue A u₁ (cutsAt (δ (2 : Fin 3)) cL) Vf :=
    (isRowValue_whiskerLeft_iff _ W).2 (by rw [← cutsAt_imageCurve, hcK]; exact hVf)
  have hVgA : IsRowValue A u₁ (cutsAt (δ (0 : Fin 3)) cL) Vg :=
    (isRowValue_whiskerLeft_iff _ W).2 (by rw [← cutsAt_imageCurve, hcK]; exact hVg)
  have hmark : ∀ {n : ℕ} {e' a' : LabelBicat hM n}
      {u x : levelPoint (pinned (labelCells (model C) n)) 0}
      {κ : ((curves ⋙ tensorRight L).obj (lineIndex n ⦋0⦌)) _⦋0⦌} {E : e' ⟶ a'},
      IsBoundary A u κ x E.edge → markOf (pinnedMark _) u = e'.mark := by
    intro n e' a' u x κ E h
    have he : startOf E.edge = u := (congrArg (levelMap · E.edge) (by decide)).trans
      ((h.column 0).trans (degenerateColumn_zero _))
    exact he ▸ E.start_eq
  -- the cells of the still cuts
  obtain ⟨Fm', wm, hFmB, hwm⟩ := exists_stillTransport (hH 2) hu₂ h₀ h₁ (hmark hFmA) hx hFmA
  obtain ⟨Fa', wa, hFaB, hwa⟩ := exists_stillTransport (hH 1) hu₁ h₀ h₁
    (hmark hVfA.isBoundary.1) (imageAt_ends_of_row hf').1 hVfA.isBoundary.1
  obtain ⟨Fb', wc, hFbB, hwc⟩ := exists_stillTransport (hH 1) hu₁ h₀ h₁
    (hmark hVgA.isBoundary.2) (imageAt_ends_of_row hg').2 hVgA.isBoundary.2
  have hwb := hwm.map_label_cylinderPath gammaFold hfold t.fold_eq t'.fold_eq
  have hFmid := hFmB.map_labelHom gammaFold hfold t.fold_eq t'.fold_eq
  have hVfB := hVfA.stillTransport (hH 1) hu₁ h₀ h₁ hf' hwa (by rw [hm₂, hfe]; exact hwb) hFaB
    (by rw [hm₂, hfe]; exact hFmid)
  have hVgB := hVgA.stillTransport (hH 1) hu₁ h₀ h₁ hg' (by rw [hm₀, hgs]; exact hwb) hwc
    (by rw [hm₀, hgs]; exact hFmid) hFbB
  -- the recoloured circle
  have hφ : Functor.whiskerLeft forgetLast (𝟙 (Opens.fieldBord (colouredFrameType Y))) ≫ φ' =
      Functor.whiskerLeft forgetLast (recolour (ContinuousMap.const Y PUnit.unit)) ≫
        Functor.whiskerLeft forgetLast (Extension.forgetColour PUnit.{1}) ≫ φ := by
    have e : Extension.forgetColour Y =
        recolour (ContinuousMap.const Y PUnit.unit) ≫ Extension.forgetColour PUnit.{1} := by
      ext d L z
      exact StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl
    refine NatTrans.ext (funext fun c ↦ (Category.id_comp _).trans ?_)
    exact (congrArg (fun r ↦ NatTrans.app r (forgetLast.obj c) ≫ φ.app c) e).trans
      (Category.assoc _ _ _)
  obtain ⟨w, l', i, Vl, hw, hl', hl's, hl'e, hVl, rfl⟩ :=
    exists_rowValue_recolouredCircle_of_forget (W := W') (φ := φ') (𝟙 _) d hd hφ (hW' 1) (hW' 2)
      hu₁ hu₂ hfst hsnd hfold (by rw [← hzY, hY]; exact hx) t t' (Fm := Fm')
      (by rw [← hzY]; exact (isBoundary_whiskerLeft_iff _ W').1 hFmB)
      (by rw [← hcY, cutsAt_imageCurve, hY]; exact hf')
      (by rw [← hcY, cutsAt_imageCurve, hY]; exact hg') hfe hgs
      (by rw [← hcY, cutsAt_imageCurve]; exact (isRowValue_whiskerLeft_iff _ W').1 hVfB)
      (by rw [← hcY, cutsAt_imageCurve]; exact (isRowValue_whiskerLeft_iff _ W').1 hVgB)
  -- the cells of the loop at the first point are conjugate
  let m₀ := ((Extension.forgetColour PUnit.{1}).app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) (middlePoint 0)
  let ℓ : ((curves ⋙ tensorRight L).obj (lineIndex 1 ⦋0⦌)) _⦋1⦌ :=
    ((curves.obj (lineIndex 1 ⦋0⦌)).σ 0 m₀, eL)
  have hz₁ : labelCut fstLabel zL = (m₀, sL) := by
    refine (congrArg (labelCut fstLabel) hzL).trans (Prod.ext ?_ rfl)
    exact (labelCut_app (Extension.forgetColour ℝ) fstLabel _).trans
      (StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl)
  have hℓ : ∀ j : Fin 2,
      ((curves ⋙ tensorRight L).obj (lineIndex 1 ⦋0⦌)).δ j ℓ = labelCut fstLabel zL := fun j ↦ by
    refine (Prod.ext ?_ (heL j)).trans hz₁.symm
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    exacts [SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) m₀,
      SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) m₀]
  have hy : imageAt (pinnedι _) (stillPin (labelPin fstLabel xP)) =
      (curveCells φL 1 0 0).app (op ⦋1⦌) ℓ := by
    refine (SSet.σ_naturality_apply _ 0 _).trans ((congrArg _
      ((imageAt_labelPin_eq fstLabel hx).trans (congrArg _ hz₁))).trans ?_)
    simp only [φL, curveCells_whiskerLeft]
    exact (SSet.σ_naturality_apply (curveCells φ 1 0 0) 0 m₀).symm
  have hnat := IsBoundaryIso.stillTransport_natural (hH 1) hu₁ h₀ h₁ hy
    (by rw [hℓ, δ_stillPin]; exact hFmA.map_labelHom fstLabel hfst t.fst_eq t'.fst_eq)
    (by rw [hℓ, δ_stillPin]; exact hFmB.map_labelHom fstLabel hfst t.fst_eq t'.fst_eq)
    ((isBoundaryIso_whiskerLeft_iff _).2 hw₁)
    ((isBoundaryIso_whiskerLeft_iff _).2
      (by rw [show imageCurve i₀ ℓ = _ from colourCurves_pointLoop k hek]; exact hw))
    (by rw [hℓ, δ_stillPin]; exact hwm.map_label_cylinderPath fstLabel hfst t.fst_eq t'.fst_eq)
    (by rw [hℓ, δ_stillPin]; exact hwm.map_label_cylinderPath fstLabel hfst t.fst_eq t'.fst_eq)
  set wb := (labelHom hM gammaFold t.fold_eq t'.fold_eq).mapIso wm
  set wf := (labelHom hM fstLabel t.fst_eq t'.fst_eq).mapIso wm
  set ws := (labelHom hM sndLabel t.snd_eq t'.snd_eq).mapIso wm
  have hinv : wf.hom ≫ w.inv = w₁.inv ≫ wf.hom := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact congrArg Iso.hom hnat
  have hΦ : wb.hom ≫ ((TensorObj.pairIso t t').app Fm').inv ≫
      (TensorObj.tensor t t').map (Prod.mkHom w.inv (𝟙 _)) ≫
        ((TensorObj.pairIso t t').app Fm').hom =
      ((TensorObj.pairIso t t').app Fm).inv ≫
        (TensorObj.tensor t t').map (Prod.mkHom w₁.inv (𝟙 _)) ≫
          ((TensorObj.pairIso t t').app Fm).hom ≫ wb.hom := by
    have n₁ : wb.hom ≫ ((TensorObj.pairIso t t').app Fm').inv =
        ((TensorObj.pairIso t t').app Fm).inv ≫
          (TensorObj.tensor t t').map (Prod.mkHom wf.hom ws.hom) :=
      (TensorObj.pairIso t t').inv.naturality wm.hom
    have n₂ : (TensorObj.tensor t t').map (Prod.mkHom wf.hom ws.hom) ≫
          ((TensorObj.pairIso t t').app Fm').hom =
        ((TensorObj.pairIso t t').app Fm).hom ≫ wb.hom :=
      (TensorObj.pairIso t t').hom.naturality wm.hom
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) n₁)).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine Eq.trans ?_ (congrArg (_ ≫ ·) n₂)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)).trans (Category.assoc _ _ _)
    refine (Functor.map_comp _ _ _).symm.trans (Eq.trans (congrArg _ ?_) (Functor.map_comp _ _ _))
    exact Prod.ext hinv ((Category.comp_id _).trans (Category.id_comp _).symm)
  refine ⟨Fa', Fb', wa, wc, l', i, hl', hl's, hl'e, ?_⟩
  convert hVl using 1
  exact (conjugate_pasting wa wb wc (hΦ.trans
    ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
      (Category.assoc _ _ _).symm)) hθ i.hom).symm

end FusionFieldTheory.CircleValue

end
