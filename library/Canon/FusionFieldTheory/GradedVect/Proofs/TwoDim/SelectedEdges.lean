/-
The short edges of the selected corner as conjugates of labels.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.UnitPins
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedCorner
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.SelectedTopEdges
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.PartAdjoints
import Canon.FusionFieldTheory.Proofs.Caps.ConstantColour
import Canon.FusionFieldTheory.Proofs.Caps.CornerSquare

/-!
# The short edges of the selected corner

Let a theory of curves without colours have, in a target with duals, a value at the point with
adjoint elbows, and let a theory of bordisms without critical points restrict to it and be a point
on bordisms without points. Then the short edges of the top of the boundary of the cap, pinned
constantly at both outer ends, are adjoint. Where that value is sent to the object of a tensor
category `B`, the second is sent to a conjugate of the evaluation of `B` by equivalences of the
objects, and so the first to one of a left adjoint of the evaluation.

## Main results

* `FusionFieldTheory.TwoDim.exists_selectedAdjunction`: the short edges are adjoint.
* `FusionFieldTheory.TwoDim.exists_selectedEdges`: **the short edges as conjugates of labels.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge Canon.Bordism CobordismLow
  TensorCat
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open CobordismLow.Slices (directionSimplices forgetLast HasAdjointElbows baseDirection plainColour
  curveCell upperCell)
open CobordismGeneral.Values (planeCapBoundary)
open FusionFieldTheory.Extension (targetMap modelMap)
open FusionFieldTheory.Dualizable
open Canon (mapSpace)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.TwoDim

/-- 1-morphisms with edges in one component are conjugate by invertible 1-morphisms. -/
theorem exists_conj_of_π₀_pinnedι_eq {Y : SimplicialObject (SimplicialObject SSet.{0})}
    {hrows : ∀ a, IsSegalSpace (Y.obj a)}
    {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
    {a b a' b' : MarkedBicat (isMarked_pinned hrows hcols)} (f : a ⟶ b) (g : a' ⟶ b')
    (h : SSet.π₀.mk (mapPoint (pinnedι Y) f.edge) = SSet.π₀.mk (mapPoint (pinnedι Y) g.edge)) :
    ∃ (i : a ⟶ a') (j : b' ⟶ b), IsInvertible i ∧ IsInvertible j ∧
      Nonempty (f ≅ i ≫ g ≫ j) := by
  obtain ⟨i, j, hi, hj, ⟨e⟩⟩ := exists_conj_valueArr hrows hcols (mapPoint (pinnedι Y) g.edge)
    (x := startOf (mapPoint (pinnedι Y) g.edge)) (y := endOf (mapPoint (pinnedι Y) g.edge))
    rfl rfl f h
  obtain ⟨p, q, ⟨p', ⟨p₀⟩, ⟨p₁⟩⟩, ⟨q', ⟨q₀⟩, ⟨q₁⟩⟩, ⟨e'⟩⟩ :=
    exists_conj_valueArr hrows hcols (mapPoint (pinnedι Y) g.edge)
    (x := startOf (mapPoint (pinnedι Y) g.edge)) (y := endOf (mapPoint (pinnedι Y) g.edge))
    rfl rfl g rfl
  let V := valueArr hrows hcols (mapPoint (pinnedι Y) g.edge)
    (x := startOf (mapPoint (pinnedι Y) g.edge)) (y := endOf (mapPoint (pinnedι Y) g.edge)) rfl rfl
  let eV : V ≅ p' ≫ g ≫ q' := Iso.refl _ ≪⊗≫ Bicategory.whiskerRightIso p₁.symm V ≪⊗≫
    Bicategory.whiskerLeftIso ((p' ≫ p) ≫ V) q₀ ≪⊗≫
      Bicategory.whiskerLeftIso p' (Bicategory.whiskerRightIso e'.symm q') ≪⊗≫ Iso.refl _
  exact ⟨i ≫ p', q' ≫ j, hi.comp ⟨p, ⟨p₁.symm⟩, ⟨p₀.symm⟩⟩,
    IsInvertible.comp ⟨q, ⟨q₁.symm⟩, ⟨q₀.symm⟩⟩ hj,
    ⟨e ≪≫ Bicategory.whiskerLeftIso i (Bicategory.whiskerRightIso eV j) ≪⊗≫ Iso.refl _⟩⟩

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  {g : planeRegular.toDiagram ⟶ model C} {π : pointDiagram ⟶ model C}
  (hg₀ : emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ π)
  {v : forgetLast ⋙ CobordismLow.Opens.fieldBord (frameType 1 1) ⟶ model C}
  (hg : RotationSphere.regularFields ≫ g = RotationSphere.forgetColour ≫ v)
  (s : directionSimplices _⦋0⦌) (hC : IsSymmetricMonoidalComplete C)

include hg₀ hg in
/-- **The short edges of the top of the selected corner are adjoint**, with constant pins at both
outer ends. -/
theorem exists_selectedAdjunction (hd : HasDuals C)
    {x : levelPoint (labelCells (model C) 1) 0}
    (hx : HasAdjointElbows (Local.isSymmetricMonoidalComplete_curry_model hC) x)
    (hv : SSet.π₀.mk (curveCell (RotationSphere.forgetColour ≫ v)
      (((plainColour baseDirection).app _).app (op ⦋0⦌) DimensionOne.openPoint)) =
        SSet.π₀.mk x) :
    ∃ (L : levelPoint (pinned (diagramCells (model C))) 2)
      (a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel)
      (f₁ : a ⟶ b) (f₂ : b ⟶ a),
      mapPoint (pinnedι _) L = boundaryTop ((mapSpace.precomp (planeCapBoundary s)
        (model C)).app (op ⦋0⦌) (mapSpace.ofHom g)) ∧
      (∀ i : Fin 2, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L =
        pinPoint (pointCell π 0 0)) ∧
      a.mark = pointCell π 0 0 ∧
      f₁.edge = edgeOf (pinned (diagramCells (model C))) L 0 1 ∧
      f₂.edge = edgeOf (pinned (diagramCells (model C))) L 1 2 ∧
      Nonempty (f₁ ⊣ f₂) := by
  have hF := Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  let hZ := Local.isSymmetricMonoidalComplete_curry_model hC
  let h := isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
    (isSegalSpace_cells_column hZ (1 : ℕ))
  let B := (mapSpace.precomp (planeCapBoundary s) (model C)).app (op ⦋0⦌) (mapSpace.ofHom g)
  obtain ⟨y, hy, hyu⟩ := CobordismLow.Slices.exists_isUnitCorner_of_plainCircle hZ hF hx
    (RotationSphere.forgetColour ≫ v) baseDirection hv B
    (π₀_mk_planeCapBoundary_sides hg s baseDirection)
  let m := Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (boundaryTop B)
  obtain ⟨L, hL, hLv⟩ := exists_selectedTop hg₀ s (y := pinPoint m) (mapPoint_pinnedι_pinPoint m)
  have hLp : ∀ i : Fin 2, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L =
      pinPoint (pointCell π 0 0) := fun i ↦ by
    fin_cases i
    exacts [hLv 0, hLv 2]
  obtain ⟨hv₀, hv₁⟩ := IsPinned.levelMap_edge_vertex L (i := (0 : Fin 3)) (j := 1) (by decide)
  obtain ⟨hv₁', hv₂⟩ := IsPinned.levelMap_edge_vertex L (i := (1 : Fin 3)) (j := 2) (by decide)
  let a : MarkedBicat h := ⟨pointCell π 0 0⟩
  let b : MarkedBicat h := ⟨m⟩
  let f₁ : a ⟶ b := ⟨edgeOf (pinned (diagramCells (model C))) L 0 1,
    (congrArg (markOf _) (hv₀.trans (hLv 0))).trans (markOf_pinPoint _),
    (congrArg (markOf _) (hv₁.trans (hLv 1))).trans (markOf_pinPoint _)⟩
  let f₂ : b ⟶ a := ⟨edgeOf (pinned (diagramCells (model C))) L 1 2,
    (congrArg (markOf _) (hv₁'.trans (hLv 1))).trans (markOf_pinPoint _),
    (congrArg (markOf _) (hv₂.trans (hLv 2))).trans (markOf_pinPoint _)⟩
  let p := pinPoint (pointCell π 0 0)
  let P := Bridge.levelMap (SimplexCategory.σ (0 : Fin 1)) p
  obtain ⟨k, hk, -, hks, hkt⟩ := exists_cornerBox_pin y hy (L := L) (t := P)
    (c := fun _ ↦ idleColumn p) hL
    ((levelMap_mapPoint (pinnedι (diagramCells (model C))) _ p).symm.trans
      ((congrArg (Bridge.levelMap _) (mapPoint_pinnedι_pinPoint _)).trans
        ((levelMap_pointCell π).trans (cellValue_planeCapBoundary hg₀ s _
          fun hh ↦ absurd (hh 0) (by decide)).symm)))
    (fun i ↦ (rowAt_imageAt (pinnedι (diagramCells (model C))) _ p).symm.trans
      ((congrArg (rowAt _) (mapPoint_pinnedι_pinPoint _)).trans
        ((rowAt_pointCell π).trans (cellValue_planeCapBoundary hg₀ s _
          fun hh ↦ absurd (hh 0) (by fin_cases i <;> decide)).symm)))
    (fun i ↦ ((IsPinned.levelMap_levelMap (by decide +revert) p).trans
      (levelMap_const_self p)).trans (map_idleColumn p 0).symm)
    (fun i ↦ (hLp i).trans (map_idleColumn p 1).symm)
  let w : h.isPinned.Cell (edgeOf (pinned (diagramCells (model C))) P 0 1)
      (edgeOf (pinned (diagramCells (model C))) L 0 2) :=
    HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) k hks hkt
  let φ : h.isPinned.Cell (edgeOf (pinned (diagramCells (model C))) P 0 1) (idArr a).edge :=
    eqToHom (congrArg HoPoint.mk ((DimensionTwo.DualPart.edgeOf_self P).trans
      ((congrArg (Bridge.levelMap _) (levelMap_const_self p).symm).trans
        (levelMap_σ_vertex p 0)))) ≫
      unitCell (a := a) p 0 ((congrArg (markOf _) (levelMap_const_self p)).trans
        (markOf_pinPoint _))
  let i₀₁ : h.isPinned.Cell (edgeOf (pinned (diagramCells (model C))) L 0 1) f₁.edge := 𝟙 _
  let i₁₂ : h.isPinned.Cell (edgeOf (pinned (diagramCells (model C))) L 1 2) f₂.edge := 𝟙 _
  obtain ⟨adj, -⟩ := hyu.exists_adjunction hF (isAdjointable_model hC hd _)
    (L := L) (P := P) (k := k) (hL.trans (congrArg boundaryTop hy.symm)) hk (w := w)
    (HoPoint.arrow_edgeHom _ _ _) i₀₁ i₁₂ φ
  exact ⟨L, a, b, f₁, f₂, hL, hLp, rfl, rfl, rfl, ⟨adj⟩⟩

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) (hA : IsSymmetricMonoidalComplete A)
  (hA₂ : IsSymmetricMonoidalComplete (A ⋙ NUpleSimplicialSpace.truncation 2 1))
  {hN : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (A ⋙ NUpleSimplicialSpace.truncation 2 1)))}
  (F : C ⟶ A ⋙ NUpleSimplicialSpace.truncation 2 1)

include hg₀ hg hA in
/-- **The short edges as conjugates of labels.** When the value at the point has adjoint elbows
and is sent to the object of a tensor category `B`, the short edges of the top are adjoint and are
sent to conjugates of a left adjoint of the evaluation of `B` and of this evaluation. -/
theorem exists_selectedEdges (hd : HasDuals C) {x : levelPoint (labelCells (model C) 1) 0}
    (hx : HasAdjointElbows (Local.isSymmetricMonoidalComplete_curry_model hC) x)
    (hv : SSet.π₀.mk (curveCell (RotationSphere.forgetColour ≫ v)
      (((plainColour baseDirection).app _).app (op ⦋0⦌) DimensionOne.openPoint)) =
        SSet.π₀.mk x)
    {B E : FinTensorCat.{0, 0, 1} k} [IsSemisimple B.carrier] [IsSemisimple B.mop.carrier]
    (T : FinTensorCat.Product B B.mop E)
    (hxB : SSet.π₀.mk (mapPoint (Bridge.cellsMap 1 ((modelMap F).app oneLabel)) x) =
      SSet.π₀.mk (mapPoint (SeparablePart.toModelCells A)
        (Dualizable.objMark (A.obj (1 : ℕ)) (P.obj B)))) :
    ∃ (L : levelPoint (pinned (diagramCells (model C))) 2)
      (a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel)
      (f₁ : a ⟶ b) (f₂ : b ⟶ a)
      (e₀ : Bicategory.Equivalence ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC)
        hN (modelMap F) oneLabel).obj a)
          ((toModelReading hN (labelReading P hA₂)).pt (FinTensorCat.vect k)))
      (e₁ : Bicategory.Equivalence ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC)
        hN (modelMap F) oneLabel).obj b) ((toModelReading hN (labelReading P hA₂)).pt E))
      (c : FinBimodCat k (FinTensorCat.vect k) E),
      mapPoint (pinnedι _) L = boundaryTop ((mapSpace.precomp (planeCapBoundary s)
        (model C)).app (op ⦋0⦌) (mapSpace.ofHom g)) ∧
      (∀ i : Fin 2, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L =
        pinPoint (pointCell π 0 0)) ∧
      a.mark = pointCell π 0 0 ∧
      f₁.edge = edgeOf (pinned (diagramCells (model C))) L 0 1 ∧
      f₂.edge = edgeOf (pinned (diagramCells (model C))) L 1 2 ∧
      Nonempty (f₁ ⊣ f₂) ∧
      Nonempty ((toModelReading hN (labelReading P hA₂)).one c ⊣
        (toModelReading hN (labelReading P hA₂)).one T.evaluation) ∧
      Nonempty ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC)
          hN (modelMap F) oneLabel).map f₁ ≅
        (e₀.hom ≫ (toModelReading hN (labelReading P hA₂)).one c) ≫ e₁.inv) ∧
      Nonempty ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC)
          hN (modelMap F) oneLabel).map f₂ ≅
        e₁.hom ≫ (toModelReading hN (labelReading P hA₂)).one T.evaluation ≫ e₀.inv) := by
  obtain ⟨L, a, b, f₁, f₂, hL, hLp, ha, h₁, h₂, ⟨adj⟩⟩ :=
    exists_selectedAdjunction hg₀ hg s hC hd hx hv
  let Φ := targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN (modelMap F) oneLabel
  let R := toModelReading hN (labelReading P hA₂)
  let M := Bridge.cellsMap 1 ((modelMap F).app oneLabel)
  let φ := Canon.InjectiveReplacement.map (Functor.uncurry.map F)
  -- the second edge is in the component of the evaluation
  have hpoint : SSet.π₀.mk (curveCell (RotationSphere.forgetColour ≫ v ≫ φ)
      (((plainColour baseDirection).app _).app (op ⦋0⦌) DimensionOne.openPoint)) =
      SSet.π₀.mk (mapPoint (SeparablePart.toModelCells A)
        (Dualizable.objMark (A.obj (1 : ℕ)) (P.obj B))) := by
    refine Eq.trans ?_ hxB
    refine Eq.trans ?_ ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀
      ((M.app (op ⦋0⦌)).app (op ⦋0⦌))) hv).trans (SSet.mapπ₀_mk _ _)))
    rfl
  have he : SSet.π₀.mk (mapPoint (pinnedι _) (Φ.map f₂).edge) =
      SSet.π₀.mk (mapPoint (pinnedι _) (R.one T.evaluation).edge) := by
    have h₃ : mapPoint (pinnedι (diagramCells (model C))) f₂.edge =
        edgeOf (diagramCells (model C)) (boundaryTop ((mapSpace.precomp (planeCapBoundary s)
          (model C)).app (op ⦋0⦌) (mapSpace.ofHom g))) 1 2 := by
      rw [h₂, IsPinned.mapPoint_edgeOf, hL]
    have himg : mapPoint (pinnedι _) (Φ.map f₂).edge =
        mapPoint M (mapPoint (pinnedι (diagramCells (model C))) f₂.edge) :=
      by
      change mapPoint (pinnedι _) (mapPoint (pinnedMap M) f₂.edge) = _
      exact congrArg (fun t ↦ ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f₂.edge)
        (pinnedMap_comp_pinnedι M)
    refine (congrArg SSet.π₀.mk (himg.trans (congrArg (mapPoint M) h₃))).trans ?_
    refine ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀
      ((M.app (op ⦋1⦌)).app (op ⦋0⦌)))
        (π₀_mk_edgeOf_planeCapBoundary_right hg s baseDirection)).trans
          (SSet.mapπ₀_mk _ _))).trans ?_
    refine Eq.trans ?_ ((π₀_mk_upperCell P hA T (RotationSphere.forgetColour ≫ v ≫ φ)
      baseDirection hpoint).trans ?_)
    · rfl
    let Mt := Bridge.cellsMap 1
      ((Extension.toModel (A ⋙ NUpleSimplicialSpace.truncation 2 1)).app oneLabel)
    let Tc := (Dualizable.truncationCells (A.obj (1 : ℕ))).hom
    have hι : ∀ {Y Y' : SimplicialObject (SimplicialObject SSet.{0})} (ψ : Y ⟶ Y')
        (x : levelPoint (pinned Y) 1),
        mapPoint (pinnedι Y') (mapPoint (pinnedMap ψ) x) = mapPoint ψ (mapPoint (pinnedι Y) x) :=
      fun ψ x ↦ congrArg (fun t ↦ ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) x)
        (pinnedMap_comp_pinnedι ψ)
    refine congrArg SSet.π₀.mk (Eq.symm ?_)
    change mapPoint (pinnedι _) (mapPoint (pinnedMap Mt) (mapPoint (pinnedMap Tc)
      (oneArr P T.evaluation).edge)) = mapPoint Mt (mapPoint Tc _)
    rw [hι, hι]
  obtain ⟨i, j, ⟨i', ⟨i₀⟩, ⟨i₁⟩⟩, ⟨j', ⟨j₀⟩, ⟨j₁⟩⟩, ⟨j₂⟩⟩ :=
    exists_conj_of_π₀_pinnedι_eq (hrows := isSegalSpace_cells_row hN (1 : ℕ))
      (hcols := isSegalSpace_cells_column hN (1 : ℕ)) (Φ.map f₂) (R.one T.evaluation) he
  let e₁ := Bicategory.Equivalence.mkOfAdjointifyCounit i₀ i₁
  let e₀ := Bicategory.Equivalence.mkOfAdjointifyCounit j₁.symm j₀.symm
  let j₂' : Φ.map f₂ ≅ e₁.hom ≫ R.one T.evaluation ≫ e₀.inv := j₂
  -- the first edge, read
  let S := (e₀.inv ≫ Φ.map f₁) ≫ e₁.hom
  obtain ⟨c, ⟨ic⟩⟩ := exists_toModelReading_one_iso (labelReading P hA₂)
    (exists_labelReading_one_iso P hA₂) (A := FinTensorCat.vect k) (B := E) S
  obtain ⟨a₀⟩ := Bicategory.nonempty_adjunction_of_iso_id e₀.counit.symm e₀.unit.symm
  obtain ⟨a₁⟩ := Bicategory.nonempty_adjunction_of_iso_id e₁.unit e₁.counit
  let k₂ : e₁.inv ≫ (Φ.map f₂ ≫ e₀.hom) ≅ R.one T.evaluation :=
    Bicategory.whiskerLeftIso e₁.inv (Bicategory.whiskerRightIso j₂' e₀.hom) ≪⊗≫
      Bicategory.whiskerRightIso e₁.counit (R.one T.evaluation ≫ e₀.inv ≫ e₀.hom) ≪⊗≫
      Bicategory.whiskerLeftIso (R.one T.evaluation) e₀.counit ≪⊗≫ Iso.refl _
  let k₁ : Φ.map f₁ ≅ (e₀.hom ≫ R.one c) ≫ e₁.inv :=
    Iso.refl _ ≪⊗≫ Bicategory.whiskerRightIso e₀.unit (Φ.map f₁) ≪⊗≫
      Bicategory.whiskerLeftIso ((e₀.hom ≫ e₀.inv) ≫ Φ.map f₁) e₁.unit ≪⊗≫
      Bicategory.whiskerRightIso (Bicategory.whiskerLeftIso e₀.hom ic.symm) e₁.inv
  let adj₁ : (R.one c ⊣ e₁.inv ≫ (Φ.map f₂ ≫ e₀.hom)) :=
    Bicategory.Adjunction.ofIsoLeft ((a₀.comp (Φ.mapAdjunction adj)).comp a₁) ic.symm
  have hadj : Nonempty (R.one c ⊣ R.one T.evaluation) :=
    ⟨Bicategory.Adjunction.ofIsoRight adj₁ k₂⟩
  exact ⟨L, a, b, f₁, f₂, e₀, e₁, c, hL, hLp, ha, h₁, h₂, ⟨adj⟩, hadj, ⟨k₁⟩, ⟨j₂'⟩⟩

end FusionFieldTheory.TwoDim
