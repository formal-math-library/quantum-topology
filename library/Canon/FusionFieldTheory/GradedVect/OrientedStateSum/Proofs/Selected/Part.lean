/-
The selected point with its data at a part of the target, and the fixed point which it selects.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.FixedPoint
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Selected.Point

/-!
# The selected fixed point at a part

At a part of the target with duals whose object carries the regular boundary, some theory of
curves with the value of the object has a plane theory with a selected cap whose loop of one turn
is null and a fixed point of the rotations of space at the object which restricts on the plane, as
a fixed point, to the fixed theory of that cap. This keeps what
`FusionFieldTheory.hasRotationFixedPoint_of_part` forgets.

## Main results

* `FusionFieldTheory.exists_selectedFixedPoint_of_part`: **the selected fixed point with its cap.**
-/

open CategoryTheory Simplicial Opposite HigherBord Canon.Bordism CobordismLow TensorCat
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge (pinned pinnedι mapPoint levelPoint)
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Values (planeCapBoundary planeVertex)
open FusionFieldTheory.Dualizable (labelReading TCReading)
open FusionFieldTheory.RotationSphere FusionFieldTheory.TwoDim FusionFieldTheory.Powers
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

variable {k : Type} [Field k] [CharZero k] {G : Type} [Group G] [Finite G]

set_option backward.isDefEq.respectTransparency false in
/-- **The selected fixed point at a part.** A part with duals whose object carries the regular
boundary has a theory of curves, a selected point over it with the data which select its cap, and
the fixed point of the rotations of space selected by that cap. -/
theorem exists_selectedFixedPoint_of_part (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)
    (hA : IsSymmetricMonoidalComplete A)
    (P : TCPresentation k A) (ω : groupCohomology.mulCocycles₃ G kˣ)
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ι : D ⟶ A) (d : (D.obj (1 : ℕ)).Obj)
    (hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1))
    {F₀ : Set (Dualizable.EdgeClasses A)} (hF₀ : F₀ ⊆ Dualizable.separableEdges P)
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
      ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
        Dualizable.HasEdgesIn F₀ m K z)
    (harr : ∀ a, ContainsArrows ((Bridge.cellsMap 1
      ((Functor.whiskerRight ι (truncation 2 1)).app oneLabel)).app a))
    (hD : IsSymmetricMonoidalComplete D) (hd : HasDuals D)
    (hdx : SSet.π₀.mk (((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) d) =
      SSet.π₀.mk (P.obj (VecG.finTensorCat k ω)))
    (hreg₀ : ∀ (hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1))
        (p : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj
          (op Codiagonal.pointIndex)) _⦋0⦌),
        ∃ (f : Codiagonal.unitLabel p hC oneLabel ⟶
            ⟨mapPoint (Dualizable.truncationCells (D.obj (1 : ℕ))).hom
              (Dualizable.objMark (D.obj (1 : ℕ)) d)⟩)
          (i : (Extension.targetMap hC hA₂ (Functor.whiskerRight ι
              (truncation 2 1)) oneLabel).obj
            (Codiagonal.unitLabel p hC oneLabel) ⟶
              (labelReading P hA₂).pt (FinTensorCat.vect k))
          (j : (labelReading P hA₂).pt (VecG.finTensorCat k ω) ⟶
            (Extension.targetMap hC hA₂ (Functor.whiskerRight ι
              (truncation 2 1)) oneLabel).obj
              ⟨mapPoint (Dualizable.truncationCells (D.obj (1 : ℕ))).hom
                (Dualizable.objMark (D.obj (1 : ℕ)) d)⟩),
          IsInvertible i ∧ IsInvertible j ∧ Nonempty ((Extension.targetMap hC hA₂
              (Functor.whiskerRight ι (truncation 2 1)) oneLabel).map f ≅
            i ≫ (labelReading P hA₂).one (vectRegular (VecG.finTensorCat k ω)) ≫ j))
    (helb : ∀ {x : levelPoint (labelCells (model (D ⋙ truncation 2 1)) 1) 0},
        SSet.π₀.mk x = SSet.π₀.mk (mapPoint (SeparablePart.toModelCells D)
          (Dualizable.objMark (D.obj (1 : ℕ)) d)) →
          CobordismLow.Slices.HasAdjointElbows
            (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC) x) :
    ∃ (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
          (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌)
      (g : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1))
      (π : pointDiagram ⟶ model (D ⋙ truncation 2 1))
      (pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌)
      (E : FinTensorCat.{0, 0, 1} k)
      (T : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
      (c : FinBimodCat k (FinTensorCat.vect k) E)
      (L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2)
      (a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel)
      (f₁ : a ⟶ b) (f₂ : b ⟶ a)
      (h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1)
      (h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2)
      (S : SelectedPointData P
        (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation (m := 2) hA)
        (hN := CobordismLow.Local.isSymmetricMonoidalComplete_curry_model
          (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation (m := 2) hA))
        hC hD (ι := ι) u g π ω T pp L h₁ h₂ c),
      (emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ π ∧
        planeInclusion ≫ g =
          Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u ∧
        emptyPlane.ι ≫ g = toPoint emptyPlane.toDiagram ≫ π ∧
        regularFields ≫ g = forgetColour ≫ strictHom u ∧
        mapPoint (pinnedι _) L = boundaryTop ((mapSpace.precomp (planeCapBoundary planeVertex)
          (model (D ⋙ truncation 2 1))).app (op ⦋0⦌) (mapSpace.ofHom g)) ∧
        (∀ i : Fin 2, Bridge.levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L =
          pinPoint (pointCell π 0 0)) ∧
        a.mark = pointCell π 0 0 ∧
        SSet.π₀.mk ((evalBase (D ⋙ truncation 2 1)).app (op ⦋0⦌)
            ((constantColour _).app (op ⦋0⦌) ((smoothTheory _).app (op ⦋0⦌) u))) =
          SSet.π₀.mk (((D.obj (1 : ℕ)).map
            (toZero ((appendZeroFunctor 2 1).obj (zeroIndex 2))).op).app (op ⦋0⦌) d)) ∧
      Nonempty (SelectedFixedPoint ι u π S.plane S.plane_restrict
        (P.obj (VecG.finTensorCat k ω))) := by
  have hCd : HasDuals (D ⋙ truncation 2 1) :=
    CobordismGeneral.Slices.hasDuals_truncation one_le_two hd
  have hA₂ := CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation (m := 2) hA
  have hN := CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hA₂
  have hF : ∀ n K, IsComponentInclusion
      (((Functor.whiskerRight ι (truncation 2 1)).app n).app K) :=
    fun n K => (hι _ _).1
  obtain ⟨u₀, hu₀⟩ := exists_curveTheory_value hC hCd
    (((D.obj (1 : ℕ)).map (toZero ((appendZeroFunctor 2 1).obj (zeroIndex 2))).op).app (op ⦋0⦌) d)
  obtain ⟨u, p, hp, hu₁⟩ := TwoDim.exists_constantTheory_on_empty hC u₀
  have hu := congrArg (SSet.mapπ₀ (smoothTheory _ ≫ constantColour _ ≫ evalBase _)) hu₁
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hu
  replace hu := hu.trans hu₀
  have : TensorCat.IsSemisimple (VecG.finTensorCat k ω).carrier :=
    (VecG.isFusion (k := k) (ω := ω)).toIsMultifusion.toIsSemisimple
  have : TensorCat.IsSemisimple (VecG.finTensorCat k ω).mop.carrier :=
    (VecG.finTensorCat k ω).isSemisimple_mop
  obtain ⟨E, ⟨T⟩⟩ := FinTensorCat.exists_product_of_isSemisimple (VecG.finTensorCat k ω)
    (VecG.finTensorCat k ω).mop
  obtain ⟨g, π, L, a, b, f₁, f₂, e₀, e₁, c, hπu, hgπ, hcut, hreg, hL, hLp, ha, h₁, h₂, -,
      ⟨adj₀⟩, ⟨j₀⟩, -⟩ :=
    exists_selectedInputs P hA hA₂ hN ι hC hCd helb T hdx hp hu planeVertex
  let pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj
      (op Codiagonal.pointIndex)) _⦋0⦌ :=
    ((((D ⋙ truncation 2 1).map (HigherCat.gammaToZero 1)).app
      (op Codiagonal.pointIndex))).app (op ⦋0⦌)
      (((D.obj (1 : ℕ)).map (toZero ((appendZeroFunctor 2 1).obj Codiagonal.pointIndex)).op).app
        (op ⦋0⦌) d)
  obtain ⟨fl, il, jl, hil, hjl, ⟨efl⟩⟩ := hreg₀ hA₂ pp
  obtain ⟨S⟩ :=
    exists_selectedPointData hA P hA₂ hC hCd hD hF₀ hι hF harr hπu hgπ hcut hreg ω T
      (helb rfl) (π₀_mk_modelMap_objMark ι hdx rfl) pp fl hil hjl (π₀_mk_rowObject_objMark hu)
      ⟨efl⟩
      hL hLp ha h₁ h₂ adj₀ e₀ e₁ j₀
  refine ⟨u, g, π, pp, E, T, c, L, a, b, f₁, f₂, h₁, h₂, S,
    ⟨hπu, hcut, hgπ, hreg, hL, hLp, ha, hu⟩, ?_⟩
  exact nonempty_selectedFixedPoint_of_cap P ι hA (fun m K ↦ (hι m K).1) hD hd hπu hcut hgπ
    S.plane_regular d hdx hu S.plane_restrict S.plane_cap S.square_image S.sides S.nullTurn

end FusionFieldTheory
