/-
Idle squares as oriented members and the curves of their sides.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.ArcArrows
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.RowMembers
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SideMembers
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.PositiveRegular

/-!
# Idle squares as members

An idle square at the positive sign is an oriented square. The curves of its sides over one level
are the cuts of its faces: on top its closed arc, at the bottom and on the two columns curves
without points, which go to one point where such curves go to a point. The corner of the first
births in the straight direction is the square of the cap in this sense.

## Main definitions

* `FusionFieldTheory.Extension.idleMember`: idle squares at the positive sign.

## Main results

* `FusionFieldTheory.Extension.idleMember_column_mem`: the columns have no point.
* `FusionFieldTheory.Extension.idleMember_side`: the curves of the sides are the cuts.
* `FusionFieldTheory.Extension.idleMember_outer`: bottom and columns go to the point.
* `FusionFieldTheory.Extension.minimumMember_eq_idleMember`: **the minimum is the cap.**
-/

open CategoryTheory Simplicial Opposite HigherBord Canon.Bordism CobordismLow
open HigherCat hiding cellIndex
open CobordismLow.DimensionTwo.DualPart (cellIndex squareFace)
open CobordismLow.Local (unitIndex face boundary)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open CobordismGeneral.Values (planeVertex cubeCell)
open FusionFieldTheory.Codiagonal (lineIndex)
open FusionFieldTheory.CircleValue (cellMap rowBack curves pointLines emptyLines toPointLines
  arcCurve)
open FusionFieldTheory.RotationSphere (discIndex)
open FusionFieldTheory.TwoDim

noncomputable section

namespace FusionFieldTheory.Extension

attribute [local instance] CobordismGeneral.Values.isIso_planeFrames
attribute [local instance] isIso_planeInclusion_cellIndex

/-- **Idle squares at the positive sign**, as oriented members. -/
def idleMember : (idleSquares : SSet.{0}) ⟶
    (fieldBord (structureClassType 2 (Signs 2))).obj (Local.Index.mk 1 (cellIndex 1 1)) :=
  idleSquares.ι ≫ (fieldBord (frameType 2 2)).map (squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)) ≫
    (frameAt (QuotientGroup.mk 1 : Signs 2)).app _

/-- Over one level the curves of framed bordisms at the positive sign are their cuts. -/
theorem frameAt_rowCurves (a : ℕ) :
    planeRegular.ι.app (Local.Index.mk 1 (cellIndex a 0)) ≫
        (frameAt (QuotientGroup.mk 1 : Signs 2)).app _ ≫ rowCurves 1 a =
      levelCut a ≫ curves.map (rowBack 1 a) := by
  let d := Local.Index.mk 1 (cellIndex a 0)
  let ε := CobordismLow.Slices.appendLastAdjunction.counit.app d
  have : IsIso ε := isIso_counit_cell 1 a
  let t := inv CobordismGeneral.Values.planeFrames ≫ positiveFrames
  have hreg : planeRegular.ι.app d ≫ (frameAt (QuotientGroup.mk 1 : Signs 2)).app d ≫
      regularRow 1 a = t.app d := by
    refine (cancel_mono (orientedRegular.ι.app d)).1 ?_
    rw [Category.assoc, Category.assoc, regularRow_ι, Category.comp_id, ← NatTrans.comp_app,
      ← NatTrans.comp_app, ← inv_planeFrames_positiveFrames, Category.assoc]
  have hl : inv (lineCell 1 a 0) = rowBack 1 a :=
    IsIso.inv_eq_of_inv_hom_id (CircleValue.rowBack_rowLine 1 a)
  rw [rowCurves, ← Category.assoc ((frameAt _).app d), ← Category.assoc, hreg, levelCurves, hl,
    ← Category.assoc, levelCut, planeCut]
  refine (congrArg (· ≫ _) (t.naturality (inv ε)).symm).trans ?_
  rw [Category.assoc, Category.assoc]
  refine congrArg₂ (· ≫ ·) (Functor.map_inv planeRegular.toDiagram ε) ?_
  rw [← Category.assoc]
  exact congrArg (fun s ↦ NatTrans.app s (forgetLast.obj d) ≫ curves.map (rowBack 1 a))
    orientPlane_orientedSlice

/-- The faces of an idle square as a member are those of the square at the positive sign. -/
theorem idleMember_face {a b : ℕ} (α : ⦋a⦌ ⟶ ⦋1⦌) (β : ⦋b⦌ ⟶ ⦋1⦌) :
    idleMember ≫ (fieldBord (structureClassType 2 (Signs 2))).map (cellMap 1 α β) =
      idleSquares.ι ≫ (fieldBord (frameType 2 2)).map
        (squareFace α β : discIndex ⟶ Local.Index.mk 1 (cellIndex a b)) ≫
          (frameAt (QuotientGroup.mk 1 : Signs 2)).app _ := by
  have e : squareFace (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) ≫ cellMap 1 α β = squareFace α β :=
    (Local.vertexIndex_comp 1 _ _).trans
      (congrArg (Local.vertexIndex 1) (funext fun i => by
        fin_cases i <;> refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => ?_))
        all_goals rfl))
  rw [idleMember, Category.assoc, Category.assoc,
    ← (frameAt (QuotientGroup.mk 1 : Signs 2)).naturality,
    ← Category.assoc ((fieldBord (frameType 2 2)).map _), ← Functor.map_comp, e]

/-- **The columns** of an idle square as a member have no point. -/
theorem idleMember_column_mem (v : Fin 2) (σ : (idleSquares : SSet.{0}) _⦋0⦌) :
    orientedEmpty.Mem
      (((fieldBord (structureClassType 2 (Signs 2))).map
        (cellMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌))).app (op ⦋0⦌)
          (idleMember.app (op ⦋0⦌) σ)) := by
  rw [← NatTrans.comp_app_apply, idleMember_face, NatTrans.comp_app_apply,
    NatTrans.comp_app_apply]
  exact (congrArg BordismFamily.total (value_frameAt _ _).1).trans
    ((σ.2 _ (squareFace (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌))).2 (.inr ⟨v, fun _ ↦ rfl⟩))

/-- **The curves of the sides** of an idle square are the cuts of its faces. -/
theorem idleMember_side {a : ℕ} (α : ⦋a⦌ ⟶ ⦋1⦌) (β : ⦋0⦌ ⟶ ⦋1⦌)
    (h : face (d := Local.Index.mk 1 (cellIndex a 0)) (squareFace α β) ∈ boundary 1 unitIndex) :
    idleMember ≫ (fieldBord (structureClassType 2 (Signs 2))).map (cellMap 1 α β) ≫
        rowCurves 1 a =
      idleFace (squareFace α β) h ≫ levelCut a ≫ curves.map (rowBack 1 a) := by
  rw [← Category.assoc idleMember, idleMember_face, Category.assoc, Category.assoc,
    ← Category.assoc idleSquares.ι, ← idleFace_ι _ h, Category.assoc, frameAt_rowCurves]

variable {F : Local.Diagram 1} (q : curves ⟶ F) (r : pointLines ⟶ F)
  (hr : (Rotation.emptyPart (frameType 1 1)).ι ≫ q = toPointLines emptyLines ≫ r)

include hr in
/-- **Bottom and columns go to the point** where the curves without points go to a point. -/
theorem idleMember_outer {a : ℕ} (α : ⦋a⦌ ⟶ ⦋1⦌) (β : ⦋0⦌ ⟶ ⦋1⦌)
    (h : face (d := Local.Index.mk 1 (cellIndex a 0)) (squareFace α β) ∈ boundary 1 unitIndex)
    (ho : IsOuterFace (d := Local.Index.mk 1 (cellIndex a 0)) (squareFace α β)) :
    idleMember ≫ (fieldBord (structureClassType 2 (Signs 2))).map (cellMap 1 α β) ≫
        rowCurves 1 a ≫ q.app _ =
      SSet.const ((r.app (lineIndex 1 ⦋a⦌)).app (op ⦋0⦌) HigherCat.pointVertex) := by
  let l : (idleSquares : SSet.{0}) ⟶ emptyLines.obj (lineIndex 1 ⦋a⦌) :=
    SSet.Subcomplex.lift (idleFace (squareFace α β) h ≫ levelCut a ≫ curves.map (rowBack 1 a))
      fun L ↦ by
        rintro _ ⟨σ, rfl⟩
        exact (Rotation.emptyPart (frameType 1 1)).mem_app (rowBack 1 a)
          (levelCut_mem_emptyCurves _ (idleFace_mem_emptyPlane _ h ho σ))
  have hl : l ≫ (Rotation.emptyPart (frameType 1 1)).ι.app _ =
      idleFace (squareFace α β) h ≫ levelCut a ≫ curves.map (rowBack 1 a) :=
    SSet.Subcomplex.lift_ι _ _
  rw [reassoc_of% (idleMember_side α β h), ← Category.assoc (levelCut a), ← Category.assoc, ← hl,
    Category.assoc, ← NatTrans.comp_app, hr, NatTrans.comp_app, ← Category.assoc,
    SSet.stdSimplex.isTerminalObj₀.hom_ext (l ≫ (toPointLines emptyLines).app _)
      (SSet.const (HigherCat.pointVertex : (Δ[0] : SSet.{0}) _⦋0⦌)), SSet.const_comp]

/-- **The upper row** of an idle square is its arc. -/
theorem idleMember_top :
    idleMember ≫ (fieldBord (structureClassType 2 (Signs 2))).map
        (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) ≫ rowCurves 1 1 ≫ q.app _ =
      topCut ≫ arcCurve q := by
  rw [reassoc_of% (idleMember_side (𝟙 ⦋1⦌) _ topFace_mem), arcCurve, ← Category.assoc topCut,
    topCut_ι]
  rfl

/-- **The minimum is the square of the cap** at the positive sign. -/
theorem minimumMember_eq_idleMember :
    minimumMember = idleMember.app (op ⦋0⦌) (cornerSquare planeVertex) := by
  obtain ⟨e, he⟩ := squareFace_id_eq_eqToHom
  let f := frameAt (n := 2) (QuotientGroup.mk 1 : Signs 2)
  have hc : (cornerSquare planeVertex).1 = (CobordismLow.DimensionTwo.Framed.forgetLabels.app
      (cubeCell 1)).app (op ⦋0⦌) birthCorner := rfl
  have key : ∀ x, ((f.app _).app (op ⦋0⦌))
      ((((fieldBord (frameType 2 2)).map (eqToHom e)).app (op ⦋0⦌)) x) =
        ((fieldBord (structureClassType 2 (Signs 2))).map (eqToHom e)).app (op ⦋0⦌)
          ((f.app _).app (op ⦋0⦌) x) := fun x ↦ by
    rw [← NatTrans.comp_app_apply, f.naturality, NatTrans.comp_app_apply]
  rw [idleMember, he, NatTrans.comp_app_apply, NatTrans.comp_app_apply, key]
  exact congrArg (fun x ↦ ((fieldBord (structureClassType 2 (Signs 2))).map (eqToHom e)).app
    (op ⦋0⦌) ((f.app _).app (op ⦋0⦌) x)) hc.symm

end FusionFieldTheory.Extension
