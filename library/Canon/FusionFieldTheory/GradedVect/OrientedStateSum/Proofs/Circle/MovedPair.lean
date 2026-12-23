/-
The value on the upper half of a constant circle with both middle points moved along a loop.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Circle.RecolouredCircle
import Canon.FusionFieldTheory.Proofs.Extension.MovedLoops

/-!
# Both points moved

A loop of colours, constant in space, moves the constant upper half of a circle to itself, with
both points of its middle along the loop and the empty outer cut still. So, where the rows forget
the colours, the value on the upper half absorbs the tensor of the cells of the loop at the two
points.

## Main definitions and results

* `FusionFieldTheory.CircleValue.sndPointLoop`: the second point moved along the loop.
* `FusionFieldTheory.CircleValue.exists_rowValue_movedPair_of_forget`: **both points moved.**
-/

open CategoryTheory Simplicial Opposite Canon Canon.Bordism HigherCat HigherCat.Bridge
open scoped unitInterval

noncomputable section

namespace CobordismLow.Slices

variable {Y : Type} [TopologicalSpace Y] (γ : C(I, Y))

/-- The colours along a path, constant in space. -/
def movedColour : C(I × ℝ, Y) :=
  γ.comp ⟨Prod.fst, continuous_fst⟩

/-- At each time the colours are constant. -/
theorem colourAt_movedColour (s : I) :
    colourAt (movedColour γ) s = ContinuousMap.const ℝ (γ s) :=
  rfl

/-- Each point of the middle moves along the path. -/
theorem map_colourEdge_movedColour (β : Fin 2) :
    ((Opens.fieldBord (colouredFrameType Y)).map (DimensionOne.pointArrow β)).app (op ⦋1⦌)
        (colourEdge (movedColour γ) lineEndsVertex) =
      colourEdge (γ.comp ⟨Prod.fst, continuous_fst⟩) (middlePoint β) := by
  rw [map_colourEdge]
  exact colourEdge_eq_colourEdge_recolour _ _ _ _ fun _ _ ↦ rfl

end CobordismLow.Slices

namespace FusionFieldTheory.CircleValue

open CobordismLow CobordismLow.Slices
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open FusionFieldTheory.Extension
open SimplexCategory (δ const)
open scoped Bicategory

variable {Y : Type} [TopologicalSpace Y] {F : Local.Diagram 1}
  (q : Opens.fieldBord (colouredFrameType Y) ⟶ F) (γ : C(I, Y)) (hγ : γ 0 = γ 1)

/-- The second point of the middle moved along the loop. -/
def sndPointLoop : (F.obj (lineIndex 1 ⦋0⦌)) _⦋1⦌ :=
  (q.app (lineIndex 1 ⦋0⦌)).app (op ⦋1⦌)
    (colourEdge (γ.comp ⟨Prod.fst, continuous_fst⟩) (middlePoint 1))

/-- The path of the two points of the middle, both moved. -/
def movedPair : (F.obj (lineIndex 2 ⦋0⦌)) _⦋1⦌ :=
  (q.app (lineIndex 2 ⦋0⦌)).app (op ⦋1⦌) (colourEdge (movedColour γ) lineEndsVertex)

/-- The path of constant upper halves. -/
def movedUpperPath : (F.obj (lineIndex 1 ⦋1⦌)) _⦋1⦌ :=
  (q.app (lineIndex 1 ⦋1⦌)).app (op ⦋1⦌) (colourEdge (movedColour γ) lineArrowVertex)

/-- Its first factor is the loop of the first point. -/
theorem labelCut_movedPair_fst : labelCut fstLabel (movedPair q γ) = pointLoop q γ :=
  (labelCut_app q _ _).trans (congrArg _ (map_colourEdge_movedColour γ 0))

/-- Its second factor is the loop of the second point. -/
theorem labelCut_movedPair_snd : labelCut sndLabel (movedPair q γ) = sndPointLoop q γ :=
  (labelCut_app q _ _).trans (congrArg _ (map_colourEdge_movedColour γ 1))

include hγ in
/-- It is a loop at the two points of the constant circle. -/
theorem δ_movedPair (d : Fin 2) :
    (F.obj (lineIndex 2 ⦋0⦌)).δ d (movedPair q γ) =
      (F.obj (lineIndex 2 ⦋0⦌)).δ 1 (middlePath q γ) := by
  refine (NatTrans.naturality_apply (q.app _) (δ d).op _).symm.trans
    ((congrArg _ ?_).trans (NatTrans.naturality_apply (q.app _) (δ (1 : Fin 2)).op _))
  refine Eq.trans ?_ (δ_colourEdge (loopTurn γ) lineEndsVertex).1.symm
  rw [colourAt_loopTurn_zero]
  fin_cases d
  · refine (δ_colourEdge _ _).2.trans ?_
    rw [colourAt_movedColour, ← hγ]
    rfl
  · exact (δ_colourEdge _ _).1

include hγ in
/-- The path of upper halves is a loop at that of the constant circle. -/
theorem δ_movedUpperPath (d : Fin 2) :
    (F.obj (lineIndex 1 ⦋1⦌)).δ d (movedUpperPath q γ) =
      cutsAt (δ (0 : Fin 3)) (circleChain q (ContinuousMap.const UnitCircle (γ 0))) := by
  have e : δ (0 : Fin 3) = SimplexCategory.Hom.mk (shortEdge 1) := by decide
  refine Eq.trans ?_ (cutsAt_app q _ _).symm
  rw [e]
  refine (NatTrans.naturality_apply (q.app _) (δ d).op _).symm.trans (congrArg _ ?_)
  refine Eq.trans ?_ (map_circleVertex_upper _).symm
  rw [ContinuousMap.const_comp]
  fin_cases d
  · refine (δ_colourEdge _ _).2.trans ?_
    rw [colourAt_movedColour, ← hγ]
    rfl
  · exact (δ_colourEdge _ _).1

/-- Its first cut is the fold of the two moved points. -/
theorem cutsAt_movedUpperPath_fold :
    cutsAt (const ⦋0⦌ ⦋1⦌ 0) (movedUpperPath q γ) = labelCut gammaFold (movedPair q γ) := by
  have e : const ⦋0⦌ ⦋1⦌ 0 = δ (1 : Fin 2) := by decide
  refine ((cutsAt_app q _ _).trans ?_).trans (labelCut_app q _ _).symm
  rw [e]
  refine congrArg _ ?_
  change ((Opens.fieldBord (colouredFrameType Y)).map (DimensionOne.endArrow 1)).app (op ⦋1⦌)
      (colourEdge (movedColour γ) lineArrowVertex) =
    ((Opens.fieldBord (colouredFrameType Y)).map DimensionOne.foldTwo).app (op ⦋1⦌)
      (colourEdge (movedColour γ) lineEndsVertex)
  rw [map_colourEdge, map_colourEdge]
  exact congrArg _ map_lineElbow_source

/-- Its last cut is still. -/
theorem cutsAt_movedUpperPath_last :
    cutsAt (const ⦋0⦌ ⦋1⦌ 1) (movedUpperPath q γ) =
      (F.obj (lineIndex 1 ⦋0⦌)).σ 0 (cutsAt (const ⦋0⦌ ⦋1⦌ 1)
        (cutsAt (δ (0 : Fin 3)) (circleChain q (ContinuousMap.const UnitCircle (γ 0))))) := by
  have e : const ⦋0⦌ ⦋1⦌ 1 = δ (0 : Fin 2) := by decide
  have e' : δ (0 : Fin 3) = SimplexCategory.Hom.mk (shortEdge 1) := by decide
  refine ((cutsAt_app q _ _).trans ?_).trans (congrArg ((F.obj (lineIndex 1 ⦋0⦌)).σ 0)
    ((congrArg (cutsAt _) (cutsAt_app q _ _)).trans (cutsAt_app q _ _))).symm
  rw [e, e']
  exact (congrArg _ (map_colourEdge_target (movedColour γ) (γ 0))).trans
    (NatTrans.naturality_apply (q.app _) (SimplexCategory.σ (n := 0) 0).op _)

variable {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)}
  {h₁ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk 1 (cellIndex 0 0))}
  {h₂ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk 2 (cellIndex 0 0))}
  {u₁ : levelPoint (pinned (labelCells M 1)) 0} {u₂ : levelPoint (pinned (labelCells M 2)) 0}

include hγ in
/-- **Both points moved.**  Where the rows forget the colours, the value on the upper half of the
constant circle absorbs the tensor of the inverses of the cells of a loop of colours at its two
points, pinned still. -/
theorem exists_rowValue_movedPair_of_forget
    {φ₀ : forgetLast ⋙ Opens.fieldBord (colouredFrameType PUnit.{1}) ⟶ M}
    (hφ : Functor.whiskerLeft forgetLast q ≫ φ =
      Functor.whiskerLeft forgetLast (recolour (ContinuousMap.const Y PUnit.unit)) ≫ φ₀)
    (hW₁ : IsStrictBoundary φ W 1 h₁) (hW₂ : IsStrictBoundary φ W 2 h₂)
    (hu₁ : imageAt (pinnedι _) u₁ = headValue h₁ 0) (hu₂ : imageAt (pinnedι _) u₂ = headValue h₂ 0)
    (hfst : labelPin fstLabel u₂ = u₁) (hsnd : labelPin sndLabel u₂ = u₁)
    (hfold : labelPin gammaFold u₂ = u₁)
    {xP : levelPoint (pinned (labelCells M 2)) 0}
    (hxP : imageAt (pinnedι _) xP =
      (curveCells φ 2 0 0).app (op ⦋0⦌) ((F.obj (lineIndex 2 ⦋0⦌)).δ 1 (middlePath q γ)))
    {e₁ e₂ e a₁ a₂ a o : LabelBicat hM oneLabel} (t : TensorObj hM e₁ e₂ e)
    (t' : TensorObj hM a₁ a₂ a) {Fm : t.pair ⟶ t'.pair}
    (hFm : IsBoundary W u₂ ((F.obj (lineIndex 2 ⦋0⦌)).δ 1 (middlePath q γ)) xP Fm.edge)
    {G : a ⟶ o}
    (hG : mapPoint (pinnedι _) G.edge = (curveCells φ 1 1 0).app (op ⦋0⦌)
      (cutsAt (δ (0 : Fin 3)) (circleChain q (ContinuousMap.const UnitCircle (γ 0)))))
    (hGs : startOf G.edge = labelPin gammaFold xP) {F₂ : e ⟶ o}
    {Vg : (labelHom hM gammaFold t.fold_eq t'.fold_eq).obj Fm ≫ G ⟶ F₂}
    (hVg : IsRowValue W u₁
      (cutsAt (δ (0 : Fin 3)) (circleChain q (ContinuousMap.const UnitCircle (γ 0)))) Vg) :
    ∃ (w₁ : (labelHom hM fstLabel t.fst_eq t'.fst_eq).obj Fm ≅
        (labelHom hM fstLabel t.fst_eq t'.fst_eq).obj Fm)
      (w₂ : (labelHom hM sndLabel t.snd_eq t'.snd_eq).obj Fm ≅
        (labelHom hM sndLabel t.snd_eq t'.snd_eq).obj Fm),
      IsBoundaryIso W u₁ (pointLoop q γ)
          (((pinned (labelCells M 1) _⦋0⦌) _⦋0⦌).σ 0 (labelPin fstLabel xP)) w₁ ∧
        IsBoundaryIso W u₁ (sndPointLoop q γ)
          (((pinned (labelCells M 1) _⦋0⦌) _⦋0⦌).σ 0 (labelPin sndLabel xP)) w₂ ∧
        (((TensorObj.pairIso t t').app Fm).inv ≫
          (TensorObj.tensor t t').map (Prod.mkHom w₁.inv w₂.inv) ≫
            ((TensorObj.pairIso t t').app Fm).hom) ▷ G ≫ Vg = Vg := by
  obtain ⟨w₁, w₂, hw₁, hw₂, h⟩ := hVg.exists_absorbed_loop hW₁ hW₂ hu₁ hu₂ hfst hsnd hfold
    (δ_movedPair q γ hγ)
    (by
      rw [← δ_movedPair q γ hγ 1]
      exact curveCells_colourEdge_of_forget q hφ (movedColour γ) lineEndsVertex)
    (δ_movedUpperPath q γ hγ)
    (by
      rw [← δ_movedUpperPath q γ hγ 1]
      exact curveCells_colourEdge_of_forget q hφ (movedColour γ) lineArrowVertex)
    (cutsAt_movedUpperPath_fold q γ) hxP t t' hFm hG hGs
    (isBoundaryIso_refl_of_still (q := 𝟙 F) (W₀ := W) hVg.isBoundary.2
      (cutsAt_movedUpperPath_last q γ) rfl)
  exact ⟨w₁, w₂, labelCut_movedPair_fst q γ ▸ hw₁, labelCut_movedPair_snd q γ ▸ hw₂, h⟩

end FusionFieldTheory.CircleValue
