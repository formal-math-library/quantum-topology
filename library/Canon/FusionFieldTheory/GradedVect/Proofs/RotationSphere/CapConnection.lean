/-
The standard disc and the square of the cap, connected with boundary free of critical points.
-/
import Canon.CobordismGeneral.Values.Proofs.Base.DimensionTwo
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.DiscCap
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.DiscEvaluation
import Canon.FusionFieldTheory.Proofs.Rotation.SquarePairs
import Canon.Lemmas.HigherCat.IntervalVertices

/-!
# The standard disc connected with the square of the cap

The squares with one minimum form a contractible space of squares of bordisms with a frame of the
plane, whose boundaries have no critical point of the last time. It contains the standard disc and
the end of the path of squares which lowers the square of the corner of the cap, and that path
keeps its boundary free of critical points. So theories cannot tell the standard disc from the
square of the cap, compatibly with their values on bordisms without critical points.

* `FusionFieldTheory.RotationSphere.minimumCell`, `minimumBoundary`: the contractible family.
* `FusionFieldTheory.RotationSphere.capPath`, `capPathBoundary`: the path to the cap.
* `FusionFieldTheory.RotationSphere.exists_capPath`: its start is the square of the cap.
* `FusionFieldTheory.RotationSphere.liftsFrom_pairsMap_disc`: so pairs with the standard disc are
  as good as pairs with the square of the cap.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Canon.Bordism HigherCat CobordismLow
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.Framed
open CobordismLow.Local (Index Sub unitIndex part corep boundary insertParam)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (Directions directionSimplices regularSub)
open CobordismGeneral.Values (forgetPlane planeCap pairsMap)

noncomputable section

namespace FusionFieldTheory.RotationSphere

/-- The value of a cell at one parameter. -/
theorem insertParam_cellMap_app {F : Local.Diagram 2} {d : Index 2} {S : SSet.{0}}
    (x : S ⟶ F.obj d) (u : S _⦋0⦌) :
    ((insertParam (corep d) u ≫ Local.cellMap x).app d).app (op ⦋0⦌) (𝟙 d) = x.app (op ⦋0⦌) u :=
  (Local.cellMap_app_id x (op ⦋0⦌) _).trans (by
    show x.app (op ⦋0⦌) (S.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op u) = _
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply])

/-- A member of a family of cells has the boundary of the member of the boundaries. -/
theorem member_boundary {n : ℕ} {X B R T : Local.Diagram n} {i : B ⟶ X} {r : R ⟶ T}
    {S : SSet.{0}} (φ : X ⋙ tensorRight S ⟶ T) (ψ : B ⋙ tensorRight S ⟶ R)
    (h : ψ ≫ r = Functor.whiskerRight i (tensorRight S) ≫ φ) (s : S _⦋0⦌) :
    (insertParam B s ≫ ψ) ≫ r = i ≫ insertParam X s ≫ φ := by
  rw [Category.assoc, h, ← Category.assoc, ← Category.assoc, Local.insertParam_naturality]

/-- The squares with one minimum. -/
abbrev minimumSquares : SSet.{0} :=
  Sites.extremumPart 1 Set.univ discIndex (0 : Fin 1) squareSlots

/-- They form a contractible space. -/
theorem isContractible_minimumSquares : Canon.IsContractibleSSet minimumSquares :=
  Sites.isContractible_extremumPart (d := discIndex) (β := (0 : Fin 1)) (θ := squareSlots)
    (C := Set.univ) (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) squareSlots_ends convex_univ
    (Set.mem_univ (0 : ℝ × ℝ))

/-- The squares with one minimum as a family of cells with labels. -/
def labelledMinimumCell : corep discIndex ⋙ tensorRight minimumSquares ⟶ fieldBord labelType :=
  Local.cellMap (Sites.extremumPart 1 Set.univ discIndex (0 : Fin 1) squareSlots).ι

/-- **The squares with one minimum** as a family of cells of bordisms with a frame of the plane. -/
def minimumCell : corep discIndex ⋙ tensorRight minimumSquares ⟶ fieldBord (frameType 2 2) :=
  labelledMinimumCell ≫ forgetLabels

/-- The boundaries of the squares with one minimum have no critical point. -/
theorem minimumCell_mem_noCriticalSub {d : Index 2} {l : SimplexCategoryᵒᵖ}
    (z : (((part (boundary 1 unitIndex)).toDiagram ⋙ tensorRight minimumSquares).obj d).obj l) :
    Generation.noCriticalSub.Mem
      (((Functor.whiskerRight (part (boundary 1 unitIndex)).ι (tensorRight minimumSquares) ≫
        labelledMinimumCell).app d).app l z) := by
  have hpart := fun (L : SimplexCategoryᵒᵖ) (u : minimumSquares.obj L) ↦
    Sites.mem_newPart_of_isExtremumAt (d := discIndex) (L := L) (z := u.1)
      (C := fun _ : PUnit ↦ Set.univ) (i := PUnit.unit) isOpenCondition_false
      Sites.isCentredStep_minimumStepSub Sites.minimum_data u.2
  refine (Sites.isCentredStep_minimumStepSub.mem_pointSub_app_iff labelledMinimumCell
    (fun z' ↦ Sites.minimumStepSub.mem_app z'.1 (hpart _ z'.2).1.1) (fun L u ↦ ?_)
    ((z.1.1, z.2) : ((corep discIndex ⋙ tensorRight minimumSquares).obj d).obj l)).2 z.1.2
  rw [labelledMinimumCell, Local.cellMap_app_id]
  exact (hpart L u).1.2

/-- **Their boundaries**, among the bordisms without critical points of the last time. -/
def minimumBoundary : (part (boundary 1 unitIndex)).toDiagram ⋙ tensorRight minimumSquares ⟶
    (regularSub (fieldStructure (frameType 2 2))).toDiagram :=
  Sub.lift (Functor.whiskerRight (part (boundary 1 unitIndex)).ι (tensorRight minimumSquares) ≫
    labelledMinimumCell) _ minimumCell_mem_noCriticalSub ≫ forgetPlane

/-- They are the boundaries of the squares. -/
theorem minimumBoundary_ι :
    minimumBoundary ≫ (regularSub (fieldStructure (frameType 2 2))).ι =
      Functor.whiskerRight (part (boundary 1 unitIndex)).ι (tensorRight minimumSquares) ≫
        minimumCell :=
  rfl

/-- The path of squares lowering the corner of the cap in a direction, forgetting labels. -/
def capPath (p : Directions) :
    corep discIndex ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ fieldBord (frameType 2 2) :=
  Sites.rotatedFrames.cornerPath p ≫ forgetLabels

/-- Its boundary has no critical point of the last time. -/
def capPathBoundary (p : Directions) :
    (part (boundary 1 unitIndex)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      (regularSub (fieldStructure (frameType 2 2))).toDiagram :=
  Sub.lift (Functor.whiskerRight (part (boundary 1 unitIndex)).ι (tensorRight _) ≫
      Sites.rotatedFrames.cornerPath p) Generation.noCriticalSub
    (fun y ↦ Sites.rotatedFrames.cornerPath_mem_noCriticalSub p _ y.1.2) ≫ forgetPlane

/-- It is the boundary of the path. -/
theorem capPathBoundary_ι (p : Directions) :
    capPathBoundary p ≫ (regularSub (fieldStructure (frameType 2 2))).ι =
      Functor.whiskerRight (part (boundary 1 unitIndex)).ι (tensorRight (Δ[1] : SSet.{0})) ≫
        capPath p :=
  rfl

/-- The end of the path, as a square with one minimum. -/
def capEnd (p : Directions) : minimumSquares _⦋0⦌ :=
  ⟨Sites.rotatedFrames.cornerEnd p, Sites.rotatedFrames.isExtremumAt_cornerEnd p⟩

/-- **At its end the path is a square with one minimum.** -/
theorem insertParam_capEnd (p : Directions) :
    insertParam (corep discIndex) (capEnd p) ≫ minimumCell =
      insertParam (corep discIndex) (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
        capPath p :=
  congrArg (· ≫ forgetLabels) (Local.corep_hom_ext
    ((insertParam_cellMap_app (Sites.extremumPart 1 Set.univ discIndex (0 : Fin 1) squareSlots).ι
      (capEnd p)).trans (Sites.rotatedFrames.cornerPath_end p).symm) :
    insertParam (corep discIndex) (capEnd p) ≫ labelledMinimumCell = _)

/-- **The standard disc is one of the squares with one minimum.** -/
theorem insertParam_discExtremum :
    insertParam (corep discIndex) discExtremum ≫ minimumCell =
      insertParam (corep discIndex) standardDiscVertex ≫ Local.cellMap discMap := by
  refine Local.corep_hom_ext ((congrArg ((forgetLabels.app discIndex).app (op ⦋0⦌))
    (insertParam_cellMap_app _ discExtremum)).trans ?_)
  refine Eq.trans ?_ (insertParam_cellMap_app discMap standardDiscVertex).symm
  rfl

/-- **The path starts at the square of the cap.** -/
theorem exists_capPath (s : directionSimplices _⦋0⦌) :
    ∃ k : corep discIndex ⟶ (part Local.pairCorner).toDiagram,
      k ≫ (part Local.pairCorner).ι =
          Local.faceMap Local.cornerVertices (Function.Embedding.refl (Fin 1)) ∧
        insertParam (corep discIndex) (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
          capPath (Sites.directionPoint s) = k ≫ planeCap s := by
  obtain ⟨-, k, -, hk, -⟩ := Local.exists_isPushout_pairCorner
  refine ⟨k, hk, ?_⟩
  exact congrArg (· ≫ forgetLabels) (Sites.rotatedFrames.cornerPath_start _
    (Sites.stdReading Directions)
    (k ≫ Sub.homOfLE (Local.part_mono (Local.pairCorner_le_old.trans
      (Local.pairOld_le.trans Local.pairCell_le)))) hk s (Sites.read_eq_directionPoint s))

/-- The boundary of the standard disc, among the bordisms without critical points. -/
def discBoundary :
    (part (boundary 1 unitIndex)).toDiagram ⟶
      (regularSub (fieldStructure (frameType 2 2))).toDiagram :=
  insertParam _ discExtremum ≫ minimumBoundary

/-- It is the boundary of the standard disc. -/
theorem discBoundary_ι :
    discBoundary ≫ (regularSub (fieldStructure (frameType 2 2))).ι =
      (part (boundary 1 unitIndex)).ι ≫
        insertParam (corep discIndex) standardDiscVertex ≫ Local.cellMap discMap := by
  rw [← insertParam_discExtremum]
  exact member_boundary minimumCell minimumBoundary minimumBoundary_ι discExtremum

/-- The boundary of the square of the cap, among the bordisms without critical points. -/
def cornerSquareBoundary (p : Directions) :
    (part (boundary 1 unitIndex)).toDiagram ⟶
      (regularSub (fieldStructure (frameType 2 2))).toDiagram :=
  insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫ capPathBoundary p

/-- It is the boundary of the square of the cap. -/
theorem cornerSquareBoundary_ι (p : Directions) :
    cornerSquareBoundary p ≫ (regularSub (fieldStructure (frameType 2 2))).ι =
      (part (boundary 1 unitIndex)).ι ≫ insertParam (corep discIndex)
        (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫ capPath p :=
  member_boundary (capPath p) (capPathBoundary p) (capPathBoundary_ι p) _

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **From the square of the cap to the standard disc**: where restriction to bordisms without
critical points and to the square of the cap has empty or contractible homotopy fibres, so has
restriction to those and to the standard disc. -/
theorem liftsFrom_pairsMap_disc (hC : IsSymmetricMonoidalComplete C) (p : Directions) {n : ℕ}
    (h : LiftsFrom
      (hoPullback.snd (pairsMap (cornerSquareBoundary_ι p) (Local.model C)) (𝟙 _)) n) :
    LiftsFrom (hoPullback.snd (pairsMap discBoundary_ι (Local.model C)) (𝟙 _)) n := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hZ := Local.isInjectivelyFibrant_model hT
  have w₁ := member_boundary (capPath p) (capPathBoundary p) (capPathBoundary_ι p)
    (SSet.stdSimplex.obj₀Equiv.symm 1)
  have h₁ := liftsFrom_pairsMap_of_family hZ hT rfl
    ((HigherCat.Bridge.isWeakEquivalence_iff _).2 HigherCat.isWeakEquivalence_stdSimplex_one_from)
    (capPath p) (capPathBoundary p) (capPathBoundary_ι p) (SSet.stdSimplex.obj₀Equiv.symm 0)
    (SSet.stdSimplex.obj₀Equiv.symm 1) (cornerSquareBoundary_ι p) w₁ h
  have w₂ := member_boundary minimumCell minimumBoundary minimumBoundary_ι (capEnd p)
  have w₃ := member_boundary minimumCell minimumBoundary minimumBoundary_ι discExtremum
  have e : insertParam (part (boundary 1 unitIndex)).toDiagram (capEnd p) ≫ minimumBoundary =
      insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
        capPathBoundary p :=
    (cancel_mono (regularSub (fieldStructure (frameType 2 2))).ι).1
      (w₂.trans ((congrArg _ (insertParam_capEnd p)).trans w₁.symm))
  have h₂ : LiftsFrom (hoPullback.snd (pairsMap w₂ (Local.model C)) (𝟙 _)) n := by
    revert w₂
    rw [e, insertParam_capEnd p]
    intro w₂
    exact h₁
  have h₃ := liftsFrom_pairsMap_of_family hZ hT rfl isContractible_minimumSquares minimumCell
    minimumBoundary minimumBoundary_ι (capEnd p) discExtremum w₂ w₃ h₂
  revert w₃
  rw [insertParam_discExtremum]
  intro w₃ h₃
  exact h₃

end FusionFieldTheory.RotationSphere
