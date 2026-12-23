import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.ShearedStart
import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.ShearedTop
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.Sides
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.TurnedCap
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.UpperMaps

/-!
# The paths of turned caps in the parts of the regular walls

The path of sheared hemispheres, turned, is a path in the lower half of sliced walls which ends at
the tilt of the turned sheared cap.  Its products with the interval are a path in the lower part of
the regular walls, and the products of its upper image a path in the upper part, in the overlap
over the boundary.  The two begin at the turned sides, with a common top.

## Main definitions

* `CobordismProgram.Walls.wallImageHalf`, `wallImageBoth`: the upper image at the height, between
  the halves.
* `CobordismProgram.Walls.turnedLowerPath j`, `turnedUpperPath j`, `turnedOverlapPath j`: the
  paths in the parts.

## Main results

* `CobordismProgram.Walls.ι₁_turnedLowerPath`, `ι₁_turnedUpperPath`, `ι₁_turnedOverlapPath`: the
  ends.
* `CobordismProgram.Walls.turnedOverlapStart_topPoint`: the common top.
* `CobordismProgram.Walls.ι₀_reversedCube_turnedUpperPath`, `leftEdgePoint_turnedLowerStart`: the
  starts at the turned sides.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat Canon.Bordism
open CobordismLow (Local.Index Local.Sub Local.Diagram)
open CobordismLow.Local (part part_mono insertParam Sub.homOfLE corep cornerLeft_le)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Slices (slicedType forgetLast suspension appendLast)
open CobordismGeneral.Assembly (framesIso)
open CobordismGeneral.Values
open CobordismGeneral.Generation (cubeCorner cubeCornerBoundary cubeCornerBoundary_le cubeWith
  cubeWith_mono cubeIndex cornerCube)
open CobordismProgram.Excision (sideSub)
open CobordismProgram.Wall (wallSide)

noncomputable section

namespace CobordismProgram.Walls

variable (k : ℕ)

/-- A map into a subdiagram factoring in the diagram does so at each simplex. -/
theorem val_app_of_comp_ι {N : ℕ} {P Q F : Local.Diagram N} {s : Local.Sub F}
    {f : P ⟶ s.toDiagram} {g : P ⟶ Q} {T : Q ⟶ F} (h : f ≫ s.ι = g ≫ T) {d : Local.Index N}
    {L : SimplexCategoryᵒᵖ} (x : (P.obj d).obj L) :
    ((f.app d).app L x).1 = (T.app d).app L ((g.app d).app L x) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h d) L) x :)

/-- **The upper image at the height, from the lower half to the upper one.** -/
def wallImageHalf : revIndex (Fin.last k) ⋙ (slicedWallSubOn (InWallHalf (k := k) (-1))).toDiagram ⟶
    (slicedWallSubOn (InWallHalf (k := k) 1)).toDiagram :=
  Local.Sub.lift (Functor.whiskerLeft (revIndex (Fin.last k)) (slicedWallSubOn _).ι ≫
      wallImageMap k) _ fun {_ _} z ↦
    mem_wallImageMap (fun _ _ _ hi hh h ↦ neg_neg (1 : ℝ) ▸ h.of_neg_height hi hh) z.1 z.2

/-- **The upper image at the height of the overlap.** -/
def wallImageBoth : revIndex (Fin.last k) ⋙ (halvesOverlap k).toDiagram ⟶
    (slicedWallSubOn (InBothHalves (k := k))).toDiagram :=
  Local.Sub.lift (Functor.whiskerLeft (revIndex (Fin.last k)) (halvesOverlap k).ι ≫
      wallImageMap k) _ fun {_ _} z ↦
    mem_wallImageMap (fun _ _ _ hi hh h ↦
      ⟨neg_neg (1 : ℝ) ▸ h.1.of_neg_height hi hh, Or.inr (h.2.of_neg_height hi hh)⟩) z.1 z.2

/-- The upper image at the height is that of all sliced bordisms. -/
theorem wallImageHalf_ι :
    wallImageHalf k ≫ (slicedWallSubOn _).ι =
      Functor.whiskerLeft (revIndex (Fin.last k)) (slicedWallSubOn _).ι ≫ wallImageMap k :=
  rfl

/-- The tilt of walls into a half is the tilt among all bordisms. -/
theorem halfWallTilt_ι {ε : ℝ} (h : ε ≠ 0) :
    halfWallTilt k h ≫ (slicedWallSubOn _).ι = (sideSub (wallSide k)).ι ≫ heightMap k h := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  let σ : StructuredFamily (fieldStructure (frameType (k + 1) (k + 1))) _
    (fun i ↦ (d.2.unop i).len) L.unop := z.1
  exact StructuredFamily.eq_of_value_eq rfl fun p hp _ ↦
    (value_heightHalfTilt h σ ⟨p, hp⟩).symm

/-- The products of sliced walls are those of all sliced bordisms. -/
theorem wallProduct_ι {n : ℕ} (K : ℝ → (Fin (n + 1) → ℝ) → Prop) :
    wallProduct K ≫ (regularClass K).ι =
      Functor.whiskerLeft (forgetLast n) (slicedWallSubOn K).ι ≫ suspension ≫
        (framesIso (n + 1)).hom :=
  rfl

/-- The identification of walls read backwards is that of all frames. -/
theorem wallReversal_inv_ι :
    (wallReversal (Fin.last k)).inv ≫ (sideSub (wallSide k)).ι =
      Functor.whiskerLeft (revIndex (Fin.last k)) (sideSub (wallSide k)).ι ≫
        (frameReversal (r := k + 1) (Fin.last k)).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  rfl

variable (j : ℕ)

/-- **The turned path of sheared hemispheres**, in the lower half of sliced walls. -/
def turnedHemispherePath : (part (cubeCorner j)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    (slicedWallSubOn (InWallHalf (k := j + 1) (-1))).toDiagram :=
  Local.Sub.lift (shearedLowerPath j ≫ (halfSub (j + 1) (-1)).ι)
      (Local.Sub.inter (halfSub (j + 1) (-1)) (turnableSub (j + 1))) (fun {_ _} y ↦
    ⟨(((shearedLowerPath j).app _).app _ y).2, mem_turnableSub_shearedLowerPath y⟩) ≫
    turnHalf (j + 1) (-1)

/-- **Over the boundary it is in both halves.** -/
def turnedHemisphereBoundaryPath :
    (part (cubeCornerBoundary j)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      (halvesOverlap (j + 1)).toDiagram :=
  Local.Sub.lift (shearedLowerBoundaryPath j ≫ (overlapSub (j + 1)).ι)
      (Local.Sub.inter (overlapSub (j + 1)) (turnableSub (j + 1))) (fun {d L} y ↦
    ⟨(((shearedLowerBoundaryPath j).app d).app L y).2, mem_turnableSub_shearedLowerPath
      (((Functor.whiskerRight (Sub.homOfLE (part_mono (cubeCornerBoundary_le j)))
        (tensorRight (Δ[1] : SSet.{0}))).app d).app L y)⟩) ≫
    turnOverlap (j + 1)

/-- **The path in the lower part.** -/
def turnedLowerPath : (forgetLast (j + 2) ⋙ (part (cubeCorner j)).toDiagram) ⋙
    tensorRight (Δ[1] : SSet.{0}) ⟶ (lowerBase (j + 1)).toDiagram :=
  Functor.whiskerLeft (forgetLast (j + 2)) (turnedHemispherePath j) ≫ lowerProduct (j + 1)

/-- **Its start.** -/
def turnedLowerStart : forgetLast (j + 2) ⋙ (part (cubeCorner j)).toDiagram ⟶
    (lowerBase (j + 1)).toDiagram :=
  insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫ turnedLowerPath j

/-- **The path in the upper part.** -/
def turnedUpperPath : (forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙
      (part (cubeCorner j)).toDiagram) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    (upperBase (j + 1)).toDiagram :=
  Functor.whiskerLeft (forgetLast (j + 2))
      (Functor.whiskerLeft (revIndex (Fin.last (j + 1))) (turnedHemispherePath j) ≫
        wallImageHalf (j + 1)) ≫
    wallProduct (InWallHalf 1)

/-- **The path in the overlap**, over the boundary. -/
def turnedOverlapPath : (forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙
      (part (cubeCornerBoundary j)).toDiagram) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    (overlapBase (j + 1)).toDiagram :=
  Functor.whiskerLeft (forgetLast (j + 2))
      (Functor.whiskerLeft (revIndex (Fin.last (j + 1))) (turnedHemisphereBoundaryPath j) ≫
        wallImageBoth (j + 1)) ≫
    wallProduct InBothHalves

/-- **Its start.** -/
def turnedOverlapStart : forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙
    (part (cubeCornerBoundary j)).toDiagram ⟶ (overlapBase (j + 1)).toDiagram :=
  insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫ turnedOverlapPath j

/-- The paths agree. -/
theorem turnedOverlapPath_comp :
    turnedOverlapPath j ≫ Sub.homOfLE overlapBase_le_upperBase =
      Functor.whiskerRight (Functor.whiskerLeft (forgetLast (j + 2))
        (Functor.whiskerLeft (revIndex (Fin.last (j + 1)))
          (Sub.homOfLE (part_mono (cubeCornerBoundary_le j))))) _ ≫ turnedUpperPath j :=
  rfl

variable {j}

/-- The lower path starts there. -/
theorem ι₀_turnedLowerPath (d : Local.Index (j + 3)) :
    SSet.ι₀ ≫ (turnedLowerPath j).app d = (turnedLowerStart j).app d :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- So does the path in the overlap at its start. -/
theorem ι₀_turnedOverlapPath (d : Local.Index (j + 3)) :
    SSet.ι₀ ≫ (turnedOverlapPath j).app d = (turnedOverlapStart j).app d :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- The turned hemispheres are the hemispheres turned. -/
theorem turnedHemispherePath_ι :
    turnedHemispherePath j ≫ (slicedWallSubOn _).ι =
      shearedLowerPath j ≫ (halfSub (j + 1) (-1)).ι ≫ turnSliced (j + 1) :=
  rfl

/-- **The turned hemispheres end at the tilt of the turned sheared cap.** -/
theorem ι₁_turnedHemispherePath (d : Local.Index (j + 2)) :
    SSet.ι₁ ≫ (turnedHemispherePath j).app d =
      (turnedCap j ≫ halfWallTilt (j + 1) (neg_ne_zero.2 one_ne_zero)).app d := by
  rw [← cancel_mono ((slicedWallSubOn (InWallHalf (k := j + 1) (-1))).ι.app d), Category.assoc,
    ← NatTrans.comp_app, ← NatTrans.comp_app, turnedHemispherePath_ι, Category.assoc (turnedCap j),
    halfWallTilt_ι, reassoc_of% turnedCap_ι, NatTrans.comp_app, ← Category.assoc,
    ι₁_shearedLowerPath (neg_ne_zero.2 one_ne_zero), ← NatTrans.comp_app, Category.assoc,
    halfTilt_turnSliced]
  rfl

/-- **The lower path ends at the turned sheared cap, seen in the lower part.** -/
theorem ι₁_turnedLowerPath (d : Local.Index (j + 3)) :
    SSet.ι₁ ≫ (turnedLowerPath j).app d =
      (Functor.whiskerLeft (forgetLast (j + 2)) (turnedCap j) ≫ lowerWallMap (j + 1)).app d := by
  rw [lowerWallMap, ← Category.assoc, ← Functor.whiskerLeft_comp, turnedLowerPath,
    NatTrans.comp_app, NatTrans.comp_app, ← Category.assoc]
  exact congrArg (· ≫ (lowerProduct (j + 1)).app d)
    (ι₁_turnedHemispherePath ((forgetLast (j + 2)).obj d))

/-- **The upper image of a tilt of walls is the descended tilt of those read backwards.** -/
theorem whiskerLeft_halfWallTilt_wallImageHalf (h : (-1 : ℝ) ≠ 0) :
    Functor.whiskerLeft (revIndex (Fin.last k)) (halfWallTilt k h) ≫ wallImageHalf k =
      (wallReversal (Fin.last k)).inv ≫ halfWallTilt k (one_ne_zero (α := ℝ)) ≫ descendHalf k := by
  refine (cancel_mono (slicedWallSubOn (InWallHalf (k := k) 1)).ι).1 ?_
  simp only [Category.assoc]
  rw [wallImageHalf_ι, ← Functor.whiskerLeft_comp_assoc, halfWallTilt_ι, Functor.whiskerLeft_comp,
    Category.assoc, heightMap_wallImageMap k h,
    show descendHalf k ≫ (slicedWallSubOn _).ι = (slicedWallSubOn _).ι ≫ heightDescend k from rfl,
    reassoc_of% halfWallTilt_ι, reassoc_of% wallReversal_inv_ι]

/-- **The upper path ends at the turned sheared cap read backwards, seen in the upper part.** -/
theorem ι₁_turnedUpperPath (d : Local.Index (j + 3)) :
    SSet.ι₁ ≫ (turnedUpperPath j).app d =
      (Functor.whiskerLeft (forgetLast (j + 2))
          (Functor.whiskerLeft (revIndex (Fin.last (j + 1))) (turnedCap j)) ≫
        upperReversalMap (j + 1)).app d := by
  rw [upperReversalMap,
    ← whiskerLeft_halfWallTilt_wallImageHalf (j + 1) (neg_ne_zero.2 one_ne_zero),
    ← Functor.whiskerLeft_comp_assoc, ← Functor.whiskerLeft_comp_assoc, turnedUpperPath,
    NatTrans.comp_app, NatTrans.comp_app, ← Category.assoc]
  refine congrArg (· ≫ (wallProduct (InWallHalf 1)).app d) ?_
  let e := (revIndex (Fin.last (j + 1))).obj ((forgetLast (j + 2)).obj d)
  have h : SSet.ι₁ ≫ (turnedHemispherePath j).app e =
      (turnedCap j).app e ≫ (halfWallTilt (j + 1) (neg_ne_zero.2 one_ne_zero)).app e :=
    ι₁_turnedHemispherePath e
  simp only [Functor.whiskerLeft_app, NatTrans.comp_app]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (wallImageHalf (j + 1)).app ((forgetLast (j + 2)).obj d)) h).trans
      (Category.assoc _ _ _))

/-- **So does the path in the overlap, at the boundary.** -/
theorem ι₁_turnedOverlapPath (d : Local.Index (j + 3)) :
    SSet.ι₁ ≫ (turnedOverlapPath j).app d =
      (Functor.whiskerLeft (forgetLast (j + 2))
          (Functor.whiskerLeft (revIndex (Fin.last (j + 1))) (turnedCapBoundary j)) ≫
        overlapReversalMap (j + 1)).app d := by
  let Hk := turnedUpperPath j
  let i := Functor.whiskerLeft (forgetLast (j + 2)) (Functor.whiskerLeft
    (revIndex (Fin.last (j + 1))) (Sub.homOfLE (part_mono (cubeCornerBoundary_le j))))
  let u := Sub.homOfLE (overlapBase_le_upperBase (k := j + 1))
  have e : (Functor.whiskerLeft (forgetLast (j + 2))
          (Functor.whiskerLeft (revIndex (Fin.last (j + 1))) (turnedCapBoundary j)) ≫
        overlapReversalMap (j + 1)) ≫ u = i ≫ Functor.whiskerLeft (forgetLast (j + 2))
          (Functor.whiskerLeft (revIndex (Fin.last (j + 1))) (turnedCap j)) ≫
        upperReversalMap (j + 1) := by
    rw [Category.assoc, ← overlapReversalMap_homOfLE, ← Functor.whiskerLeft_comp_assoc,
      ← Functor.whiskerLeft_comp, turnedCapBoundary_comp, Functor.whiskerLeft_comp,
      Functor.whiskerLeft_comp_assoc]
  rw [← cancel_mono (u.app d), Category.assoc, ← NatTrans.comp_app, turnedOverlapPath_comp,
    ← NatTrans.comp_app, e, NatTrans.comp_app, ← Category.assoc]
  exact (congrArg (· ≫ Hk.app d) (SSet.ι₁_comp (i.app d))).trans
    ((Category.assoc _ _ _).trans (congrArg (i.app d ≫ ·) (ι₁_turnedUpperPath d)))

/-- The upper path, among bordisms with frames. -/
theorem turnedUpperPath_ι :
    turnedUpperPath j ≫ (upperBase (j + 1)).ι =
      shearedUpperPath j ≫ Functor.whiskerLeft (forgetLast (j + 2)) (halfSub (j + 1) 1).ι ≫
        suspension ≫ (framesIso (j + 1 + 1 + 1)).hom ≫ turnFrames (j + 1) := by
  have e' : upperImage (j + 1) ≫ (halfSub (j + 1) 1).ι =
      Functor.whiskerLeft (revIndex (Fin.last (j + 1))) (halfSub (j + 1) (-1)).ι ≫
        upperImageMap (j + 1) := rfl
  have e : (Functor.whiskerLeft (revIndex (Fin.last (j + 1))) (turnedHemispherePath j) ≫
        wallImageHalf (j + 1)) ≫ (slicedWallSubOn _).ι =
      ((Functor.whiskerLeft (revIndex (Fin.last (j + 1))) (shearedLowerPath j) ≫
        upperImage (j + 1)) ≫ (halfSub (j + 1) 1).ι) ≫ turnSliced (j + 1) := by
    simp only [Category.assoc]
    rw [wallImageHalf_ι, reassoc_of% e', turnSliced_upperImageMap,
      ← Functor.whiskerLeft_comp_assoc, turnedHemispherePath_ι]
    simp only [Functor.whiskerLeft_comp, Category.assoc]
  rw [turnedUpperPath, Category.assoc, wallProduct_ι, ← Functor.whiskerLeft_comp_assoc, e,
    Functor.whiskerLeft_comp, Functor.whiskerLeft_comp, Category.assoc, Category.assoc,
    suspension_turnFrames]
  rfl

/-- The start of the lower path, among bordisms with frames. -/
theorem turnedLowerStart_ι :
    turnedLowerStart j ≫ (lowerBase (j + 1)).ι =
      Functor.whiskerLeft (forgetLast (j + 2)) (shearedLowerStart j) ≫
        Functor.whiskerLeft (forgetLast (j + 2)) (halfSub (j + 1) (-1)).ι ≫
          suspension ≫ (framesIso (j + 1 + 1 + 1)).hom ≫ turnFrames (j + 1) := by
  have e : (insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) :
      forgetLast (j + 2) ⋙ (part (cubeCorner j)).toDiagram ⟶ _) =
    Functor.whiskerLeft (forgetLast (j + 2))
      (insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌)) := rfl
  have el : lowerProduct (j + 1) ≫ (lowerBase (j + 1)).ι =
      Functor.whiskerLeft (forgetLast (j + 2)) (slicedWallSubOn _).ι ≫ suspension ≫
        (framesIso (j + 1 + 1 + 1)).hom := rfl
  rw [turnedLowerStart, turnedLowerPath, Category.assoc, Category.assoc, el, e,
    shearedLowerStart, ← Functor.whiskerLeft_comp_assoc _ (turnedHemispherePath j),
    turnedHemispherePath_ι, Functor.whiskerLeft_comp, Functor.whiskerLeft_comp,
    Functor.whiskerLeft_comp, Category.assoc, Category.assoc, Category.assoc,
    suspension_turnFrames]

/-- The turned hemispheres over the boundary are those hemispheres turned. -/
theorem turnedHemisphereBoundaryPath_ι :
    turnedHemisphereBoundaryPath j ≫ (halvesOverlap (j + 1)).ι =
      shearedLowerBoundaryPath j ≫ (overlapSub (j + 1)).ι ≫ turnSliced (j + 1) :=
  rfl

/-- The start of the path in the overlap, among bordisms with frames. -/
theorem turnedOverlapStart_ι :
    turnedOverlapStart j ≫ Sub.homOfLE overlapBase_le_lowerBase ≫ (lowerBase (j + 1)).ι =
      shearedUpperBoundaryStart j ≫ Functor.whiskerLeft (forgetLast (j + 2))
        (Sub.homOfLE (overlapSub_le (n := j + 1) (ε := -1)) ≫ (halfSub (j + 1) (-1)).ι) ≫
          suspension ≫ (framesIso (j + 1 + 1 + 1)).hom ≫ turnFrames (j + 1) := by
  have e : (insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) :
      forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙
        (part (cubeCornerBoundary j)).toDiagram ⟶ _) =
    Functor.whiskerLeft (forgetLast (j + 2)) (Functor.whiskerLeft (revIndex (Fin.last (j + 1)))
      (insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌))) := rfl
  have el : wallProduct (InBothHalves (k := j + 1)) ≫ Sub.homOfLE overlapBase_le_lowerBase ≫
      (lowerBase (j + 1)).ι = Functor.whiskerLeft (forgetLast (j + 2)) (slicedWallSubOn _).ι ≫
        suspension ≫ (framesIso (j + 1 + 1 + 1)).hom := rfl
  have ei : wallImageBoth (j + 1) ≫ (slicedWallSubOn _).ι =
      Functor.whiskerLeft (revIndex (Fin.last (j + 1))) (halvesOverlap (j + 1)).ι ≫
        wallImageMap (j + 1) := rfl
  have eu : upperOverlapImage (j + 1) ≫ Sub.homOfLE (overlapSub_le (n := j + 1) (ε := -1)) ≫
      (halfSub (j + 1) (-1)).ι = Functor.whiskerLeft (revIndex (Fin.last (j + 1)))
        (overlapSub (j + 1)).ι ≫ upperImageMap (j + 1) := rfl
  rw [turnedOverlapStart, turnedOverlapPath, shearedUpperBoundaryStart, shearedLowerBoundaryStart,
    Category.assoc, Category.assoc, el, e, ← suspension_turnFrames]
  simp only [← Functor.whiskerLeft_comp_assoc, Category.assoc]
  refine congrArg (fun f ↦ Functor.whiskerLeft (forgetLast (j + 2)) f ≫ suspension ≫
    (framesIso (j + 1 + 1 + 1)).hom) ?_
  rw [ei, reassoc_of% eu, turnSliced_upperImageMap]
  simp only [Category.assoc, ← Functor.whiskerLeft_comp_assoc, turnedHemisphereBoundaryPath_ι]

/-- **The common top of the two paths at the start.** -/
theorem turnedOverlapStart_topPoint :
    ((turnedOverlapStart j ≫ Sub.homOfLE overlapBase_le_lowerBase).app
        ((appendLast (j + 2)).obj ((lastTwo j).obj (Local.Index.mk 1
          (CobordismLow.DimensionTwo.DualPart.cellIndex 2 0))))).app (op ⦋0⦌) (topPoint j) =
      ((turnedLowerStart j).app _).app (op ⦋0⦌) (((Functor.whiskerLeft (forgetLast (j + 2))
        (Sub.homOfLE (part_mono (cubeCornerBoundary_le j)))).app _).app (op ⦋0⦌)
          (topPoint j)) := by
  let X : Local.Index (j + 3) := (appendLast (j + 2)).obj ((lastTwo j).obj
    (Local.Index.mk 1 (CobordismLow.DimensionTwo.DualPart.cellIndex 2 0)))
  let T := Functor.whiskerLeft (forgetLast (j + 2)) (halfSub (j + 1) (-1)).ι ≫ suspension ≫
    (framesIso (j + 1 + 1 + 1)).hom ≫ turnFrames (j + 1)
  have e₁ : (turnedOverlapStart j ≫ Sub.homOfLE overlapBase_le_lowerBase) ≫
      (lowerBase (j + 1)).ι = (shearedUpperBoundaryStart j ≫
        Functor.whiskerLeft (forgetLast (j + 2))
          (Sub.homOfLE (overlapSub_le (n := j + 1) (ε := -1)))) ≫ T := by
    rw [Category.assoc, turnedOverlapStart_ι, Functor.whiskerLeft_comp]
    simp only [Category.assoc, T]
  refine Subtype.ext ?_
  refine (val_app_of_comp_ι e₁ (d := X) (L := op ⦋0⦌) (topPoint j)).trans ?_
  refine Eq.trans ?_ (val_app_of_comp_ι (turnedLowerStart_ι (j := j)) (d := X) (L := op ⦋0⦌)
    _).symm
  exact congrArg ((T.app X).app (op ⦋0⦌)) shearedUpperBoundaryStart_topPoint

/-- **The upper path starts at the right short edge of the turned sides.** -/
theorem ι₀_reversedCube_turnedUpperPath
    {c : corep (cubeCell (j + 1)) ⟶ (part (cubeCorner j)).toDiagram}
    (hc : c ≫ (part (cubeCorner j)).ι = cornerCube j) (d : Local.Index (j + 3)) :
    SSet.ι₀ ≫ (Functor.whiskerRight (Functor.whiskerLeft (forgetLast (j + 2)) (reversedCube c)) _ ≫
      turnedUpperPath j).app d = (turnedRightSide j).app d := by
  have hr : turnedRightSide j ≫ (upperBase (j + 1)).ι =
      rightSide (isUpperRight_shearedSides (j := j)) ≫ Functor.whiskerLeft (forgetLast (j + 2))
        (halfSub (j + 1) 1).ι ≫ suspension ≫ (framesIso (j + 1 + 1 + 1)).hom ≫
          turnFrames (j + 1) := by
    rw [← suspension_turnFrames]
    rfl
  rw [← cancel_mono ((upperBase (j + 1)).ι.app d), Category.assoc, ← NatTrans.comp_app,
    ← NatTrans.comp_app, Category.assoc, turnedUpperPath_ι, hr,
    ← Category.assoc _ (shearedUpperPath j), NatTrans.comp_app, ← Category.assoc,
    ι₀_reversedCube_shearedUpperPath hc]
  rfl

/-- **The left short edge of the turned sides is the square at the start of the lower path.** -/
theorem leftEdgePoint_turnedLowerStart :
    ((lowerBase (j + 1)).toDiagram.map (eqToHom (planarIndex j))).app (op ⦋0⦌)
        (((turnedLeftSide j).app _).app (op ⦋0⦌) (leftEdgePoint (j + 1))) =
      ((turnedLowerStart j).app _).app (op ⦋0⦌) (boxPoint j) := by
  let T := Functor.whiskerLeft (forgetLast (j + 2)) (halfSub (j + 1) (-1)).ι ≫ suspension ≫
    (framesIso (j + 1 + 1 + 1)).hom ≫ turnFrames (j + 1)
  have hl : turnedLeftSide j ≫ (lowerBase (j + 1)).ι =
      lowerSide (isLowerLeft_shearedSides (j := j)) ≫ T := by
    simp only [T]
    rw [← suspension_turnFrames]
    rfl
  have hn := ConcreteCategory.congr_hom (NatTrans.congr_app (T.naturality
    (eqToHom (planarIndex j))) (op ⦋0⦌))
      (((lowerSide (isLowerLeft_shearedSides (j := j))).app _).app (op ⦋0⦌)
        (leftEdgePoint (j + 1)))
  refine Subtype.ext ?_
  rw [val_app_of_comp_ι (turnedLowerStart_ι (j := j)), ← lowerSide_shearedSides_eq_boxPoint]
  refine Eq.trans ?_ hn.symm
  exact congrArg (((fieldBord (frameType (j + 1 + 1 + 1) (j + 1 + 1 + 1))).map
    (eqToHom (planarIndex j))).app (op ⦋0⦌)) (val_app_of_comp_ι hl (leftEdgePoint (j + 1)))

end CobordismProgram.Walls
