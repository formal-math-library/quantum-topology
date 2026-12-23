import Canon.CobordismGeneral.Generation.Proofs.Exports.CornerTurn
import Canon.CobordismGeneral.Values.Proofs.Cap.Supplies
import Canon.CobordismGeneral.Values.Proofs.Forced.MirroredMember

/-!
# The corner of a configuration read backwards, in the last two directions

A map out of the configuration times the cube into a diagram read backwards in the direction
before the last gives, along the turn of the corner, a map out of the corner into the diagram.  In
the last two directions this is the shifted corner of the mirrored reading.  So two such maps whose
corners are joined force the hypothesis on the corners of forced counits.

## Main definitions

* `CobordismGeneral.Generation.turnedReading`: the corner of a map read backwards.

## Main results

* `cornerShift_mirroredReading`, `π₀_mk_cornerShift_mirroredReading`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismLow
open CobordismGeneral.Values (revIndex revIndexInvolution lastTwo cubeUnit cubeAll prefixHom
  cubePart cubePartMap toLastTwo mirrorRegion cornerShift mirroredReading shiftIndex revMap)
open Canon (mapSpace)

noncomputable section

namespace CobordismGeneral.Generation

variable {j : ℕ} {Y : Local.Diagram (j + 2)}

/-- **The corner of a map into a diagram read backwards**, along the turn of the corner. -/
def turnedReading (M : (Local.part (cubeRegion j)).toDiagram ⟶ revIndex (cutDir j) ⋙ Y) :
    (Local.part (cubeCorner j)).toDiagram ⟶ Y :=
  turnCorner j ≫ Functor.whiskerLeft (revIndex (cutDir j))
      (Local.Sub.homOfLE (Local.part_mono (cubeCorner_le_region j)) ≫ M) ≫
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (revIndexInvolution (cutDir j)).hom Y ≫
      (Functor.leftUnitor Y).hom

/-- Its values are those of the map at the face listed backwards. -/
theorem turnedReading_app (M : (Local.part (cubeRegion j)).toDiagram ⟶ revIndex (cutDir j) ⋙ Y)
    {d : Local.Index (j + 2)} {l : SimplexCategoryᵒᵖ}
    (z : ((Local.part (cubeCorner j)).toDiagram.obj d).obj l) :
    ((turnedReading M).app d).app l z =
      (M.app d).app l ⟨turnPair j z.1, cubeCorner_le_region j (face_turn_mem_cubeCorner z.1 z.2)⟩ :=
  (congrArg (fun f : Y.obj d ⟶ Y.obj d ↦ f.app l ((M.app d).app l
      ⟨turnPair j z.1, cubeCorner_le_region j (face_turn_mem_cubeCorner z.1 z.2)⟩))
    (Y.map_id d)).trans rfl

/-- The cube times a part sends a face to that face with the cube in front. -/
theorem cubeUnit_cubeAll_val (t : LowerSet (Local.Face 1 Local.pairIndex)) (j : ℕ)
    (d : Local.Index 2) (l : SimplexCategoryᵒᵖ) (z : ((Local.part t).toDiagram.obj d).obj l) :
    (((cubeAll t j).app ((lastTwo j).obj d)).app l
      (((cubeUnit j (Local.part t).toDiagram).app d).app l z)).1 = prefixHom j z.1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact Prod.ext (congrArg Prod.fst ih :) (Quiver.Hom.unop_inj (funext fun i ↦ by
      induction i using Fin.cases with
      | zero => rfl
      | succ i => exact congrFun (congrArg (fun f ↦ f.2.unop) ih) i))

/-- In two directions the turn is the shift of the cuts, read backwards. -/
theorem turnPair_zero {d : Local.Index 2} (z : Local.Index.mk 1 (cubePairIndex 0) ⟶ d) :
    turnPair 0 z = (revIndex (0 : Fin 2)).map (shiftIndex ≫ z) := by
  rw [Functor.map_comp]
  refine congrArg (· ≫ (revIndex (0 : Fin 2)).map z)
    (Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ SimplexCategory.Hom.ext _ _ ?_)))
  fin_cases i
  · exact OrderHom.ext _ _ (funext fun x ↦ by
      revert x
      decide)
  · rfl

/-- The turn commutes with putting the cube in front. -/
theorem turnPair_prefixHom (j : ℕ) {d : Local.Index 2}
    (z : Local.Index.mk 1 (cubePairIndex 0) ⟶ d) :
    turnPair j (prefixHom j z) = prefixHom j (turnPair 0 z) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    refine Prod.ext (congrArg Prod.fst ih :) (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    induction i using Fin.cases with
    | zero =>
      change revMap (cutDir (j + 1)) _ 0 ≫ SimplexCategory.Hom.mk (turnVertices (j + 1) 0) = _
      rw [Values.revMap_of_ne _ _ (by simp [Fin.ext_iff])]
      rfl
    | succ i =>
      refine Eq.trans ?_ (congrFun (congrArg (fun f ↦ f.2.unop) ih) i)
      refine congrArg
        (fun f : (((lastTwo j).obj d).2.unop i ⟶ cubePairIndex j i) ↦
          f ≫ (SimplexCategory.Hom.mk (turnVertices j i) : cubePairIndex j i ⟶ cubePairIndex j i))
        (if_congr ⟨fun e ↦ Fin.ext ?_, fun e ↦ Fin.ext ?_⟩ rfl rfl)
      all_goals
        have := congrArg Fin.val e
        simp at this ⊢
        omega

/-- **The shifted corner of the mirrored reading is the corner read backwards.** -/
theorem cornerShift_mirroredReading
    (M : (Local.part (cubeRegion j)).toDiagram ⟶ revIndex (cutDir j) ⋙ Y) :
    cornerShift ≫ mirroredReading (cubeAll Local.pairRegion j ≫ M) =
      toLastTwo j (cubeAll Local.pairCorner j ≫ turnedReading M) := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  change (M.app ((lastTwo j).obj d)).app l
      (((cubeAll Local.pairRegion j).app ((lastTwo j).obj d)).app l
        (((cubeUnit j (Local.part Local.pairRegion).toDiagram).app d).app l
          ⟨(revIndex (0 : Fin 2)).map (shiftIndex ≫ z.1),
            Values.face_revIndex_map_mem _ (Values.face_shiftIndex_comp_mem z.1 z.2)⟩)) =
    ((turnedReading M).app ((lastTwo j).obj d)).app l
      (((cubeAll Local.pairCorner j).app ((lastTwo j).obj d)).app l
        (((cubeUnit j (Local.part Local.pairCorner).toDiagram).app d).app l z))
  refine Eq.trans ?_ (turnedReading_app M _).symm
  refine congrArg ((M.app ((lastTwo j).obj d)).app l) (Subtype.ext ?_)
  refine ((cubeUnit_cubeAll_val Local.pairRegion j d l _).trans ?_).trans
    (congrArg (turnPair j) (cubeUnit_cubeAll_val Local.pairCorner j d l z).symm)
  exact ((turnPair_prefixHom j z.1).trans (congrArg (prefixHom j) (turnPair_zero z.1))).symm

/-- The cubes over parts are natural. -/
theorem cubePartMap_cubeAll {s t : LowerSet (Local.Face 1 Local.pairIndex)} (h : s ≤ t) (j : ℕ) :
    cubePartMap j h ≫ cubeAll t j =
      cubeAll s j ≫ Local.Sub.homOfLE (Local.part_mono (cubeFaces_mono j h)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (Values.extrude (.mk 1) (j + 2)).map (cubePartMap j h) ≫
        (Values.extrude (.mk 1) (j + 2)).map (cubeAll t j) ≫ Values.consPart j t =
      ((Values.extrude (.mk 1) (j + 2)).map (cubeAll s j) ≫ Values.consPart j s) ≫ _
    rw [← Functor.map_comp_assoc, ih, Functor.map_comp, Category.assoc,
      Category.assoc]
    exact congrArg (_ ≫ ·) ((cancel_mono (Local.part (cubeFaces (j + 1) t)).ι).1 rfl)

/-- **Joined maps out of a part give joined readings in the last two directions.** -/
theorem π₀_mk_toLastTwo_congr {s : LowerSet (Local.Face 1 Local.pairIndex)}
    {O : Local.Diagram (j + 2)} (q : cubePart j s ⟶ O) {v v' : O ⟶ Y}
    (h : SSet.π₀.mk (mapSpace.ofHom v) = SSet.π₀.mk (mapSpace.ofHom v')) :
    SSet.π₀.mk (mapSpace.ofHom (toLastTwo j (q ≫ v))) =
      SSet.π₀.mk (mapSpace.ofHom (toLastTwo j (q ≫ v'))) := by
  have e : ∀ v : O ⟶ Y,
      (mapSpace.precomp q Y ≫ Values.readPart j s Y).app (op ⦋0⦌) (mapSpace.ofHom v) =
        mapSpace.ofHom (toLastTwo j (q ≫ v)) := fun v ↦ by
    rw [NatTrans.comp_app_apply, mapSpace.precomp_ofHom]
    exact Values.cubeTwoMaps_ofHom _
  have h' := congrArg (SSet.mapπ₀ (mapSpace.precomp q Y ≫ Values.readPart j s Y)) h
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, e, e] at h'

/-- **Joined corners give the hypothesis of forced counits.** -/
theorem π₀_mk_cornerShift_mirroredReading
    (M : (Local.part (cubeRegion j)).toDiagram ⟶ Y)
    (M' : (Local.part (cubeRegion j)).toDiagram ⟶ revIndex (cutDir j) ⋙ Y)
    (h : SSet.π₀.mk (mapSpace.ofHom (turnedReading M')) = SSet.π₀.mk (mapSpace.ofHom
      (Local.Sub.homOfLE (Local.part_mono (cubeCorner_le_region j)) ≫ M))) :
    SSet.π₀.mk (mapSpace.ofHom (cornerShift ≫ mirroredReading (cubeAll Local.pairRegion j ≫ M'))) =
      SSet.π₀.mk (mapSpace.ofHom (Local.Sub.homOfLE (Local.part_mono (Local.pairCorner_le_old.trans
        (Local.pairOld_le.trans Local.pairCell_le))) ≫
          toLastTwo j (cubeAll Local.pairRegion j ≫ M))) := by
  rw [cornerShift_mirroredReading]
  refine (π₀_mk_toLastTwo_congr (cubeAll Local.pairCorner j) h).trans
    (congrArg (fun t ↦ SSet.π₀.mk (mapSpace.ofHom t)) ?_)
  have hle : Local.pairCorner ≤ Local.pairRegion :=
    Local.pairCorner_le_old.trans (Local.pairOld_le.trans Local.pairCell_le)
  refine (congrArg (toLastTwo j)
    (((Category.assoc _ _ M).symm.trans (congrArg (· ≫ M) (cubePartMap_cubeAll hle j).symm)).trans
      (Category.assoc _ _ M))).trans ?_
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  refine congrArg ((M.app ((lastTwo j).obj d)).app l) ?_
  exact Subtype.ext ((congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app
    (NatTrans.congr_app (cubePartMap_cubeAll hle j) ((lastTwo j).obj d)) l) _)).trans
      ((cubeUnit_cubeAll_val Local.pairCorner j d l z).trans
        (cubeUnit_cubeAll_val Local.pairRegion j d l
          (((Local.Sub.homOfLE (Local.part_mono hle)).app d).app l z)).symm))

end CobordismGeneral.Generation
