import Canon.CobordismGeneral.Values.Proofs.CapBoundary.ShearedSquare
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.ShearedUpper
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.UpperShear
import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.CapElements
import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.ShearedSides

/-!
# The start of the sheared caps and the sides

At the start of its path the sheared hemisphere is, on the square of the corner times the cube,
the sheared start of the lower hemisphere.  The left short edge of the sheared sides is the same,
and its upper image is the right short edge: so the path of lower caps starts at the left part of
the sides and its upper image at the right one.

## Main definitions

* `CobordismGeneral.Values.shearedLower j`: the sheared start of the lower hemisphere.

## Main results

* `CobordismGeneral.Values.upperImage_shearedLower`: its upper image.
* `CobordismGeneral.Values.lowerSide_shearedSides_leftEdgePoint`: the left short edge.
* `CobordismGeneral.Values.lowerSide_shearedSides_eq_boxPoint`: it is the square at the start.
* `CobordismGeneral.Values.ι₀_reversedCube_shearedUpperPath`: the upper image starts at the
  right side.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Canon.Bordism HigherCat CobordismLow
open CobordismLow.Local (part part_mono face corep cornerLeft_le cornerSides_le)
open CobordismLow.Opens (fieldBord fieldBord_map_apply)
open CobordismLow.Slices (elementMap elementMap_app_id)
open CobordismLow.Sites (intervalReading)
open CobordismGeneral.Slices (forgetLast appendLast slicedType)
open CobordismGeneral.Generation (cubeWith_mono cubeCorner cubeIndex cubeBox cornerCube
  prefixIndex prefixVertices lastFace cubePairIndex)

noncomputable section

namespace CobordismGeneral.Values

variable {j : ℕ}

variable (j) in
/-- **The sheared start of the lower hemisphere.** -/
def shearedLower : ((halfSub (j + 1) (-1)).toDiagram.obj (cubeCell (j + 1))) _⦋0⦌ :=
  ⟨liftStructured (hemisphereMember (ContinuousMap.const _ 0))
      (isLiftable_hemisphereMember (abs_halfShear_lt 0) (ContinuousMap.const _ 0)),
    fun p ↦ value_hemisphereMember_mem (ContinuousMap.const _ 0)
      ⟨_, ((mem_total_liftFamily
        (isLiftable_hemisphereMember (j := j) (abs_halfShear_lt 0) _)).1 p.2).1⟩⟩

/-- **Its upper image is the sheared start of the upper hemisphere.** -/
theorem upperImage_shearedLower :
    ((upperImage (j + 1)).app (cubeCell (j + 1))).app (op ⦋0⦌) (shearedLower j) =
      shearedUpper j := by
  refine Subtype.ext ?_
  change ((upperImageMap (j + 1)).app (cubeCell (j + 1))).app (op ⦋0⦌) (shearedLower j).1 = _
  exact upperImageMap_hemisphereMember (a := ⦋0⦌) (ContinuousMap.const _ 0) (c := halfShear 0)
    (isLiftable_hemisphereMember (abs_halfShear_lt 0) _)
    (isLiftable_upperMember (abs_halfShear_lt 0) _)

/-! ### The left short edge of the sides -/

/-- The vertices of the left short edge on the cut are those below the middle. -/
theorem prefixMap_leftEdgeVertices (n : ℕ) : ∀ (i : Fin (n + 1))
    (x : Fin ((prefixIndex n CobordismLow.Slices.edgeIndex i.castSucc).len + 1)),
    ((prefixMap (fun i ↦ CobordismLow.Slices.clipTop.2.unop i) n i.castSucc).toOrderHom
        (prefixVertices n leftEdgeVertices i.castSucc x) : ℕ) = x := by
  induction n with
  | zero => decide
  | succ n ih =>
    intro i
    induction i using Fin.cases with
    | zero => exact fun _ ↦ rfl
    | succ i => exact ih i

/-- **On the left short edge the sheared sphere is the sheared lower hemisphere.** -/
theorem map_shearedVertex_leftEdge :
    ((forgetLast (j + 2) ⋙ fieldBord (slicedType (j + 2))).map (cubeClip (j + 1) ≫
        Local.faceHom (prefixVertices (j + 1) leftEdgeVertices)
          (Function.Embedding.refl (Fin 1)))).app (op ⦋0⦌) (shearedVertex j) =
      ((fieldBord (slicedType (j + 2))).map
        (initRead (r := 1) (prefixIndex_edgeIndex_castSucc (j + 1)))).app (op ⦋0⦌)
          (shearedLower j).1 := by
  obtain ⟨hφ, hx⟩ := initRead_spec (r := 1) (prefixIndex_edgeIndex_castSucc (j + 1))
  refine (map_shearedCut _ _).trans (Eq.trans ?_ (fieldBord_map_apply _ _).symm)
  refine Eq.trans ?_ (((congrArg (fun σ ↦ StructuredFamily.reindex σ _ _ _)
    (shearedSphere_reindex_lowerMaps (abs_halfShear_lt 0)).symm)).trans
      (StructuredFamily.reindex_reindex _ _ _ _ _ _ _)).symm
  congr 1
  · funext γ
    rw [hφ]
    exact congrFun (toFun_cubeClip_faceHom (n := j + 1)) γ
  · funext r
    refine OrderHom.ext _ _ (funext fun x ↦ Fin.ext ?_)
    exact (cutMaps_cubeClip _ r x).trans
      ((prefixMap_leftEdgeVertices (j + 1) r x).trans (hx r x).symm)

/-- **The left short edge of the sheared sides**, read at a transport. -/
theorem lowerSide_shearedSides_leftEdgePoint {D : Local.Index (j + 3)}
    (p : (lastTwo (j + 1)).obj (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0)) = D)
    (e : cubeCell (j + 1) = (forgetLast (j + 2)).obj D) :
    ((halfDiagram (j + 1) (-1)).map (eqToHom p)).app (op ⦋0⦌)
        (((lowerSide (isLowerLeft_shearedSides (j := j))).app _).app (op ⦋0⦌)
          (leftEdgePoint (j + 1))) =
      ((halfSub (j + 1) (-1)).toDiagram.map (eqToHom e)).app (op ⦋0⦌) (shearedLower j) := by
  subst p
  obtain ⟨e₁, hz⟩ := leftEdgePoint_val (j + 1)
  let D := (lastTwo (j + 1)).obj (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0))
  let z : Local.Index.mk 1 (cubePairIndex (j + 1)) ⟶ D := (leftEdgePoint (j + 1)).1
  have htop : IsTopFace (j + 1) (face z) := fun w hw ↦ by
    rw [show z = _ from hz, Local.face_faceHom_comp, Generation.lastFace_embFace] at hw
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hw
    exact (by decide : ∀ x : Fin 1, (![1] : Fin 1 → Fin 3) x = 1) x
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  refine Subtype.ext ((val_lowerSide_app (isLowerLeft_shearedSides (j := j)) _).trans ?_)
  rw [shearedSides, homOfLE_comp_vertexSides_app]
  unfold cubeSidesValue
  rw [if_pos htop, SSet.const_comp]
  refine (HigherCat.const_app_vertex _ _).trans ?_
  change ((forgetLast (j + 2) ⋙ fieldBord (slicedType (j + 2))).map (cubeClip (j + 1) ≫ z)).app
      (op ⦋0⦌) (shearedVertex j) =
    ((fieldBord (slicedType (j + 2))).map (eqToHom e)).app (op ⦋0⦌) (shearedLower j).1
  rw [show z = _ from hz, ← Category.assoc, Functor.map_comp, NatTrans.comp_app_apply,
    map_shearedVertex_leftEdge]
  change ((fieldBord (slicedType (j + 2))).map ((forgetLast (j + 2)).map (eqToHom e₁))).app (op ⦋0⦌)
      (((fieldBord (slicedType (j + 2))).map (initRead (r := 1) _)).app (op ⦋0⦌)
        (shearedLower j).1) = _
  rw [← NatTrans.comp_app_apply, ← Functor.map_comp, initRead, eqToHom_map, eqToHom_trans]

/-! ### The start of the path on the square -/

/-- **At the start, on the square, it is the sheared lower hemisphere.** -/
theorem start_squareHom (hz : face (squareHom j) ∈ cubeCorner j) :
    ((shearedLowerStart j).app (cubeCell (j + 1))).app (op ⦋0⦌)
        (⟨squareHom j, hz⟩ : ((part (cubeCorner j)).toDiagram.obj (cubeCell (j + 1))) _⦋0⦌) =
      shearedLower j := by
  rw [← ι₀_shearedLowerPath]
  refine Subtype.ext ?_
  exact (shearedFamily_congr rfl (congrArg hemisphereMember intervalReading_read.1) hz hz
    (isCapLike_hemisphereMember _) (isCapLike_hemisphereMember _)).trans
      (shearedFamily_square hz _ _)

/-- **The left short edge of the sides is the square at the start.** -/
theorem lowerSide_shearedSides_eq_boxPoint :
    ((halfDiagram (j + 1) (-1)).map (eqToHom (planarIndex j))).app (op ⦋0⦌)
        (((lowerSide (isLowerLeft_shearedSides (j := j))).app _).app (op ⦋0⦌)
          (leftEdgePoint (j + 1))) =
      ((Functor.whiskerLeft (forgetLast (j + 2)) (shearedLowerStart j)).app _).app (op ⦋0⦌)
        (boxPoint j) := by
  obtain ⟨e, he⟩ := boxPoint_val j
  rw [lowerSide_shearedSides_leftEdgePoint (planarIndex j) e]
  have hz : face (squareHom j) ∈ cubeCorner j := by
    have key : ∀ {D : Local.Index (j + 2)} (e : cubeCell (j + 1) = D),
        face (squareHom j ≫ eqToHom e) ∈ cubeCorner j → face (squareHom j) ∈ cubeCorner j :=
      fun e h ↦ by
        subst e
        rwa [eqToHom_refl, Category.comp_id] at h
    exact key e (he ▸ (boxPoint j).2)
  refine Eq.trans ?_ (congrArg (((shearedLowerStart j).app _).app (op ⦋0⦌)) (Subtype.ext he :
    boxPoint j = ((part (cubeCorner j)).toDiagram.map (eqToHom e)).app (op ⦋0⦌)
      (⟨squareHom j, hz⟩ :
        ((part (cubeCorner j)).toDiagram.obj (cubeCell (j + 1))) _⦋0⦌))).symm
  refine Eq.trans ?_
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      ((shearedLowerStart j).naturality (eqToHom e)) (op ⦋0⦌)) _).symm
  exact congrArg (((halfSub (j + 1) (-1)).toDiagram.map (eqToHom e)).app (op ⦋0⦌))
    (start_squareHom hz).symm

/-- The cube in the start is the sheared lower hemisphere. -/
theorem cornerCube_start {k : corep (cubeCell (j + 1)) ⟶ (part (cubeCorner j)).toDiagram}
    (hk : k ≫ (part (cubeCorner j)).ι = cornerCube j) :
    k ≫ shearedLowerStart j = elementMap (shearedLower j) := by
  refine Local.corep_hom_ext ?_
  rw [elementMap_app_id]
  have hv : (((k.app (cubeCell (j + 1))).app (op ⦋0⦌) (𝟙 _)).1 : _) = squareHom j :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hk _) (op ⦋0⦌)) _).trans
      (Category.comp_id (squareHom j) :)
  have hz : face (squareHom j) ∈ cubeCorner j := hv ▸ ((k.app _).app (op ⦋0⦌) (𝟙 _)).2
  refine (congrArg (((shearedLowerStart j).app _).app (op ⦋0⦌)) (Subtype.ext hv :
    (k.app (cubeCell (j + 1))).app (op ⦋0⦌) (𝟙 _) =
      (⟨squareHom j, hz⟩ :
        ((part (cubeCorner j)).toDiagram.obj (cubeCell (j + 1))) _⦋0⦌))).trans ?_
  exact start_squareHom hz

/-- **The upper image starts on the cube at the right side of the sheared sides.** -/
theorem ι₀_reversedCube_shearedUpperPath
    {k : corep (cubeCell (j + 1)) ⟶ (part (cubeCorner j)).toDiagram}
    (hk : k ≫ (part (cubeCorner j)).ι = cornerCube j) (d : Local.Index (j + 3)) :
    SSet.ι₀ ≫ (Functor.whiskerRight
        (Functor.whiskerLeft (forgetLast (j + 2)) (reversedCube k)) _ ≫
        shearedUpperPath j).app d =
      (rightSide (isUpperRight_shearedSides (j := j))).app d := by
  rw [rightSide_shearedSides, ← upperImage_shearedLower]
  exact ι₀_revCell_upperPath ι₀_shearedLowerPath (cornerCube_start hk) d

end CobordismGeneral.Values
