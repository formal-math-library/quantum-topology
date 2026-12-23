import Canon.CobordismGeneral.Generation.Proofs.Cap.Cap
import Canon.CobordismProgram.Wall.Proofs.Collar.StepsLocal
import Canon.CobordismProgram.Wall.Proofs.Models.WallPairClasses
import Canon.CobordismProgram.Wall.Proofs.Transfer.CapAttached

/-!
# The cap on the wall

The cap on the wall is the old data of the configuration on the wall of indices zero and one, at
the framing of the hyperplane by the first vector, on the corner times the cube.  It is the cap of
all framings pulled back along the arctangent, so over the boundary of the corner it has no
critical points and on the square of the corner it starts the path lowering the corner on the wall.
So it is attached.

## Main definitions

* `CobordismProgram.Collar.wallCap`, `wallCapBoundary`.

## Main results

* `CobordismProgram.Collar.wallCap_start`: the cap on the square of the corner.
* `CobordismProgram.Collar.exists_attached_wallCap`: the cap is attached.
-/

open CategoryTheory MonoidalCategory Limits Simplicial Opposite Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (Sub Index IsLocal corep part part_mono insertParam)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (singReading intervalReading)
open CobordismGeneral (labelType)
open CobordismGeneral.Values (coordinateFraming)
open CobordismGeneral.Generation (cubeIndex cubeRegion cubeOld cubeCorner cubeCornerBoundary
  cubeCornerBoundary_le cubeCorner_le_old cubeOld_le cubeCell_le cornerCube cornerPath
  pairFamilies framingSimplices IsProfileModel)
open CobordismProgram.Relative (WallFramingSpace wallFramingEquiv)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Collar

variable (j : ℕ)

/-- The framing of the hyperplane by the first vector, as a parameter on the wall. -/
def wallCoordinate : (wallSimplices j 0) _⦋0⦌ :=
  (TopCat.toSSet.map (TopCat.isoOfHomeo (wallFramingEquiv 1 (j + 1))).hom).app (op ⦋0⦌)
    (coordinateFraming (n := j + 1) (k := 1) (Nat.le_add_left 1 j))

/-- Among all framings it is the framing by the first vector. -/
theorem framingsOfWall_wallCoordinate :
    (framingsOfWall j 0).app (op ⦋0⦌) (wallCoordinate j) =
      coordinateFraming (n := j + 2) (k := 1) (Nat.le_add_left 1 (j + 1)) := by
  refine TopCat.toSSetObj₀Equiv.injective (Subtype.ext (funext fun i ↦ funext fun a ↦ ?_))
  change (wallFramingEquiv 1 (j + 1) ⟨CobordismGeneral.Values.coordinateTuple _,
      CobordismGeneral.Values.coordinateTuple_mem (Nat.le_add_left 1 j)⟩).1 i a =
    CobordismGeneral.Values.coordinateTuple (Nat.le_add_left 1 (j + 1)) i a
  induction a using Fin.lastCases with
  | last =>
    simp [wallFramingEquiv, CobordismGeneral.Values.coordinateTuple, Fin.ext_iff]
  | cast a =>
    simp only [wallFramingEquiv, CobordismGeneral.Values.coordinateTuple,
      Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, Fin.snoc_castSucc, Pi.single_apply,
      Fin.ext_iff, Fin.val_castSucc,
      Fin.val_castLE]

/-- **The cap on the wall.** -/
def wallCap : (part (cubeCorner j)).toDiagram ⟶ (collarFiltration (j + 1) 1).toDiagram :=
  Sub.homOfLE (part_mono (cubeCorner_le_old j)) ≫
    insertParam (part (cubeOld j)).toDiagram (wallCoordinate j) ≫
      wallPairOldMap j (Nat.le_add_left 1 j)

variable {j}

/-- Its parameters among all framings are the constant ones. -/
theorem framingsOfWall_const (l : SimplexCategoryᵒᵖ) :
    (framingsOfWall j 0).app l
        ((wallSimplices j 0).map (SimplexCategory.const l.unop ⦋0⦌ 0).op (wallCoordinate j)) =
      (framingSimplices 1 (j + 2)).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
        (coordinateFraming (n := j + 2) (k := 1) (Nat.le_add_left 1 (j + 1))) := by
  rw [NatTrans.naturality_apply, framingsOfWall_wallCoordinate]

/-- **Over the boundary of the corner the cap has no critical points on the wall.** -/
theorem wallCap_mem_collarFiltration_zero {d : Index (j + 2)} {l : SimplexCategoryᵒᵖ}
    (z : ((part (cubeCornerBoundary j)).toDiagram.obj d).obj l) :
    (collarFiltration (j + 1) 0).Mem (((Sub.homOfLE (part_mono (cubeCornerBoundary_le j)) ≫
      wallCap j ≫ (collarFiltration (j + 1) 1).ι).app d).app l z) := by
  let y : (((part (cubeRegion j)).toDiagram ⋙ tensorRight (wallSimplices j 0)).obj d).obj l :=
    (((Sub.homOfLE (part_mono ((cubeCornerBoundary_le j).trans ((cubeCorner_le_old j).trans
      ((cubeOld_le j).trans (cubeCell_le j)))))).app d).app l z,
      (wallSimplices j 0).map (SimplexCategory.const l.unop ⦋0⦌ 0).op (wallCoordinate j))
  change (collarFiltration (j + 1) 0).Mem
    (((wallPairFamilies j (Nat.le_add_left 1 j)).app d).app l y)
  refine ⟨fun q _ ↦ wallPairFamilies_data (Nat.le_add_left 1 j)
    (CobordismGeneral.Generation.isOpenCondition_isInFiltration 0).isKernelDetermined y
    (CobordismGeneral.Generation.pairFamilies_mem_filtration_zero_of_corner (spacePair y) z.2) q,
    wallPairFamilies_mem_collarSub j _ y⟩

variable (j)

/-- The boundary of the cap. -/
def wallCapBoundary :
    (part (cubeCornerBoundary j)).toDiagram ⟶ (collarFiltration (j + 1) 0).toDiagram :=
  Sub.lift (Sub.homOfLE (part_mono (cubeCornerBoundary_le j)) ≫ wallCap j ≫
    (collarFiltration (j + 1) 1).ι) _ fun z ↦ wallCap_mem_collarFiltration_zero z

/-- The boundary of the cap is that of the cap. -/
theorem wallCapBoundary_comp :
    wallCapBoundary j ≫ Sub.homOfLE (monotone_collarFiltration zero_le_one) =
      Sub.homOfLE (part_mono (cubeCornerBoundary_le j)) ≫ wallCap j :=
  (cancel_mono (collarFiltration (j + 1) 1).ι).1 rfl

/-- **On the square of the corner the cap starts the path lowering it on the wall.** -/
theorem wallCap_start
    (c : corep (Index.mk 1 (cubeIndex (j + 2))) ⟶ (part (cubeCorner j)).toDiagram)
    (hc : c ≫ (part (cubeCorner j)).ι = cornerCube j) :
    insertParam (corep (Index.mk 1 (cubeIndex (j + 2))))
        ((SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌)) ≫ wallCornerPath j =
      c ≫ wallCap j ≫ (collarFiltration (j + 1) 1).ι := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  let y : (((part (cubeRegion j)).toDiagram ⋙ tensorRight (wallSimplices j 0)).obj d).obj l :=
    (((Sub.homOfLE (part_mono ((cubeCorner_le_old j).trans
      ((cubeOld_le j).trans (cubeCell_le j))))).app d).app l ((c.app d).app l z),
      (wallSimplices j 0).map (SimplexCategory.const l.unop ⦋0⦌ 0).op (wallCoordinate j))
  let g : C(Canon.TopologicalSimplex l.unop.len, unitInterval) := intervalReading.read
    ((Δ[1] : SSet.{0}).map (SimplexCategory.const l.unop ⦋0⦌ 0).op
      (SSet.stdSimplex.obj₀Equiv.symm 0))
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (CobordismGeneral.Generation.cornerPath_start_pairFamilies
      (c ≫ Sub.homOfLE (part_mono ((cubeCorner_le_old j).trans
        ((cubeOld_le j).trans (cubeCell_le j))))) ((Category.assoc c _ _).trans
          ((congrArg (c ≫ ·) (Sub.homOfLE_ι _)).trans hc))) d) l) z
  have hgen : (CobordismGeneral.Generation.isProfileModel_corner z).family
        (CobordismGeneral.Generation.framingLabel
          (CobordismGeneral.Generation.cornerFraming j)).continuous.continuousOn g (a := l.unop) =
      (((pairFamilies j 0 (Nat.le_add_left 1 (j + 1))).app d).app l (spacePair y) :
        StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _) := by
    refine Eq.trans ?_ (congrArg (fun t ↦ ((pairFamilies j 0 (Nat.le_add_left 1 (j + 1))).app d).app
      l ((y.1, t) : (((part (cubeRegion j)).toDiagram ⋙
        tensorRight (framingSimplices 1 (j + 2))).obj d).obj l)) (framingsOfWall_const l)).symm
    exact e
  rw [pairFamilies_framingsOfWall (Nat.le_add_left 1 j)] at hgen
  change faceWallFamily _ (isWallModel_corner j)
      (CobordismGeneral.Generation.isProfileModel_corner z) g (a := l.unop) =
    ((wallPairFamilies j (Nat.le_add_left 1 j)).app d).app l y
  rw [wallPairFamilies_app]
  refine (((isWallModel_corner j).reindex _).family_eq_arctanStructured _ _ _
    (((isWallModel_corner j).reindex _).isInBand_family _ _ _)).trans (Eq.trans ?_
      (((isWallModel_pairCubeGrid j (Nat.le_add_left 1 j)).reindex _).family_eq_arctanStructured
        _ _ _ (((isWallModel_pairCubeGrid j (Nat.le_add_left 1 j)).reindex _).isInBand_family
          _ _ _)).symm)
  congr 1

/-- **The cap on the wall is attached.** -/
theorem exists_attached_wallCap :
    ∃ (P : Local.Diagram (j + 2)) (a : (collarFiltration (j + 1) 0).toDiagram ⟶ P)
      (c : (part (cubeCorner j)).toDiagram ⟶ P)
      (e : P ⟶ (collarFiltration (j + 1) 1).toDiagram),
      IsPushout (wallCapBoundary j) (Sub.homOfLE (part_mono (cubeCornerBoundary_le j))) a c ∧
        IsLocal e ∧ a ≫ e = Sub.homOfLE (monotone_collarFiltration zero_le_one) ∧
          c ≫ e = wallCap j :=
  Transfer.exists_attached_wallCorner (isLocal_wallMorseStep_le_wallMiddle (j + 1) 0)
    (wallCapBoundary_comp j) (wallCap_start j)

end CobordismProgram.Collar
