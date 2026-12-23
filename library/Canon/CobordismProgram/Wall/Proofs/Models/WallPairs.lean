import Canon.CobordismGeneral.Generation.Proofs.Models.Pair
import Canon.CobordismProgram.Wall.Proofs.Models.MorseStep
import Canon.CobordismProgram.Wall.Proofs.Models.WallForms
import Canon.CobordismProgram.Wall.Proofs.Models.WallMap

/-!
# The configurations of pairs on the wall

For framings in the hyperplane of the wall the standard cubics of the configurations of pairs and
of their moving long boxes suit the positions of the wall.  So with these positions they give the
configuration of a step along the wall and its moving long boxes, all collared.

## Main definitions

* `CobordismProgram.Collar.wallPairFraming`: the framings of the models, in the hyperplane.
* `CobordismProgram.Collar.wallPairFamilies`, `wallBendFamilies`: the configuration and the moving
  long boxes on the wall.

## Main results

* `CobordismProgram.Collar.isWallModel_pairCubeGrid`, `isWallModel_longCubeGrid`: the models.
* `CobordismProgram.Collar.start_wallBendFamilies`: the boxes start at the long boxes.
* `CobordismProgram.Collar.wallPairFamilies_mem_collarSub`, `wallBendFamilies_mem_collarSub`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (part corep Sub Index)
open CobordismLow.Local.DiagonalCylinder (start)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (pairProfile singReading pairGrid)
open CobordismGeneral (labelType)
open CobordismGeneral.Generation (Coord FramingSpace cubeIndex cubeBox cubePairIndex cubeRegion
  pairCubeGrid longCubeGrid pairCubeGrid_eq isBirthModel_pairCubeGrid isBirthModel_longCubeGrid
  timedRows modelForm foldProfile framingLabel cylinderFraming longRegion colour_faceHom_comp
  orthLast orthLast_castSucc orthLast_last frameProjection_eq_sum initVectors)
open CobordismProgram.Relative (WallFramingSpace)
open CobordismProgram.Models (framingOfWall)
open scoped unitInterval

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Collar

variable (j k : ℕ)

/-- The parameters of the configurations on the wall: framings in the hyperplane. -/
abbrev wallSimplices : SSet.{0} := TopCat.toSSet.obj (TopCat.of (WallFramingSpace (k + 1) (j + 1)))

/-- The framings of the models, the last vector orthogonal to the others, in the hyperplane. -/
def wallPairFraming : C(WallFramingSpace (k + 1) (j + 1), FramingSpace (k + 1) (j + 2)) :=
  (orthLast (j := k) (n := j + 2)).comp (framingOfWall (k + 1) (j + 1))

/-- They stay in the hyperplane. -/
theorem wallPairFraming_last (y : WallFramingSpace (k + 1) (j + 1)) (i : Fin (k + 1)) :
    (wallPairFraming j k y).1 i (Fin.last (j + 1)) = 0 := by
  change (orthLast (framingOfWall (k + 1) (j + 1) y)).1 i _ = 0
  cases i using Fin.lastCases with
  | cast l =>
    rw [orthLast_castSucc]
    exact y.2.2 _
  | last =>
    rw [orthLast_last, Pi.sub_apply, frameProjection_eq_sum]
    simp [Finset.sum_apply, initVectors, Fin.init, framingOfWall, y.2.2]

/-- The intervals of a configuration are bounded, uniformly in the parameters. -/
theorem exists_abs_pairCubeGrid_le (P : Type) [TopologicalSpace P] :
    ∃ R, ∀ r x (p : P), |(pairCubeGrid P j).lo r x p| ≤ R ∧ |(pairCubeGrid P j).hi r x p| ≤ R := by
  let s : (Σ r : Fin (j + 2), Fin ((cubePairIndex j r).len + 1)) → ℝ := fun z ↦
    |(pairCubeGrid PUnit j).lo z.1 z.2 PUnit.unit| + |(pairCubeGrid PUnit j).hi z.1 z.2 PUnit.unit|
  refine ⟨∑ z, s z, fun r x p ↦ ?_⟩
  have h := Finset.single_le_sum (f := s) (fun z _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
    (Finset.mem_univ ⟨r, x⟩)
  obtain ⟨e₁, e₂⟩ := pairCubeGrid_eq p PUnit.unit j r x
  rw [e₁, e₂]
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans h,
    (le_add_of_nonneg_left (abs_nonneg _)).trans h⟩

variable {k} (hk : k + 1 ≤ j + 1)
include hk

/-- **The models of the configuration suit the positions of the wall.** -/
theorem isWallModel_pairCubeGrid :
    IsWallModel (pairCubeGrid (WallFramingSpace (k + 1) (j + 1)) j)
      (timedRows (wallPairFraming j k))
      (foldProfile j fun q : ℝ × WallFramingSpace (k + 1) (j + 1) ↦ pairProfile 0 q.1)
      (modelForm (wallPairFraming j k) k) := by
  obtain ⟨R, hR⟩ := exists_abs_pairCubeGrid_le j (WallFramingSpace (k + 1) (j + 1))
  obtain ⟨R', hR'⟩ := ((isCompact_Icc (a := -R) (b := R)).image_of_continuousOn
    (f := pairProfile 0) (by unfold pairProfile; fun_prop)).isBounded.exists_norm_le
  refine isWallModel_timedRows (wallPairFraming_last j k) (fun i _ ↦ by omega)
    ⟨R, fun r p ↦ ⟨(hR r 0 p).1, (hR r _ p).2⟩⟩ ⟨R', fun x p hx ↦ ?_⟩
  have h := hx (Fin.last j)
  have hmem : x (Fin.last j) ∈ Icc (-R) R :=
    ⟨by linarith [(abs_le.1 (hR (Fin.last j).castSucc 0 p).1).1, h.1],
      by linarith [(abs_le.1 (hR (Fin.last j).castSucc (Fin.last _) p).2).2, h.2]⟩
  exact (abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (hR' _ (mem_image_of_mem _ hmem)))).1

/-- **The models of the moving long boxes suit them.** -/
theorem isWallModel_longCubeGrid :
    IsWallModel (longCubeGrid (WallFramingSpace (k + 1) (j + 1) × I) j)
      (timedRows (cylinderFraming (wallPairFraming j k)))
      (foldProfile j fun q : ℝ × (WallFramingSpace (k + 1) (j + 1) × I) ↦
        pairProfile q.2.2 q.1)
      (modelForm (cylinderFraming (wallPairFraming j k)) k) := by
  obtain ⟨R, hR⟩ := exists_abs_pairCubeGrid_le j (WallFramingSpace (k + 1) (j + 1) × I)
  obtain ⟨R', hR'⟩ := (((isCompact_Icc (a := -R) (b := R)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).image_of_continuousOn
      (f := fun q : ℝ × ℝ ↦ pairProfile q.2 q.1)
      (by unfold pairProfile; fun_prop)).isBounded.exists_norm_le
  refine isWallModel_timedRows (fun p ↦ wallPairFraming_last j k p.1) (fun i _ ↦ by omega)
    ⟨R, fun r p ↦ ⟨(hR r _ p).1, (hR r _ p).2⟩⟩ ⟨R', fun x p hx ↦ ?_⟩
  have h := hx (Fin.last j)
  have hlo : |(longCubeGrid (WallFramingSpace (k + 1) (j + 1) × I) j).lo
      (Fin.last j).castSucc 0 p| ≤ R := (hR _ _ p).1
  have hhi : |(longCubeGrid (WallFramingSpace (k + 1) (j + 1) × I) j).hi
      (Fin.last j).castSucc (Fin.last _) p| ≤ R := (hR _ _ p).2
  have hmem : (x (Fin.last j), (p.2 : ℝ)) ∈ Icc (-R) R ×ˢ Icc (0 : ℝ) 1 :=
    ⟨⟨by linarith [(abs_le.1 hlo).1, h.1], by linarith [(abs_le.1 hhi).2, h.2]⟩, p.2.2⟩
  exact (abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (hR' _ (mem_image_of_mem _ hmem)))).1

/-- **The configuration of a step along the wall.** -/
def wallPairFamilies : (part (cubeRegion j)).toDiagram ⋙ tensorRight (wallSimplices j k) ⟶
    fieldBord (labelType (j + 2)) :=
  wallProfileMap (framingLabel (wallPairFraming j k)) (isWallModel_pairCubeGrid j hk)
    (part (cubeRegion j)).ι
    (fun x ↦ (isBirthModel_pairCubeGrid (k + 1) x.1 x.2).isProfileModel_standardFrame
      (wallPairFraming j k) k.succ_pos (hk.trans (Nat.le_succ _)))
    (singReading _)

/-- A simplex of the configuration. -/
theorem wallPairFamilies_app {c : Index (j + 2)} {l : SimplexCategoryᵒᵖ}
    (y : (((part (cubeRegion j)).toDiagram ⋙ tensorRight (wallSimplices j k)).obj c).obj l) :
    (((wallPairFamilies j hk).app c).app l y :
      StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _) =
      faceWallFamily (framingLabel (wallPairFraming j k)) (isWallModel_pairCubeGrid j hk)
        ((isBirthModel_pairCubeGrid (k + 1) y.1.1 y.1.2).isProfileModel_standardFrame
          (wallPairFraming j k) k.succ_pos (hk.trans (Nat.le_succ _)))
        ((singReading _).read y.2) (a := l.unop) :=
  rfl

/-- The moving long boxes as profile models. -/
theorem isProfileModel_wallBend {c : Index (j + 2)} (z : Index.mk 1 (cubeIndex (j + 2)) ⟶ c) :
    CobordismGeneral.Generation.IsProfileModel
      (CobordismGeneral.Generation.faceGrid
        (longCubeGrid (WallFramingSpace (k + 1) (j + 1) × I) j) z)
      (timedRows (cylinderFraming (wallPairFraming j k)))
      (foldProfile j fun q : ℝ × (WallFramingSpace (k + 1) (j + 1) × I) ↦ pairProfile q.2.2 q.1)
      (modelForm (cylinderFraming (wallPairFraming j k)) k)
      (CobordismGeneral.Generation.standardFrame (j + 1) _)
      (CobordismGeneral.Generation.colour z) :=
  (isBirthModel_longCubeGrid (k + 1) z).isProfileModel_standardFrame _ k.succ_pos
    (hk.trans (Nat.le_succ _))

/-- **The long boxes moving through a birth on the wall.** -/
def wallBendFamilies : (corep (Index.mk 1 (cubeIndex (j + 2))) ⋙
      tensorRight (wallSimplices j k)) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    fieldBord (labelType (j + 2)) :=
  (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ (tensorRightTensor _ Δ[1]).inv ≫
    wallProfileMap (framingLabel (cylinderFraming (wallPairFraming j k)))
      (isWallModel_longCubeGrid j hk) (𝟙 _) (fun x ↦ isProfileModel_wallBend j hk x)
      (singReading _).cylinder

/-- A simplex of the moving boxes. -/
theorem wallBendFamilies_app {c : Index (j + 2)} {l : SimplexCategoryᵒᵖ}
    (z : (((corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight (wallSimplices j k)) ⋙
      tensorRight (Δ[1] : SSet.{0})).obj c).obj l) :
    (((wallBendFamilies j hk).app c).app l z :
      StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _) =
      faceWallFamily (framingLabel (cylinderFraming (wallPairFraming j k)))
        (isWallModel_longCubeGrid j hk) (isProfileModel_wallBend j hk z.1.1)
        (((singReading _).read z.1.2).prodMk (edgeParam z.2)) (a := l.unop) :=
  rfl

/-- **The moving boxes start at the long boxes of the configuration.** -/
theorem start_wallBendFamilies :
    start _ ≫ wallBendFamilies j hk =
      Functor.whiskerRight (longRegion j) (tensorRight _) ≫ wallPairFamilies j hk := by
  refine NatTrans.ext (funext fun c ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
  have e : ((part (cubeRegion j)).ι.app c).app l (((longRegion j).app c).app l y.1) =
      Local.faceHom (cubeBox j Local.longVertices) (Function.Embedding.refl (Fin 1)) ≫ y.1 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (Sub.lift_ι (CobordismGeneral.Generation.longCube j) _
        (CobordismGeneral.Generation.longCube_mem j)) c) l) y.1
  refine (wallBendFamilies_app j hk (((start _).app c).app l y)).trans (Eq.trans ?_
    (wallPairFamilies_app j hk ((((longRegion j).app c).app l y.1), y.2)).symm)
  have ht : ∀ s, edgeParam (((start (corep (Index.mk 1 (cubeIndex (j + 2))) ⋙
      tensorRight (wallSimplices j k))).app c).app l y).2 s = 0 := fun s ↦
    Subtype.ext (edgeParam_ι₀ y s)
  refine IsWallModel.family_congr _ _ _ _ _ _ _ _ ?_ ?_ (fun u s ↦ ?_) fun u s _ ↦ ⟨rfl, rfl⟩
  · exact (colour_faceHom_comp (cubeBox j Local.longVertices) y.1).symm.trans
      (congrArg (CobordismGeneral.Generation.colour (k := cubePairIndex j)) e).symm
  · refine funext fun r ↦ IntervalFamily.ext (funext fun i ↦ funext fun s ↦ ?_)
      (funext fun i ↦ funext fun s ↦ ?_)
    · exact (pairCubeGrid_eq _ ((singReading _).read y.2 s) j r _).1.trans
        (congrArg (fun z : Index.mk 1 (cubePairIndex j) ⟶ c ↦
          (pairCubeGrid (WallFramingSpace (k + 1) (j + 1)) j).lo r (Local.vertexMap z r i)
            ((singReading _).read y.2 s)) e).symm
    · exact (pairCubeGrid_eq _ ((singReading _).read y.2 s) j r _).2.trans
        (congrArg (fun z : Index.mk 1 (cubePairIndex j) ⟶ c ↦
          (pairCubeGrid (WallFramingSpace (k + 1) (j + 1)) j).hi r (Local.vertexMap z r i)
            ((singReading _).read y.2 s)) e).symm
  · refine funext fun r ↦ ?_
    cases r using Fin.lastCases with
    | last =>
      simp only [CobordismGeneral.Generation.profileTimes_last, foldProfile]
      exact congrArg₂ (· + ·) (congrArg (fun t : I ↦ pairProfile (t : ℝ) _) (ht s)).symm rfl
    | cast r => simp only [CobordismGeneral.Generation.profileTimes_castSucc]; rfl

/-- The configuration is collared. -/
theorem wallPairFamilies_mem_collarSub {c : Index (j + 2)} {l : SimplexCategoryᵒᵖ}
    (y : (((part (cubeRegion j)).toDiagram ⋙ tensorRight (wallSimplices j k)).obj c).obj l) :
    (collarSub (j + 1)).Mem (((wallPairFamilies j hk).app c).app l y) :=
  hasCollar_wallProfileMap (framingLabel (wallPairFraming j k)) (isWallModel_pairCubeGrid j hk)
    (part (cubeRegion j)).ι
    (fun x ↦ (isBirthModel_pairCubeGrid (k + 1) x.1 x.2).isProfileModel_standardFrame
      (wallPairFraming j k) k.succ_pos (hk.trans (Nat.le_succ _)))
    (singReading _) (fun _ _ ↦ rfl) y

/-- The moving boxes are collared. -/
theorem wallBendFamilies_mem_collarSub {c : Index (j + 2)} {l : SimplexCategoryᵒᵖ}
    (z : (((corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight (wallSimplices j k)) ⋙
      tensorRight (Δ[1] : SSet.{0})).obj c).obj l) :
    (collarSub (j + 1)).Mem (((wallBendFamilies j hk).app c).app l z) :=
  ((isWallModel_longCubeGrid j hk).reindex _).hasCollar_family
    (isProfileModel_wallBend j hk z.1.1)
    (framingLabel (cylinderFraming (wallPairFraming j k))).continuous.continuousOn _ fun _ _ ↦ rfl

end CobordismProgram.Collar
