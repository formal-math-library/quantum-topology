import Canon.CobordismGeneral.Values.Proofs.CapBoundary.BoundaryStart
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.TriangleModel
import Canon.CobordismProgram.Wall.Proofs.Models.WallCap

/-!
# The boundary of the cap on the wall is given by its top triangle

Among the bordisms with regular walls the boundary of the cap on the wall and the map given by its
top triangle agree on top and have no points elsewhere, so their restrictions are homotopic.  The
top triangle is the start of the moving triangle, which ends at the parabola.

## Main definitions

* `CobordismProgram.Walls.capBoundaryBase`: the boundary of the cap among regular walls.

## Main results

* `CobordismProgram.Walls.capBoundaryBase_topTriangleCube`: its top triangle.
* `CobordismProgram.Walls.isHomotopic_precomp_capBoundaryBase`: it gives the end of the triangle.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow (Patches MovingGrid Local.Index Local.Diagram Local.Sub)
open CobordismLow.Local (part face part_mono)
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Sites (pairProfile singReading)
open CobordismGeneral (forgetLabels labelType)
open CobordismGeneral.Generation (cubePairIndex cubeCornerBoundary cubeCornerBoundary_le
  cubeCorner_le_old cubeOld_le cubeCell_le cubeRegion framingLabel colour)
open CobordismGeneral.Sites (labelled)
open CobordismGeneral.Values
open CobordismProgram.Collar (wallCapBoundary wallPairFamilies wallPairFamilies_app wallSimplices
  wallCoordinate wallPairFraming isWallModel_pairCubeGrid faceWallFamily collarFiltration
  blendPlace_one)
open scoped unitInterval

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Walls

variable (n : ℕ)

/-- The boundary of the cap on the wall among the regular walls. -/
def capBoundaryBase : (part (cubeCornerBoundary n)).toDiagram ⟶ (baseSub (n + 1)).toDiagram :=
  wallCapBoundary n ≫ collarToBase (n + 1)

variable {n}

/-- Labels do not matter without them. -/
theorem forgetLabels_labelled {P : Type} [TopologicalSpace P] [T2Space P] {d : Local.Index n}
    {A : Patches P n (Bridge.toCanonGamma.obj d.1).card}
    {D : MovingGrid P fun i ↦ (d.2.unop i).len} (hA : A.IsPlaced D)
    {tag tag' : Fin A.num → (Fin n → ℝ) × P → Fin n → (Fin n → ℝ)}
    (ha : ∀ i, ContinuousOn (tag i) (A.dom i)) (ha' : ∀ i, ContinuousOn (tag' i) (A.dom i))
    {l : SimplexCategoryᵒᵖ} (g : C(Canon.TopologicalSimplex l.unop.len, P)) :
    ((forgetLabels n).app d).app l (labelled hA ha g) =
      ((forgetLabels n).app d).app l (labelled hA ha' g) :=
  StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl

/-- A simplex of the boundary of the cap among the regular walls. -/
theorem capBoundaryBase_app {d : Local.Index (n + 1 + 1)} {l : SimplexCategoryᵒᵖ}
    (z : ((part (cubeCornerBoundary n)).toDiagram.obj d).obj l) :
    (((capBoundaryBase n).app d).app l z).1 = ((forgetLabels (n + 1 + 1)).app d).app l
      (((wallPairFamilies n (Nat.le_add_left 1 n)).app d).app l
        (((Local.Sub.homOfLE (part_mono ((cubeCornerBoundary_le n).trans
          ((cubeCorner_le_old n).trans ((cubeOld_le n).trans (cubeCell_le n)))))).app d).app l z,
          (wallSimplices n 0).map (SimplexCategory.const l.unop ⦋0⦌ 0).op (wallCoordinate n))) :=
  rfl

/-- **The top triangle is the start of the moving triangle.** -/
theorem capBoundaryBase_topTriangleCube :
    ((capBoundaryBase n).app (collarIndex n)).app (op ⦋0⦌)
        ⟨topTriangleCube n, face_topTriangleCube_mem⟩ =
      baseVertex (isPlaced_wallTriangle n) (isWallFramed_wallTriangle n) (L := op ⦋0⦌)
        (ContinuousMap.const _ 0) := by
  refine Subtype.ext ((capBoundaryBase_app _).trans ?_)
  refine Eq.trans (congrArg (((forgetLabels (n + 1 + 1)).app (collarIndex n)).app (op ⦋0⦌)) ?_)
    (forgetLabels_labelled (d := collarIndex n) (l := op ⦋0⦌) (isPlaced_wallTriangle n)
      (fun _ ↦ (framingLabel (wallTurning n)).continuous.continuousOn)
      (fun _ ↦ continuousOn_const) (ContinuousMap.const _ (0 : I)))
  refine (wallPairFamilies_app n _ _).trans ?_
  have hB : ∀ s, wallPairFraming n 0 ((singReading _).read ((wallSimplices n 0).map
      (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (wallCoordinate n)) s) = wallTurning n 0 := by
    intro s
    refine Subtype.ext ((funext fun i ↦ ?_).trans wallTurning_zero.symm)
    obtain rfl : i = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
    change (CobordismGeneral.Generation.orthLast _).1 (Fin.last 0) = _
    rw [CobordismGeneral.Generation.orthLast_last,
      CobordismGeneral.Generation.frameProjection_eq_sum]
    funext a
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    change (Relative.wallFramingEquiv 1 (n + 1) ⟨coordinateTuple _,
      coordinateTuple_mem (Nat.le_add_left 1 n)⟩).1 (Fin.last 0) a = _
    induction a using Fin.lastCases with
    | last => simp [Relative.wallFramingEquiv, Fin.ext_iff]
    | cast a =>
      change (Fin.snoc _ (0 : ℝ) : Fin (n + 1 + 1) → ℝ) _ = _
      rw [Fin.snoc_castSucc]
      simp only [coordinateTuple, Pi.single_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_castLE,
        Fin.val_last, Fin.val_zero]
  refine Eq.trans (Collar.IsWallModel.family_congr _ _ _ _ (isWallModel_triangle n)
    (isProfileModel_triangle (wallTurning n))
    (framingLabel (wallTurning n)).continuous.continuousOn (ContinuousMap.const _ (0 : I)) rfl ?_
    (fun u s ↦ ?_) fun u s _ ↦ ⟨rfl, ?_⟩) ?_
  · exact funext fun r ↦ IntervalFamily.ext (funext fun i ↦ funext fun s ↦
      (faceGrid_topTriangleCube r i _).1) (funext fun i ↦ funext fun s ↦
      (faceGrid_topTriangleCube r i _).2)
  · simp only [CobordismGeneral.Generation.profileTimes, CobordismGeneral.Generation.profileLast,
      CobordismGeneral.Generation.foldProfile, CobordismGeneral.Generation.timedRows_apply,
      CobordismGeneral.Generation.modelForm_apply, ContinuousMap.const_apply, hB]
    simp [CobordismLow.Slices.triangleProfile, CobordismLow.Slices.firstShare, pairProfile]
  · simp only [framingLabel, ContinuousMap.coe_mk, ContinuousMap.const_apply, hB]
  · refine CobordismGeneral.Sites.labelled_congr_point _ _ _ (isPlaced_wallTriangle n) _ _
      (Equiv.refl _) (fun _ ↦ rfl) (fun _ _ _ ↦ Iff.rfl) rfl (fun i u s _ ↦ ?_)
      (fun _ _ _ _ ↦ rfl) fun _ _ _ _ ↦ rfl
    simp [Patches.point, Transfer.wallPosition, triangleMark, blendPlace_one, Patches.time]

/-- Families without points have regular walls. -/
theorem mem_baseSub_of_forall_notMem {d : Local.Index (n + 1 + 1)} {l : SimplexCategoryᵒᵖ}
    (x : ((fieldBord (frameType (n + 1 + 1) (n + 1 + 1))).obj d).obj l)
    (h : ∀ p, p ∉ (x : StructuredFamily (fieldStructure (frameType (n + 1 + 1) (n + 1 + 1))) _
      (fun i ↦ (d.2.unop i).len) l.unop).family.total) :
    (baseSub (n + 1)).Mem x :=
  ⟨fun p hp ↦ absurd hp (h p), fun p ↦ absurd p.2 (h p.1)⟩

/-- **Off the top the boundary of the cap has no points.** -/
theorem notMem_capBoundaryBase {d : Local.Index (n + 1 + 1)} {l : SimplexCategoryᵒᵖ}
    (z : ((part (cubeCornerBoundary n)).toDiagram.obj d).obj l)
    (hnot : ¬ IsTopFace n (face (z.1 : Local.Index.mk 1 (cubePairIndex n) ⟶ d)))
    (p : Point (n + 1 + 1) l.unop.len) :
    p ∉ (((((capBoundaryBase n).app d).app l z).1) : StructuredFamily
      (fieldStructure (frameType (n + 1 + 1) (n + 1 + 1))) _ (fun i ↦ (d.2.unop i).len)
        l.unop).family.total := by
  have key : ∀ y : (((part (cubeRegion n)).toDiagram ⋙
      tensorRight (wallSimplices n 0)).obj d).obj l,
      y.1.1 = z.1 → p ∉ (((wallPairFamilies n (Nat.le_add_left 1 n)).app d).app l y :
        StructuredFamily (fieldStructure (labelType (n + 2))) _ (fun i ↦ (d.2.unop i).len)
          l.unop).family.total := by
    intro y hy hp
    rw [wallPairFamilies_app] at hp
    obtain ⟨i, v, hv, -⟩ := ((((isWallModel_pairCubeGrid n (Nat.le_add_left 1 n)).reindex _
      ).isPlaced ((CobordismGeneral.Generation.isBirthModel_pairCubeGrid 1 y.1.1 y.1.2
        ).isProfileModel_standardFrame (wallPairFraming n 0) le_rfl (by omega))
      ).mem_total_family_iff _ p).1 hp
    refine profileTimes_notMem_span_of_not_isTopFace (hy ▸ z.2) (hy ▸ hnot) ?_ _ v _ hv
    refine (CobordismGeneral.Generation.isSome_colour_iff _).1 ?_
    cases hc : colour (y.1.1 : Local.Index.mk 1 (cubePairIndex n) ⟶ d) with
    | none => exact (Fin.cast (congrArg (fun o ↦ o.toList.length) hc) i).elim0
    | some _ => rfl
  intro hp
  rw [capBoundaryBase_app] at hp
  exact key _ rfl hp

/-- **The boundary of the cap is given by its top triangle**, and that by the end of the moving
triangle. -/
theorem isHomotopic_precomp_capBoundaryBase (G : Local.Diagram (n + 1 + 1)) :
    Canon.IsHomotopic (Canon.mapSpace.precomp (capBoundaryBase n) G)
      (Canon.mapSpace.precomp (classSides (avoidsEnds_baseVertex (isPlaced_wallTriangle n)
        (isWallFramed_wallTriangle n) (avoidsEnds_wallTriangle n)
          (m := 0) (ContinuousMap.const _ 1))) G) := by
  refine Canon.IsHomotopic.trans ?_ (isHomotopic_precomp_baseVertex (isPlaced_wallTriangle n)
    (isWallFramed_wallTriangle n) (avoidsEnds_wallTriangle n) (ContinuousMap.id I) G)
  set τ := baseVertex (isPlaced_wallTriangle n) (isWallFramed_wallTriangle n) (L := op ⦋0⦌)
    (ContinuousMap.const _ (0 : I)) with hτ
  refine isHomotopic_precomp_of_eq_or_forall_notMem (Q := baseSub (n + 1))
    (fun d l x hx ↦ mem_baseSub_of_forall_notMem x hx) (fun d l z ↦ ?_) G
  rw [show ((classSides (avoidsEnds_baseVertex (isPlaced_wallTriangle n)
    (isWallFramed_wallTriangle n) (avoidsEnds_wallTriangle n)
      (m := 0) (ContinuousMap.const _ ((ContinuousMap.id I) 0)))).app d).app l z = _ from
        cubeSidesAt_app _ z]
  unfold cubeSidesValue
  split
  case isTrue htop =>
    refine Or.inl (congrArg Subtype.val ?_)
    let g : collarIndex n ⟶ d :=
      cutBack n ≫ cubeClip n ≫ (z.1 : Local.Index.mk 1 (cubePairIndex n) ⟶ d)
    have hz : z = ((part (cubeCornerBoundary n)).toDiagram.map g).app l
        (((part (cubeCornerBoundary n)).toDiagram.obj (collarIndex n)).map
          (SimplexCategory.const l.unop ⦋0⦌ 0).op
            ⟨topTriangleCube n, face_topTriangleCube_mem⟩) :=
      Subtype.ext (topTriangleCube_comp_cutBack z.2 htop).symm
    refine ((congrArg (((capBoundaryBase n).app d).app l) hz).trans
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app ((capBoundaryBase n).naturality g) l) _)).trans ?_
    refine (congrArg (((baseSub (n + 1)).toDiagram.map g).app l)
      ((NatTrans.naturality_apply ((capBoundaryBase n).app (collarIndex n))
        (SimplexCategory.const l.unop ⦋0⦌ 0).op _).trans
          (congrArg _ capBoundaryBase_topTriangleCube))).trans ?_
    rw [SSet.const_comp, Functor.map_comp]
    exact comp_app_const _ _ τ l _
  case isFalse hnot =>
    refine Or.inr ⟨notMem_capBoundaryBase z hnot, fun p hp ↦ ?_⟩
    rw [SSet.const_comp] at hp
    obtain ⟨_, -, _, -, hq⟩ := mem_iUnion.1 hp
    obtain ⟨_, -, _, -, hq'⟩ := mem_iUnion.1 (BordismFamily.mem_total_of_mem_part _ hq)
    obtain ⟨β, -, γ₃, hγ₃, -⟩ := mem_iUnion.1 (BordismFamily.mem_total_of_mem_part _ hq')
    have hnone : colour
        (cubeClip n ≫ unlabel _ ≫ (z.1 : Local.Index.mk 1 (cubePairIndex n) ⟶ d)) = none := by
      rw [CobordismGeneral.Generation.colour_comp]
      cases colour (cubeClip n) with
      | none => rfl
      | some γ => exact toFun_eq_none_of_notMem (notMem_face_unlabel_comp _) γ
    have hmap := toFun_eq_none_of_notMem
      (f := cubeClip n ≫ unlabel _ ≫ (z.1 : Local.Index.mk 1 (cubePairIndex n) ⟶ d))
      fun hc ↦ by
        have := (CobordismGeneral.Generation.isSome_colour_iff _).2 hc
        rw [hnone] at this
        exact absurd this Bool.false_ne_true
    exact Option.some_ne_none β (hγ₃.symm.trans (hmap γ₃))

end CobordismProgram.Walls
