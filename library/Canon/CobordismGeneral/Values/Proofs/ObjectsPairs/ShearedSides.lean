import Canon.CobordismGeneral.Values.Proofs.CapBoundary.HomBoundary
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.ShearedSphere
import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.VertexSides

/-!
# The sides of the sheared cap

The cut sphere with half of the first position written in the time before the last gives the sides
of a cap in one more dimension: their left part lies in the lower half, their right side is the
sheared start of the upper hemisphere, and theories restrict to them as to the boundary of the
universal cap, the factor of the shear moving from zero to one half.

## Main definitions

* `CobordismGeneral.Values.shearedSides j`: the sides.
* `CobordismGeneral.Values.shearedUpper j`: their right side at the cube.

## Main results

* `CobordismGeneral.Values.isLowerLeft_shearedSides`, `isUpperRight_shearedSides`.
* `CobordismGeneral.Values.rightSide_shearedSides`: the right side.
* `CobordismGeneral.Values.isHomotopic_precomp_shearedSides`: the homotopy to the universal cap.
* `CobordismGeneral.Values.π₀_mk_cubeSide_lowerSide_shearedSides_mem`: the left sides are idle.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat CobordismLow
open CobordismLow.Local (part_mono pairCorner cornerLeft_le cornerSides cornerSides_le
  cornerBoundary_le)
open CobordismLow.Opens (fieldBord fieldBord_map_apply)
open CobordismLow.Slices (edgeVertices elementMap collarParam collarParam_comp_const)
open CobordismGeneral.Slices (forgetLast slicedType regularMap)
open CobordismGeneral.Generation (cubeWith cubeWith_mono prefixVertices cubeCornerBoundary
  cubeCapBoundary)
open Canon (mapSpace TopologicalSimplex)

noncomputable section

namespace CobordismGeneral.Values

variable {j : ℕ}

/-- Half is less than one in size. -/
theorem abs_halfShear_lt (l : ℕ) (s : TopologicalSimplex l) : |halfShear l s| < 1 := by
  rw [show halfShear l s = (1 / 2 : ℝ) from rfl]
  norm_num

/-- The factor along the edge from zero to one half. -/
def halfShearPath : C(TopologicalSimplex 1, ℝ) :=
  ⟨fun s ↦ (collarParam s : ℝ) / 2,
    (continuous_subtype_val.comp collarParam.continuous).div_const 2⟩

/-- The factor along the edge is less than one in size. -/
theorem abs_halfShearPath_lt (s : TopologicalSimplex 1) : |halfShearPath s| < 1 := by
  obtain ⟨h₀, h₁⟩ := (collarParam s).2
  rw [show halfShearPath s = (collarParam s : ℝ) / 2 from rfl, abs_lt]
  constructor <;> linarith

/-- The factor at the ends of the edge. -/
theorem halfShearPath_comp_const (i : Fin 2) :
    halfShearPath.comp (TopologicalSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) =
      ![(0 : C(TopologicalSimplex 0, ℝ)), halfShear 0] i := by
  refine ContinuousMap.ext fun s ↦ ?_
  change ((collarParam.comp (TopologicalSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))) s : ℝ) /
    2 = _
  rw [collarParam_comp_const]
  fin_cases i <;> simp [halfShear]

variable (j) in
/-- **The sheared cut sphere as a vertex.** -/
def shearedVertex : ((forgetLast (j + 2) ⋙ fieldBord (slicedType (j + 2))).obj
    (Local.Index.mk 1 (cubeCutIndex (j + 1)))) _⦋0⦌ :=
  shearedCut (a := ⦋0⦌) (halfShear 0) (abs_halfShear_lt 0)

/-- The sheared vertex is empty at the ends. -/
theorem isEmptyAtEnds_shearedVertex :
    IsEmptyAtEnds (F := forgetLast (j + 2) ⋙ fieldBord (slicedType (j + 2)))
      (SSet.const (shearedVertex j) : (Δ[0] : SSet.{0}) ⟶ _) := by
  rw [show (SSet.const (shearedVertex j) : (Δ[0] : SSet.{0}) ⟶ _) = _ from
    SSet.yonedaEquiv.injective
      ((SSet.yonedaEquiv_const _).trans (Equiv.apply_symm_apply _ _).symm)]
  exact isEmptyAtEnds_shearedCut (abs_halfShear_lt 0)

variable (j) in
/-- **The sides of the sheared cap.** -/
def shearedSides : (Local.part (cubeWith (j + 1) pairCorner cornerSides)).toDiagram ⟶
    forgetLast (j + 2) ⋙ fieldBord (slicedType (j + 2)) :=
  vertexSides (isEmptyAtEnds_shearedVertex (j := j))

/-- **Their left part lies in the lower half.** -/
theorem isLowerLeft_shearedSides : IsLowerLeft (shearedSides j) :=
  isLowerLeft_vertexSides _ fun f h ↦
    value_map_shearedCut_mem_lower (abs_halfShear_lt 0) f h

variable (j) in
/-- **The sheared start of the upper hemisphere.** -/
def shearedUpper : ((halfSub (j + 1) 1).toDiagram.obj (cubeCell (j + 1))) _⦋0⦌ :=
  ⟨liftStructured (upperMember (ContinuousMap.const _ 0))
      (isLiftable_upperMember (abs_halfShear_lt 0) (ContinuousMap.const _ 0)),
    value_liftStructured_upperMember_mem (abs_halfShear_lt 0)⟩

/-- On the cube of the sides the sheared sphere is the sheared upper hemisphere. -/
theorem map_shearedVertex_cubeEdge :
    ((forgetLast (j + 2) ⋙ fieldBord (slicedType (j + 2))).map (cubeClip (j + 1) ≫
        Local.faceHom (prefixVertices (j + 1) edgeVertices) (Function.Embedding.refl (Fin 1)))).app
        (op ⦋0⦌) (shearedVertex j) =
      ((fieldBord (slicedType (j + 2))).map
        (initRead (r := 1) (prefixIndex_edgeIndex_castSucc (j + 1)))).app (op ⦋0⦌)
          (shearedUpper j).1 := by
  obtain ⟨hφ, hx⟩ := initRead_spec (r := 1) (prefixIndex_edgeIndex_castSucc (j + 1))
  refine (map_shearedCut _ _).trans (Eq.trans ?_ (fieldBord_map_apply _ _).symm)
  refine Eq.trans ?_ (((congrArg (fun σ ↦ StructuredFamily.reindex σ _ _ _)
    (shearedSphere_reindex_upperMaps (abs_halfShear_lt 0)).symm)).trans
      (StructuredFamily.reindex_reindex _ _ _ _ _ _ _)).symm
  congr 1
  · funext γ
    rw [hφ]
    exact congrFun toFun_cubeClip_faceHom γ
  · funext r
    refine OrderHom.ext _ _ (funext fun x ↦ Fin.ext ?_)
    refine (cutMaps_cubeClip _ r x).trans ((prefixMap_prefixVertices (j + 1) r x).trans ?_)
    exact congrArg₂ (fun a b ↦ a - 1 + b) (len_cubeCutIndex (j + 1) _) (hx r x).symm

/-- **Their right short edge lies in the upper half.** -/
theorem isUpperRight_shearedSides : IsUpperRight (shearedSides j) :=
  isUpperRight_vertexSides _ (y := shearedUpper j) map_shearedVertex_cubeEdge

/-- **The right side is the sheared start of the upper hemisphere.** -/
theorem rightSide_shearedSides :
    rightSide (isUpperRight_shearedSides (j := j)) =
      Functor.whiskerLeft (forgetLast (j + 2)) (elementMap (shearedUpper j)) :=
  rightSide_vertexSides _ map_shearedVertex_cubeEdge

variable (j) in
/-- **The edge from the cut sphere to the sheared one.** -/
def shearedCutPath : ((forgetLast (j + 2) ⋙ fieldBord (slicedType (j + 2))).obj
    (Local.Index.mk 1 (cubeCutIndex (j + 1)))) _⦋1⦌ :=
  shearedCut (a := ⦋1⦌) halfShearPath abs_halfShearPath_lt

/-- The edge starts at the cut sphere. -/
theorem δ_one_shearedCutPath :
    ((forgetLast (j + 2) ⋙ fieldBord (slicedType (j + 2))).obj
      (Local.Index.mk 1 (cubeCutIndex (j + 1)))).δ 1 (shearedCutPath j) = cutSphere (j + 1) := by
  have e : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by decide
  rw [SimplicialObject.δ, e]
  refine (map_param_shearedCut (a := ⦋1⦌) abs_halfShearPath_lt _).trans ?_
  simp only [halfShearPath_comp_const]
  exact shearedCut_zero _

/-- The edge ends at the sheared one. -/
theorem δ_zero_shearedCutPath :
    ((forgetLast (j + 2) ⋙ fieldBord (slicedType (j + 2))).obj
      (Local.Index.mk 1 (cubeCutIndex (j + 1)))).δ 0 (shearedCutPath j) = shearedVertex j := by
  have e : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by decide
  rw [SimplicialObject.δ, e]
  refine (map_param_shearedCut (a := ⦋1⦌) abs_halfShearPath_lt _).trans ?_
  simp only [halfShearPath_comp_const]
  rfl

/-- **Theories restrict to the sides as to the boundary of the universal cap.** -/
theorem isHomotopic_precomp_shearedSides (G : Local.Diagram (j + 3)) :
    Canon.IsHomotopic
      (mapSpace.precomp (Local.Sub.homOfLE (part_mono cubeSides_le_cubeCornerBoundary) ≫
        cubeCapBoundary (j + 1)) G)
      (mapSpace.precomp (shearedSides j ≫ regularMap (j + 2)) G) := by
  have e : capSides (j + 1) = vertexSides (isEmptyAtEnds_cutSphere (n := j + 1)) := rfl
  have h : Canon.IsHomotopic
      (mapSpace.precomp (vertexSides (isEmptyAtEnds_cutSphere (n := j + 1)) ≫ regularMap (j + 2)) G)
      (mapSpace.precomp (vertexSides (isEmptyAtEnds_shearedVertex (j := j)) ≫ regularMap (j + 2))
        G) :=
    isHomotopic_precomp_vertexSides _ (shearedCutPath j)
      (isEmptyAtEnds_shearedCut abs_halfShearPath_lt) _ δ_one_shearedCutPath δ_zero_shearedCutPath G
  rw [← e] at h
  exact (isHomotopic_precomp_capSides (j + 1) G).trans h

/-- **Theories on the lower half have the left sides of universal caps.** -/
theorem π₀_mk_cubeSide_lowerSide_shearedSides_mem
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)} (hC : IsSymmetricMonoidalComplete C)
    (hA : HasAdjoints (C.obj (1 : ℕ)))
    (z : (mapSpace (halfDiagram (j + 1) (-1)) (Local.model C)) _⦋0⦌) :
    SSet.π₀.mk ((mapSpace.precomp
      (cubeSide (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)) (j + 1) ≫
        lowerSide (isLowerLeft_shearedSides (j := j))) (Local.model C)).app (op ⦋0⦌) z) ∈
      leftSideClasses hC :=
  π₀_mk_cubeSide_lowerSide_mem_leftSideClasses _ isLowerLeft_shearedSides hC hA z

end CobordismGeneral.Values
