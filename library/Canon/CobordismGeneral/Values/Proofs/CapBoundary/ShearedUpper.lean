import Canon.CobordismGeneral.Values.Proofs.CapBoundary.ShearedCorner
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.UpperImage

/-!
# The path of sheared caps over the upper half

The path of sheared hemispheres lies over the lower half, and over the boundary of the corner in
the overlap.  It ends at the tilt of the sheared cap.  Its upper image is a path of reversed caps
over the upper half which ends at the upper tilt of the reversed sheared cap.

## Main definitions

* `CobordismGeneral.Values.shearedLowerPath j`, `shearedLowerBoundaryPath j`: the path, lifted.
* `CobordismGeneral.Values.shearedLowerStart j`, `shearedLowerBoundaryStart j`: where it starts.
* `CobordismGeneral.Values.shearedUpperPath j`, `shearedUpperBoundaryPath j`: its upper image.

## Main results

* `CobordismGeneral.Values.shearedUpperBoundaryPath_ι`: the two images agree.
* `CobordismGeneral.Values.ι₁_shearedUpperPath`, `ι₁_shearedUpperBoundaryPath`: where they end.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherCat Canon.Bordism
open CobordismLow (Local.Index Local.Sub)
open CobordismLow.Local (part part_mono)
open CobordismLow.Opens (value)
open CobordismGeneral.Slices (forgetLast slicedType)
open CobordismGeneral.Generation (cubeCorner cubeCornerBoundary cubeCornerBoundary_le)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Values

/-- **The path of sheared hemispheres, over the lower half.** -/
def shearedLowerPath (j : ℕ) : (part (cubeCorner j)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    (halfSub (j + 1) (-1)).toDiagram :=
  Local.Sub.lift (shearedHemispherePath j) _ fun {_ _} y ↦ value_shearedHemisphere_mem y.1.2 _

/-- **The path of their boundaries, in the overlap.** -/
def shearedLowerBoundaryPath (j : ℕ) :
    (part (cubeCornerBoundary j)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      (overlapSub (j + 1)).toDiagram :=
  Local.Sub.lift (Functor.whiskerRight (Local.Sub.homOfLE
      (part_mono (cubeCornerBoundary_le j))) _ ≫ shearedHemispherePath j) _ fun {_ _} y ↦
    value_shearedHemisphere_mem_offAxis y.1.2 (cubeCornerBoundary_le j y.1.2) _

/-- The two paths agree. -/
theorem shearedLowerBoundaryPath_ι (j : ℕ) :
    shearedLowerBoundaryPath j ≫
        Local.Sub.homOfLE (overlapSub_le (n := j + 1) (ε := -1)) =
      Functor.whiskerRight (Local.Sub.homOfLE (part_mono (cubeCornerBoundary_le j))) _ ≫
        shearedLowerPath j :=
  rfl

/-- **The start of the path**: the sheared first stage. -/
def shearedLowerStart (j : ℕ) :
    (part (cubeCorner j)).toDiagram ⟶ (halfSub (j + 1) (-1)).toDiagram :=
  CobordismLow.Local.insertParam _
      (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫ shearedLowerPath j

/-- **The start of the path of boundaries.** -/
def shearedLowerBoundaryStart (j : ℕ) :
    (part (cubeCornerBoundary j)).toDiagram ⟶ (overlapSub (j + 1)).toDiagram :=
  CobordismLow.Local.insertParam _
      (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫ shearedLowerBoundaryPath j

variable {j : ℕ}

/-- The path starts there. -/
theorem ι₀_shearedLowerPath (d : Local.Index (j + 2)) :
    SSet.ι₀ ≫ (shearedLowerPath j).app d = (shearedLowerStart j).app d :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- The path of boundaries starts there. -/
theorem ι₀_shearedLowerBoundaryPath (d : Local.Index (j + 2)) :
    SSet.ι₀ ≫ (shearedLowerBoundaryPath j).app d = (shearedLowerBoundaryStart j).app d :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- **At the last stage a sheared hemisphere is the tilt of the sheared cap.** -/
theorem mapValue_shearedFamily_capMember {a : SimplexCategory} {d : Local.Index (j + 2)}
    {z : Local.Index.mk 1 (Generation.cubePairIndex j) ⟶ d}
    (hz : CobordismLow.Local.face z ∈ cubeCorner j) (hε : (-1 : ℝ) ≠ 0)
    {g : C(Canon.TopologicalSimplex a.len, I)} (hg : g = ContinuousMap.const _ 1) :
    CobordismLow.Opens.mapValue (tiltValue (-1) hε)
        (shearedFamily z hz (capMember g) (isCapLike_capMember g))
        (fun p ↦ isAdmissible_tiltValue_value (-1) hε _ p) =
      shearedFamily z hz (hemisphereMember g) (isCapLike_hemisphereMember g) := by
  subst hg
  refine Eq.trans ?_ (shearedFamily_congr rfl (hemisphereMember_one (n := j + 1) hε).symm hz hz
    (isCapLike_capMember _) (isCapLike_hemisphereMember _))
  exact StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ tiltValue_map_liftTime (-1) hε _ _

/-- A parameter at the last stage reads as one. -/
theorem read_const_one (L : SimplexCategoryᵒᵖ) :
    CobordismLow.Sites.intervalReading.read ((Δ[1] : SSet.{0}).map
        (SimplexCategory.const L.unop ⦋0⦌ 0).op
          (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌)) =
      ContinuousMap.const _ 1 := by
  rw [CobordismLow.Sites.intervalReading.read_map, intervalReading_read.2]
  rfl

/-- **The path ends at the tilt of the sheared cap.** -/
theorem ι₁_shearedLowerPath (hε : (-1 : ℝ) ≠ 0) (d : Local.Index (j + 2)) :
    SSet.ι₁ ≫ (shearedLowerPath j).app d =
      (shearedCap j ≫ halfTilt (n := j + 1) hε).app d :=
  SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext
    (mapValue_shearedFamily_capMember (z := z.1) z.2 hε (read_const_one L)).symm

/-- **The path of boundaries ends at the tilt of the boundary of the sheared cap.** -/
theorem ι₁_shearedLowerBoundaryPath (hε : (-1 : ℝ) ≠ 0) (d : Local.Index (j + 2)) :
    SSet.ι₁ ≫ (shearedLowerBoundaryPath j).app d =
      (shearedCapBoundary j ≫ overlapTilt (n := j + 1) hε).app d :=
  SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext
    (mapValue_shearedFamily_capMember (z := z.1) (cubeCornerBoundary_le j z.2) hε
      (read_const_one L)).symm

variable (j) in
/-- **The upper image of the path of sheared hemispheres.** -/
def shearedUpperPath : (forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙
      (part (cubeCorner j)).toDiagram) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    halfDiagram (j + 1) 1 :=
  upperPath (shearedLowerPath j)

variable (j) in
/-- **The upper image of the path of their boundaries.** -/
def shearedUpperBoundaryPath : (forgetLast (j + 2) ⋙ revIndex (Fin.last (j + 1)) ⋙
      (part (cubeCornerBoundary j)).toDiagram) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    overlapDiagram (j + 1) :=
  upperOverlapPath (shearedLowerBoundaryPath j)

/-- **The two images agree.** -/
theorem shearedUpperBoundaryPath_ι :
    shearedUpperBoundaryPath j ≫ Functor.whiskerLeft (forgetLast (j + 2))
        (Local.Sub.homOfLE (overlapSub_le (n := j + 1) (ε := 1))) =
      Functor.whiskerRight (Functor.whiskerLeft (forgetLast (j + 2))
        (Functor.whiskerLeft (revIndex (Fin.last (j + 1)))
          (Local.Sub.homOfLE (part_mono (cubeCornerBoundary_le j))))) _ ≫ shearedUpperPath j :=
  upperOverlapPath_ι (shearedLowerBoundaryPath_ι j)

/-- **The upper path ends at the upper tilt of the reversed sheared cap.** -/
theorem ι₁_shearedUpperPath (d : Local.Index (j + 3)) :
    SSet.ι₁ ≫ (shearedUpperPath j).app d =
      (Functor.whiskerLeft (forgetLast (j + 2)) (revCap (Fin.last (j + 1)) (shearedCap j)) ≫
        Functor.whiskerLeft (forgetLast (j + 2)) (upperTilt (j + 1))).app d :=
  ι₁_upperPath (ι₁_shearedLowerPath (neg_ne_zero.2 one_ne_zero)) d

/-- **So does that of the boundary.** -/
theorem ι₁_shearedUpperBoundaryPath (d : Local.Index (j + 3)) :
    SSet.ι₁ ≫ (shearedUpperBoundaryPath j).app d =
      (Functor.whiskerLeft (forgetLast (j + 2))
          (revCapBoundary (Fin.last (j + 1)) (shearedCapBoundary j)) ≫
        Functor.whiskerLeft (forgetLast (j + 2)) (upperOverlapTilt (j + 1))).app d :=
  ι₁_upperOverlapPath (ι₁_shearedLowerBoundaryPath (neg_ne_zero.2 one_ne_zero)) d

end CobordismGeneral.Values
