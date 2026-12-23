/-
The cells of surfaces with both vertices at one point.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SurfaceHoms

/-!
# Surfaces with both vertices at one point

A family of surfaces with both vertices at one point has one object and one circle.  Each member
has a side from that object to itself and a cell from the circle to the composite with it, and
along a path in the parameters the cell moves by the invertible cell of the path of the sides.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.SquareValues.closedSide`, `closedHom`: the side and the cell.
* `FusionFieldTheory.CosliceTwo.SquareValues.closedHom_path`: **invariance along paths.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z m (totalPoint Z m z)) Y)
  {hW : IsMarked (pinnedMark (stepSpace Y))} {W : SSet.{0}}
  {j : W ⟶ (surfaces Z m z).obj (op ⦋1⦌)} {p : ((surfaces Z m z).obj (op ⦋0⦌)) _⦋0⦌}
  (hj : ∀ i : ⦋0⦌ ⟶ ⦋1⦌, j ≫ (surfaces Z m z).map i.op = SSet.const p)

variable (p) in
/-- The object of a point. -/
abbrev pointObj : MarkedBicat hW := V.circleObj (surfaceData p) 0

variable (p) in
/-- The last object, read at a point. -/
abbrev pointEnd : MarkedBicat hW := V.lastObj (surfaceData p)

variable (p) in
/-- The circle of a point. -/
abbrev pointCircle : V.pointObj (hW := hW) p ⟶ V.pointEnd p :=
  V.circleArr (surfaceData p) 0 0 le_rfl

include hj in
/-- A member has both vertices at the point. -/
theorem point_vertex (c : W _⦋0⦌) (i : Fin 2) :
    (surfaceData (j.app (op ⦋0⦌) c)).point (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (isBelow_self _) =
      (surfaceData p).point (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)
        (isBelow_self _) := by
  have hi := hj (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
  have e : (j ≫ (surfaces Z m z).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op).app (op ⦋0⦌) c = p :=
    (congrArg (fun t : W ⟶ _ ↦ t.app (op ⦋0⦌) c) hi).trans (const_app_vertex _ _)
  refine Eq.trans ?_ (congrArg (fun t ↦ (surfaceData t).point (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)
    (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (isBelow_self _)) e)
  refine Eq.trans ?_ (surfaceData_map_point (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
    (j.app (op ⦋0⦌) c) _ _ _).symm
  exact RectangleData.point_congr _
    (SimplexCategory.const_comp _ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) 0).symm
    (SimplexCategory.const_comp _ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) 0).symm _ _

/-- **The side of a member**, from the object of the point to itself. -/
def closedSide (c : W _⦋0⦌) : V.pointObj (hW := hW) p ⟶ V.pointObj p :=
  V.sideHomAt (surfaceData (j.app (op ⦋0⦌) c)) 0 1 (by decide)
    (V.circleObj_congr _ _ (point_vertex hj c 0)) (V.circleObj_congr _ _ (point_vertex hj c 1))

/-- **The cell of a member.** -/
def closedHom (c : W _⦋0⦌) :
    V.pointCircle (hW := hW) p ⟶ V.closedSide hj c ≫ V.pointCircle p :=
  V.surfaceHomAt (surfaceData (j.app (op ⦋0⦌) c)) 0 1 (by decide)
    (V.circleObj_congr _ _ (point_vertex hj c 0)) (V.circleObj_congr _ _ (point_vertex hj c 1))
    (V.lastObj_congr _ _) (V.edge_circleArr_congr _ _ (point_vertex hj c 0)).symm
    (V.edge_circleArr_congr _ _ (point_vertex hj c 1)).symm

/-- The families at the ends of a path are those of its ends. -/
theorem surfaceData_end {δ : Δ[1] ⟶ W} {c : W _⦋0⦌} {e : Fin 2}
    (h : intervalVertex e ≫ δ = SSet.const c) :
    (surfacePath (δ ≫ j)).at_ e = surfaceData (j.app (op ⦋0⦌) c) :=
  congrArg surfaceData ((congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ j) h).trans (SSet.const_comp _ _)))).trans (SSet.yonedaEquiv_const _))

include hj in
/-- The path of families of a path is fixed. -/
theorem isFixed_closedPath (δ : Δ[1] ⟶ W) : (surfacePath (δ ≫ j)).IsFixed :=
  isFixed_surfacePath _ fun i ↦ ⟨p, (Category.assoc _ _ _).trans
    ((congrArg (δ ≫ ·) (hj i)).trans (SSet.comp_const _ _))⟩

/-- The path of the side along a path of members. -/
abbrev sidePath (δ : Δ[1] ⟶ W) : Δ[1] ⟶ ((pinned (stepSpace Y)).obj (op ⦋1⦌)).obj (op ⦋0⦌) :=
  V.rowPath (isFixed_closedPath hj δ) (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (SimplexCategory.mkOfLe 0 1 (by decide))
    (isBelow_vertexLe (mkOfLe_le (by decide) le_rfl))

/-- **The cell of a path of sides, and invariance**: the cells of the ends of a path differ by an
invertible cell between the sides, the cell of the path of the side. -/
theorem closedHom_path (δ : Δ[1] ⟶ W) (c c' : W _⦋0⦌) (h₀ : intervalVertex 0 ≫ δ = SSet.const c)
    (h₁ : intervalVertex 1 ≫ δ = SSet.const c') :
    ∃ σ : V.closedSide (hW := hW) hj c ⟶ V.closedSide hj c', IsIso σ ∧
      HoPoint.arrow (hZ := hW.isPinned.segal 1) σ = (pathArrow (V.sidePath hj δ)).map (constMap _) ∧
      V.closedHom hj c ≫ σ ▷ V.pointCircle p = V.closedHom hj c' := by
  have e₀ := surfaceData_end (j := j) h₀
  have e₁ := surfaceData_end (j := j) h₁
  have hP := isFixed_closedPath hj δ
  let P := surfacePath (δ ≫ j)
  have key : ∀ (D₀ D₁ : RectangleData (endsDomain Z m (totalPoint Z m z)) ⦋1⦌)
      (_ : P.at_ 0 = D₀) (_ : P.at_ 1 = D₁)
      (ha : V.circleObj D₀ 0 = V.pointObj (hW := hW) p) (hb : V.circleObj D₀ 1 = V.pointObj p)
      (ho : V.lastObj D₀ = V.pointEnd p)
      (hi : (V.pointCircle (hW := hW) p).edge = (V.circleArr (hW := hW) D₀ 0 0 le_rfl).edge)
      (hk : (V.pointCircle (hW := hW) p).edge = (V.circleArr (hW := hW) D₀ 1 1 le_rfl).edge)
      (ha' : V.circleObj D₁ 0 = V.pointObj (hW := hW) p) (hb' : V.circleObj D₁ 1 = V.pointObj p)
      (ho' : V.lastObj D₁ = V.pointEnd p)
      (hi' : (V.pointCircle (hW := hW) p).edge = (V.circleArr (hW := hW) D₁ 0 0 le_rfl).edge)
      (hk' : (V.pointCircle (hW := hW) p).edge = (V.circleArr (hW := hW) D₁ 1 1 le_rfl).edge),
      ∃ σ : V.sideHomAt D₀ 0 1 (by decide) ha hb ⟶ V.sideHomAt D₁ 0 1 (by decide) ha' hb',
        IsIso σ ∧ HoPoint.arrow (hZ := hW.isPinned.segal 1) σ =
          (pathArrow (V.rowPath hP (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (SimplexCategory.mkOfLe 0 1 (by decide))
            (isBelow_vertexLe (mkOfLe_le (by decide) le_rfl)))).map (constMap _) ∧
          V.surfaceHomAt D₀ 0 1 (by decide) ha hb ho hi hk ≫ σ ▷ V.pointCircle p =
            V.surfaceHomAt D₁ 0 1 (by decide) ha' hb' ho' hi' hk' := by
    intro D₀ D₁ d₀ d₁
    subst d₀ d₁
    intro ha hb ho hi hk ha' hb' ho' hi' hk'
    exact ⟨V.sideHomPath P hP 0 1 (by decide) ha hb ha' hb', V.isIso_sideHomPath P hP 0 1 _ _ _ _ _,
      HoPoint.arrow_pathCell _ (V.pathEnd_rowPath P 0 _ _ _ _) (V.pathEnd_rowPath P 1 _ _ _ _),
      V.surfaceHomAt_path P hP 0 1 _ _ _ _ _ _ _ _ _ _ _⟩
  exact key _ _ e₀ e₁ _ _ _ _ _ _ _ _ _ _

end FusionFieldTheory.CosliceTwo.SquareValues
