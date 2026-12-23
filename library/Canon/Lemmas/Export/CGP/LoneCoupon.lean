/-
A lone coupon drawn in the model cube.
-/
import Canon.Lemmas.Export.CGP.UprightLoop

/-!
# A lone coupon

`Export.couponGraph` is one coupon without legs, drawn in the model cube, for tests of images and
bundles.

## Main results

* `Export.couponGraph_strands`, `Export.exists_coupon_couponGraph`,
  `Export.abs_lt_one_of_mem_coupon_couponGraph`: no strand, one square through the origin, all of
  it in the open cube.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace Export

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

theorem strands_inModelCube_coupon
    (E : RibbonGraphB.Diagram (Boundary.empty (C := C)) Boundary.empty)
    (hE : E.figure = (RibbonDiagramB.coupon (FreeMonoidalCategory.unit :
      FreeMonoidalCategory (C × Bool)) FreeMonoidalCategory.unit (𝟙 _)).figure) :
    (inModelCube E).strands = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz' : z ∈ E.figure.1 := hz
  rw [hE] at hz'
  simp [RibbonDiagramB.figure, RibbonDiagramB.places, RibbonDiagramB.ends] at hz'

theorem exists_coupon_inModelCube
    (E : RibbonGraphB.Diagram (Boundary.empty (C := C)) Boundary.empty)
    (hE : E.figure = (RibbonDiagramB.coupon (FreeMonoidalCategory.unit :
      FreeMonoidalCategory (C × Bool)) FreeMonoidalCategory.unit (𝟙 _)).figure) :
    ∃ w ∈ (inModelCube E).coupons, ∃ q, w.1 q = 0 := by
  let c : Arrow C := Arrow.mk ((RibbonDiagramB.rowIso (FreeMonoidalCategory.unit :
    FreeMonoidalCategory (C × Bool))).hom ≫ 𝟙 _ ≫
      (RibbonDiagramB.rowIso FreeMonoidalCategory.unit).inv)
  have hmem : (unitSquare.domRestrict RibbonDiagramB.square, c) ∈ E.figure.2 := by
    rw [hE]
    simp [RibbonDiagramB.figure, RibbonDiagramB.places, RibbonDiagramB.ends, c]
  have hw : (ontoModelCube ∘ unitSquare.domRestrict RibbonDiagramB.square, c) ∈
      (inModelCube E).coupons := ⟨_, hmem, rfl, IsSameCoupon.refl _⟩
  refine ⟨_, hw, ⟨(1 / 2, 1 / 2), by norm_num [unitSquare]⟩, ?_⟩
  ext i
  fin_cases i <;>
    simp [ontoModelCube, Skein.ofCoords3_apply, RibbonDiagramB.square, Set.domRestrict] <;>
    norm_num

variable (C)

/-- One coupon without legs, coloured by an identity, drawn in the model cube. -/
def couponGraph : InManifold C (Manifold.Orientation.euclidean 3) :=
  inModelCube (RibbonDiagramB.isDrawn (RibbonDiagramB.coupon
    (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) FreeMonoidalCategory.unit
    (𝟙 _))).choose

theorem couponGraph_strands : (couponGraph C).strands = ∅ :=
  strands_inModelCube_coupon _ (RibbonDiagramB.isDrawn (RibbonDiagramB.coupon
    FreeMonoidalCategory.unit FreeMonoidalCategory.unit (𝟙 _))).choose_spec

/-- The coupon covers the origin. -/
theorem exists_coupon_couponGraph :
    ∃ w ∈ (couponGraph C).coupons, ∃ q, w.1 q = 0 :=
  exists_coupon_inModelCube _ (RibbonDiagramB.isDrawn (RibbonDiagramB.coupon
    FreeMonoidalCategory.unit FreeMonoidalCategory.unit (𝟙 _))).choose_spec

/-- The points of the coupon lie in the open model cube. -/
theorem abs_lt_one_of_mem_coupon_couponGraph
    {w : (unitSquare → EuclideanSpace ℝ (Fin 3)) × Arrow C} (hw : w ∈ (couponGraph C).coupons)
    (q : unitSquare) (i : Fin 3) : |w.1 q i| < 1 :=
  abs_lt_one_of_mem_support_inModelCube (C := C) _ (x := w.1 q) (by
    show w.1 q ∈ (couponGraph C).support
    rw [InManifold.support_eq_figure]
    exact .inr (mem_iUnion₂.2 ⟨w, hw, mem_range_self q⟩)) i

end Export

end
