/-
The closed straight diagram across the unit sphere, and as a drawing in the 3-sphere.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.ArcBall.Halves
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Basic
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Lemmas.RibbonGraph.Witness

/-!
# The closed straight diagram across the unit sphere

Off the unit sphere the ribbons of the closed straight diagram are those of the arc inside and
those of the three curves outside, and they cross it at the two ends of the diameter.  The chart
of the diagram followed by the lift of space is a chart of the 3-sphere.

## Main definitions

* `DefectTQFT.ArcBall.closingBands`: the ribbons of the diagram in space.
* `DefectTQFT.ArcBall.closingChart`: the chart of the 3-sphere.
* `DefectTQFT.ArcBall.closedDrawing`: a drawing of the diagram as a closed cobordism.

## Main results

* `DefectTQFT.ArcBall.sep_closingBands`: the ribbons off the sphere.
* `DefectTQFT.ArcBall.exists_flatPlaque_closingExpr`: the coupons stand upright.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set
open LatticeConjectures.Skein (IsSpaceChart)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT.ArcBall

variable {C : Type u}

/-- The ribbons of the closed straight diagram in space. -/
def closingBands (X Y : C) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  curveBand (planeCurve leftHeight) (0, 1, 0) (-1) (Icc (1 / 4) (7 / 4)) X ∪
      curveBand (planeCurve leftHeight) (0, 1, 0) 1 (Icc (-(7 / 4)) (-(1 / 4))) Y ∪
    curveBand (planeCurve rightHeight) (0, 1, 0) 1 (Icc (-(7 / 4)) (7 / 4)) X

theorem radSq_planeCurve_right (u : ℝ) : 1 < radSq (planeCurve rightHeight u) := by
  simp only [radSq, planeCurve]
  nlinarith [rightHeight_le u, sq_nonneg u]

theorem radSq_planeCurve_left_eq_one_iff (u : ℝ) :
    radSq (planeCurve leftHeight u) = 1 ↔ u = 1 ∨ u = -1 := by
  rw [← sq_eq_one_iff]
  by_cases h : u ∈ Icc (-(19 / 12) : ℝ) (13 / 12)
  · simp [radSq, planeCurve, leftHeight, closingBump_eq_zero h]
  · constructor <;> intro he
    · simp only [radSq, planeCurve] at he
      refine absurd ⟨?_, ?_⟩ h <;> nlinarith [sq_nonneg (leftHeight u)]
    · refine absurd ⟨?_, ?_⟩ h <;> nlinarith

theorem planeCurve_leftHeight_one :
    planeCurve leftHeight 1 = (1, 0, 0) ∧ planeCurve leftHeight (-1) = (-1, 0, 0) := by
  simp [planeCurve, leftHeight, closingBump_eq_zero (u := 1) ⟨by norm_num, by norm_num⟩,
    closingBump_eq_zero (u := -1) ⟨by norm_num, by norm_num⟩]

/-- The diagram crosses the sphere at the two ends of the diameter. -/
theorem fst_closingBands_seam (X Y : C) {p : ℝ × ℝ × ℝ} :
    (p ∈ Prod.fst '' closingBands X Y ∧ radSq p = 1) ↔
      p = (1, 0, 0) ∨ p = (-1, 0, 0) := by
  obtain ⟨e1, e2⟩ := planeCurve_leftHeight_one
  simp only [closingBands, image_union, image_fst_curveBand, mem_union, mem_image]
  constructor
  · rintro ⟨(⟨u, -, rfl⟩ | ⟨u, -, rfl⟩) | ⟨u, -, rfl⟩, h⟩
    · rcases (radSq_planeCurve_left_eq_one_iff u).1 h with rfl | rfl <;> simp [e1, e2]
    · rcases (radSq_planeCurve_left_eq_one_iff u).1 h with rfl | rfl <;> simp [e1, e2]
    · exact absurd h (radSq_planeCurve_right u).ne'
  · rintro (rfl | rfl)
    · exact ⟨Or.inl (Or.inl ⟨1, ⟨by norm_num, by norm_num⟩, e1⟩), by simp [radSq]⟩
    · exact ⟨Or.inl (Or.inr ⟨-1, ⟨by norm_num, by norm_num⟩, e2⟩), by simp [radSq]⟩

theorem outerParam_image (r : Fin 3) :
    outerParam r '' (Icc 0 1 ∩ outerCurve r ⁻¹' {v | 1 < radSq v}) =
      (![Ioc 1 (7 / 4), Ico (-(7 / 4)) (-1), Icc (-(7 / 4)) (7 / 4)] : Fin 3 → Set ℝ) r := by
  have hI : ∀ r' : Fin 3, r' ≠ 2 →
      Icc (0 : ℝ) 1 ∩ outerCurve r' ⁻¹' {v | 1 < radSq v} = Ioc 0 1 := fun r' hr => by
    ext s
    refine ⟨fun h => ⟨lt_of_le_of_ne h.1.1 fun h0 => ?_, h.1.2⟩,
      fun h => ⟨⟨h.1.le, h.2⟩, one_lt_radSq_outerCurve r' ⟨h.1.le, h.2⟩ fun _ => h.1.ne'⟩⟩
    have hv : 1 < radSq (outerCurve r' s) := h.2
    rw [← h0, outerCurve_start r' hr ⟨le_rfl, by norm_num⟩] at hv
    by_cases h0 : r' = 0 <;> simp [radSq, h0] at hv
  have hinv : (fun s : ℝ => (1 - 3 / 7 * s)⁻¹) '' Ioc 0 1 = Ioc 1 (7 / 4) := by
    ext u
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨(one_lt_inv₀ (by linarith [hs.2])).2 (by linarith [hs.1]), ?_⟩
      exact (inv_one_sub_mem ⟨hs.1.le, hs.2⟩).2
    · intro hu
      have h0 : (0 : ℝ) < u := zero_lt_one.trans hu.1
      refine ⟨7 / 3 * (1 - u⁻¹), ⟨?_, ?_⟩, ?_⟩
      · have := inv_lt_one_of_one_lt₀ hu.1
        linarith
      · have : (4 / 7 : ℝ) ≤ u⁻¹ := (le_inv_comm₀ (by norm_num) h0).2 (by linarith [hu.2])
        linarith
      · show (1 - 3 / 7 * (7 / 3 * (1 - u⁻¹)))⁻¹ = u
        rw [show 1 - 3 / 7 * (7 / 3 * (1 - u⁻¹)) = u⁻¹ by ring, inv_inv]
  match r with
  | 0 =>
    show (fun s : ℝ => (1 - 3 / 7 * s)⁻¹) '' _ = _
    rw [hI 0 (by decide), hinv]
    rfl
  | 1 =>
    show (Neg.neg ∘ fun s : ℝ => (1 - 3 / 7 * s)⁻¹) '' _ = _
    rw [hI 1 (by decide), image_comp, hinv, Set.image_neg_eq_neg, Set.neg_Ioc]
    rfl
  | 2 =>
    show (fun s : ℝ => 7 / 4 - 7 / 2 * s) '' _ = _
    have : Icc (0 : ℝ) 1 ∩ outerCurve 2 ⁻¹' {v | 1 < radSq v} = Icc 0 1 :=
      inter_eq_left.2 fun s hs => one_lt_radSq_outerCurve 2 hs fun h => absurd rfl h
    rw [this, image_sub_mul_Icc _ (by norm_num)]
    norm_num
    rfl

/-- **Off the sphere the ribbons are those inside and those outside.** -/
theorem sep_closingBands (X Y : C) :
    {z ∈ closingBands X Y | radSq z.1 ≠ 1} =
      (curveBand (planeCurve leftHeight) (0, 1, 0) (-1) (Ico (1 / 4) 1) X ∪
        curveBand (planeCurve leftHeight) (0, 1, 0) 1 (Ioc (-1) (-(1 / 4))) Y) ∪
      ⋃ r : Fin 3, curveBand (outerCurve r) (0, 1, 0) (-1)
        (Icc 0 1 ∩ outerCurve r ⁻¹' {v | 1 < radSq v}) ((![X, Y, X] : Fin 3 → C) r) := by
  have hout : ∀ r : Fin 3, curveBand (outerCurve r) (0, 1, 0) (-1)
      (Icc 0 1 ∩ outerCurve r ⁻¹' {v | 1 < radSq v}) ((![X, Y, X] : Fin 3 → C) r) =
      curveBand (planeCurve (outerHeight r)) (0, 1, 0) (-1 * (![1, -1, -1] : Fin 3 → ℝ) r)
        ((![Ioc 1 (7 / 4), Ico (-(7 / 4)) (-1), Icc (-(7 / 4)) (7 / 4)] : Fin 3 → Set ℝ) r)
        ((![X, Y, X] : Fin 3 → C) r) := fun r => by
    rw [← outerParam_image r,
      show outerCurve r = planeCurve (outerHeight r) ∘ outerParam r from rfl]
    exact curveBand_comp (by fin_cases r <;> simp)
      (fun s hs => ⟨(contDiffAt_outerParam r hs.1).differentiableAt (by simp),
        deriv_outerParam r hs.1⟩)
      fun s _ => differentiable_planeCurve (differentiable_outerHeight r) _
  have h1 : Icc (1 / 4 : ℝ) (7 / 4) ∩ planeCurve leftHeight ⁻¹' {v | radSq v ≠ 1} =
      Ico (1 / 4) 1 ∪ Ioc 1 (7 / 4) := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, ne_eq,
      radSq_planeCurve_left_eq_one_iff, mem_Icc, mem_union, mem_Ico, mem_Ioc]
    grind
  have h2 : Icc (-(7 / 4) : ℝ) (-(1 / 4)) ∩ planeCurve leftHeight ⁻¹' {v | radSq v ≠ 1} =
      Ico (-(7 / 4)) (-1) ∪ Ioc (-1) (-(1 / 4)) := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, ne_eq,
      radSq_planeCurve_left_eq_one_iff, mem_Icc, mem_union, mem_Ico, mem_Ioc]
    grind
  have h3 : Icc (-(7 / 4) : ℝ) (7 / 4) ∩ planeCurve rightHeight ⁻¹' {v | radSq v ≠ 1} =
      Icc (-(7 / 4)) (7 / 4) :=
    inter_eq_left.2 fun u _ => (radSq_planeCurve_right u).ne'
  have hsep : {z ∈ closingBands X Y | radSq z.1 ≠ 1} =
      curveBand (planeCurve leftHeight) (0, 1, 0) (-1) (Ico (1 / 4) 1 ∪ Ioc 1 (7 / 4)) X ∪
        curveBand (planeCurve leftHeight) (0, 1, 0) 1
          (Ico (-(7 / 4)) (-1) ∪ Ioc (-1) (-(1 / 4))) Y ∪
        curveBand (planeCurve rightHeight) (0, 1, 0) 1 (Icc (-(7 / 4)) (7 / 4)) X := by
    rw [← h1, ← h2, ← h3]
    simp only [closingBands, ← sep_curveBand]
    ext z
    simp only [mem_union, mem_ofPred_eq]
    tauto
  simp only [hout, hsep, curveBand_union]
  ext z
  simp [Fin.exists_fin_succ, outerHeight]
  tauto

/-! ### The chart -/

/-- The chart of the diagram in the 3-sphere. -/
def closingChart : ℝ × ℝ × ℝ → (BordismB.sphere 2).carrier :=
  closingLift ∘ closingMap

theorem isSpaceChart_closingChart :
    IsSpaceChart (BordismB.sphere 2).orientation closingChart univ where
  isOpen := isOpen_univ
  contMDiffOn := (contMDiff_closingLift.comp contDiff_closingMap.contMDiff).contMDiffOn
  injOn := (closingLift_injective.comp closingMap_injective).injOn
  preservesAt p _ := Manifold.Orientation.PreservesAt.comp (preservesAt_closingLift _)
    (preservesAt_space_of_det3_pos (det3_fderiv_closingMap p))
    (contMDiff_closingLift.mdifferentiableAt (by simp))
    ((contDiff_closingMap.differentiable (by simp)) p).mdifferentiableAt

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A drawing of the diagram as a closed decorated 3-sphere of weight `0`. -/
def closedDrawing
    (H : Diagram (RibbonDiagramB.boundary
      (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)))
      (RibbonDiagramB.boundary (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)))) :
    DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty where
  toBordismB := BordismB.sphere 2
  graph :=
    { bottom := RibbonDiagramB.boundary FreeMonoidalCategory.unit
      top := RibbonDiagramB.boundary FreeMonoidalCategory.unit
      diagram := H
      nhd := univ
      chart := fun _ => closingChart
      isOpen_nhd := isOpen_univ
      support_subset_nhd := subset_univ _
      contMDiffOn_chart := fun _ => isSpaceChart_closingChart.contMDiffOn
      injOn_chart := fun _ => isSpaceChart_closingChart.injOn
      preservesAt_chart := fun _ _ hp => isSpaceChart_closingChart.preservesAt _ hp
      bottom_end := fun _ ha => False.elim ha
      marks_bottom := fun _ hp => False.elim hp
      top_end := fun _ ha => False.elim ha
      marks_top := fun _ hp => False.elim hp }
  weight := 0

/-- The coupons of the diagram stand upright in the plane of the centres. -/
theorem exists_flatPlaque_closingExpr {X Y : C} (g : 𝟙_ C ⟶ X ⊗ Xᘁ) (e : X ⟶ Yᘁ)
    (f : Yᘁ ⊗ Xᘁ ⟶ 𝟙_ C) {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C}
    (hw : w ∈ (closingExpr g e f).figure.2) :
    ∃ a t ww hh : ℝ, 0 < hh ∧
      w.1 = unitSquare.domRestrict (flatPlaque (1 / 2, a, t) ww hh) := by
  have key : ∀ (S : ℝ × ℝ → ℝ × ℝ × ℝ) (a t ww hh : ℝ), 0 < hh →
      (∀ q ∈ unitSquare, closingMap (flatPlaque (1 / 2, a, t) ww hh q) = S q) →
      closingMap ∘ w.1 = unitSquare.domRestrict S → ∃ a t ww hh : ℝ, 0 < hh ∧
        w.1 = unitSquare.domRestrict (flatPlaque (1 / 2, a, t) ww hh) :=
    fun S a t ww hh hp he hS => ⟨a, t, ww, hh, hp,
      funext fun q => closingMap_injective ((congrFun hS q).trans (he q.1 q.2).symm)⟩
  have h : (closingMap ∘ w.1, w.2) ∈ ((closingExpr g e f).figure.map closingMap).2 :=
    ⟨w, hw, rfl⟩
  rw [figure_map_closingMap] at h
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at h
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · refine key _ (1 / 4) (1 / 6) (1 / 2) (1 / 6) (by norm_num) (fun q _ => ?_) h
    simp [closingMap, flatPlaque, startSquare]
    exact ⟨by ring, by congr 1; ring⟩
  · refine key _ (1 / 8) (7 / 12) (1 / 4) (1 / 12) (by norm_num) (fun q hq => ?_) h
    simp [closingMap, flatPlaque, middleSquare]
    refine ⟨by ring, ?_⟩
    rw [sideProfile_of_le (by linarith [hq.1.2])]
    ring
  · refine key _ (1 / 4) (11 / 12) (1 / 2) (1 / 24) (by norm_num) (fun q _ => ?_) h
    simp [closingMap, flatPlaque, stopSquare]
    exact ⟨by ring, by congr 1; ring⟩

end DefectTQFT.ArcBall

end
