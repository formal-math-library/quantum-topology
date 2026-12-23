/-
A ribbon over the centre of the square that turns once.
-/
import Canon.DefectTQFT.Proofs.FRS.DrawingFamily
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedEvaluation
import Canon.Lemmas.RibbonGraph.MovingHomotopy
import Canon.Lemmas.RibbonGraph.ZigzagTwistFigure

/-!
# A ribbon that turns once

The vertical ribbon over the centre of the square whose framing makes one turn, at whatever
heights inside the cube, has the twist as its value, and one whose framing rests has the identity.

## Main definitions

* `DefectTQFT.RT.pointTurn`: the turning ribbon.
* `DefectTQFT.RT.turnColumn`: its figure in the column.

## Main results

* `DefectTQFT.RT.drawingColumn_pointTurn`: the figure of a drawing of it in the column.
* `DefectTQFT.RT.presentedVal_pointTurn`: the value of a full turn.
* `DefectTQFT.RT.presentedVal_pointTurn_rest`: the value without a turn.
-/

open scoped ContDiff
open CategoryTheory MonoidalCategory Set RibbonGraphB DGGPR.Spanning

noncomputable section

universe v u

namespace DefectTQFT.RT

variable {C : Type u}

/-- The object with one point at the centre, of colour `X` and direction `+`. -/
abbrev centrePoint (X : C) : Boundary C :=
  Boundary.point (1 / 2, 1 / 2) RibbonDiagramB.centre_mem_openSquare X true

theorem isCentred_centrePoint (X : C) : (centrePoint X).IsCentred :=
  Boundary.isCentred_of_pts_eq_singleton rfl

/-- An angle that rests near the two ends of the cube, there at multiples of a full turn. -/
def IsRestingAngle (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ ∃ δ > (0 : ℝ), ∀ t,
    (t ≤ δ → φ t = φ 0 ∧ Real.cos (φ t) = 1 ∧ Real.sin (φ t) = 0) ∧
      (1 - δ ≤ t → φ t = φ 1 ∧ Real.cos (φ t) = 1 ∧ Real.sin (φ t) = 0)

theorem isRestingAngle_zero : IsRestingAngle fun _ => 0 :=
  ⟨contDiff_const, 1, one_pos, fun _ => by simp⟩

/-- The ribbon over the centre whose framing has the angle `φ`. -/
def pointTurn (X : C) {φ : ℝ → ℝ} (h : IsRestingAngle φ) : MovingPoints (Fin 1) C where
  pos _ _ := (1 / 2, 1 / 2)
  frame _ t := (Real.cos (φ t), Real.sin (φ t))
  colour _ := X
  dir _ := true
  pos_contDiff _ := contDiff_const
  frame_contDiff _ := (Real.contDiff_cos.comp h.1).prodMk (Real.contDiff_sin.comp h.1)
  pos_mem _ _ := RibbonDiagramB.centre_mem_openSquare
  frame_ne_zero _ t e := by
    simp only [Prod.mk_eq_zero] at e
    simpa [e.1, e.2] using Real.sin_sq_add_cos_sq (φ t)
  pos_injective i j _ _ := Subsingleton.elim i j
  const_near := by
    obtain ⟨δ, hδ, hr⟩ := h.2
    exact ⟨δ, hδ, fun _ t => ⟨fun ht => ⟨rfl, by simp only [((hr t).1 ht).1]⟩,
      fun ht => ⟨rfl, by simp only [((hr t).2 ht).1]⟩⟩⟩

theorem pts_boundary_pointTurn (X : C) {φ : ℝ → ℝ} (h : IsRestingAngle φ) :
    (centrePoint X).pts = ((pointTurn X h).boundary 0).pts ∧
      (centrePoint X).pts = ((pointTurn X h).boundary 1).pts := by
  obtain ⟨δ, hδ, hr⟩ := h.2
  have h0 := ((hr 0).1 hδ.le).2
  have h1 := ((hr 1).2 (by linarith)).2
  constructor <;>
    simp [centrePoint, Boundary.point, MovingPoints.boundary, pointTurn, h0.1, h0.2, h1.1, h1.2,
      range_const]

variable [Category.{v} C]

/-- The figure in the column of the ribbon over the centre whose framing has the angle `φ`. -/
def turnColumn (X : C) (φ : ℝ → ℝ) : Figure C :=
  ({z | ∃ t ∈ Ioo (-1 : ℝ) 2, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
    z = ((1 / 2, 1 / 2, t), (0, 0, x), (y * Real.cos (φ t), y * Real.sin (φ t), w), X)}, ∅)

theorem mem_figure_pointTurn (X : C) {φ : ℝ → ℝ} (h : IsRestingAngle φ)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (pointTurn X h).figure.1 ↔ ∃ t ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
      z = ((1 / 2, 1 / 2, t), (0, 0, x), (y * Real.cos (φ t), y * Real.sin (φ t), w), X) := by
  have hv : ∀ t, (pointTurn X h).velocity 0 t = (0, 0, 1) := fun t => by
    show ((deriv (fun _ => ((1 / 2 : ℝ), (1 / 2 : ℝ))) t).1, _, (1 : ℝ)) = _
    simp [pointTurn]
  constructor
  · rintro ⟨i, t, ht, x, hx, y, hy, w, rfl⟩
    obtain rfl := Fin.fin_one_eq_zero i
    refine ⟨t, ht, x, hx, y, hy, w, ?_⟩
    rw [hv]
    simp [pointTurn, MovingPoints.curve, MovingPoints.normal, outward]
  · rintro ⟨t, ht, x, hx, y, hy, w, rfl⟩
    refine ⟨0, t, ht, x, hx, y, hy, w, ?_⟩
    rw [hv]
    simp [pointTurn, MovingPoints.curve, MovingPoints.normal, outward]

theorem mem_cylinder_centrePoint (X : C) (a : ℝ)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ ((centrePoint X).cylinder.map (shift a)).1 ↔
      ∃ t ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ w : ℝ,
        z = ((1 / 2, 1 / 2, t + a), (0, 0, x), (y, 0, w), X) := by
  have hd : ∀ p v, fderiv ℝ (shift a) p v = v := fun p v => by
    rw [show shift a = fun p => p + (0, 0, a) from funext fun p => by simp [shift, Prod.add_def],
      fderiv_add_const, fderiv_fun_id]
    rfl
  simp only [Figure.map, mem_image, Boundary.cylinder, centrePoint, Boundary.point,
    mem_ofPred_eq, mem_singleton_iff, exists_eq_left, outward, if_true, mul_one, mul_zero]
  constructor
  · rintro ⟨_, ⟨t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    exact ⟨t, ht, x, hx, y, hy, w, by simp [shift, hd]⟩
  · rintro ⟨t, ht, x, hx, y, hy, w, rfl⟩
    exact ⟨_, ⟨t, ht, x, hx, y, hy, w, rfl⟩, by simp [shift, hd]⟩

/-- **The figure in the column** of a drawing of the turning ribbon. -/
theorem drawingColumn_pointTurn [MonoidalCategory C] [RightRigidCategory C] (X : C)
    {φ : ℝ → ℝ} (h : IsRestingAngle φ) {D : Diagram (centrePoint X) (centrePoint X)}
    (hD : D.figure = (pointTurn X h).figure) :
    drawingColumn (centrePoint X) (centrePoint X) D.figure = turnColumn X φ := by
  obtain ⟨δ, hδ, hr⟩ := h.2
  refine Prod.ext (Set.ext fun z => ?_) (by rw [hD]; rfl)
  simp only [drawingColumn, turnColumn, hD, mem_ofPred_eq, mem_union, mem_cylinder_centrePoint,
    mem_figure_pointTurn]
  constructor
  · rintro ⟨(⟨t, ht, x, hx, y, hy, w, rfl⟩ | ⟨t, ht, x, hx, y, hy, w, rfl⟩) |
      ⟨t, ht, x, hx, y, hy, w, rfl⟩, hc⟩
    · obtain ⟨-, hc⟩ := hc
      exact ⟨t + -1, hc, x, hx, y, hy, w, by
        simp [((hr (t + -1)).1 (by linarith [ht.2])).2]⟩
    · exact ⟨t, hc.2, x, hx, y, hy, w, rfl⟩
    · obtain ⟨-, hc⟩ := hc
      exact ⟨t + 1, hc, x, hx, y, hy, w, by simp [((hr (t + 1)).2 (by linarith [ht.1])).2]⟩
  · rintro ⟨t, ht, x, hx, y, hy, w, rfl⟩
    refine ⟨?_, by simp only [columnSlab, mem_ofPred_eq, unitSquare, mem_prod, mem_Icc]
                   exact ⟨by norm_num, ht⟩⟩
    rcases lt_or_ge t 0 with h0 | h0
    · exact Or.inl (Or.inl ⟨t + 1, ⟨by linarith [ht.1], by linarith⟩, x, hx, y, hy, w, by
        simp [((hr t).1 (by linarith)).2]⟩)
    rcases le_or_gt t 1 with h1 | h1
    · exact Or.inl (Or.inr ⟨t, ⟨h0, h1⟩, x, hx, y, hy, w, rfl⟩)
    · exact Or.inr ⟨t - 1, ⟨by linarith, by linarith [ht.2]⟩, x, hx, y, hy, w, by
        simp [((hr t).2 (by linarith)).2]⟩

variable [MonoidalCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) (X : C) {φ : ℝ → ℝ}
  (h : IsRestingAngle φ) {D : Diagram (centrePoint X) (centrePoint X)}
  (hD : D.figure = (pointTurn X h).figure)

include h hD in
/-- **The value without a turn.** -/
theorem presentedVal_pointTurn_rest (h0 : ∀ t, φ t = 0) :
    D.presentedVal hθ (isCentred_centrePoint X) (isCentred_centrePoint X) = 𝟙 _ := by
  refine (isCentredEvaluation_presentedVal hθ).upright (isCentred_centrePoint X)
    (isCentred_centrePoint X) D rfl rfl (by rw [hD]; rfl) fun z hz => ?_
  rw [hD, mem_figure_pointTurn] at hz
  obtain ⟨t, -, x, hx, y, hy, w, rfl⟩ := hz
  exact ⟨rfl, hx.ne', by simpa [h0] using hy⟩

include h hD in
/-- **The value of a full turn.** -/
theorem presentedVal_pointTurn (h0 : φ 0 = 0) (h1 : φ 1 = 2 * Real.pi) :
    D.presentedVal hθ (isCentred_centrePoint X) (isCentred_centrePoint X) =
      θ.hom.app (centrePoint X).evalObj := by
  set ψ : ℝ → ℝ := fun t => 2 * Real.pi * smoothStep (4 / 9) (5 / 9) t
  have hψl : ∀ t ≤ (4 / 9 : ℝ), ψ t = 0 := fun t ht => by
    simp [ψ, smoothStep_of_le (show (4 / 9 : ℝ) < 5 / 9 by norm_num) ht]
  have hψr : ∀ t ≥ (5 / 9 : ℝ), ψ t = 2 * Real.pi := fun t ht => by
    simp [ψ, smoothStep_of_ge (show (4 / 9 : ℝ) < 5 / 9 by norm_num) ht]
  have hψ : IsRestingAngle ψ := by
    refine ⟨contDiff_const.mul (contDiff_smoothStep _ _), 4 / 9, by norm_num, fun t =>
      ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · simp [hψl t ht, hψl 0 (by norm_num)]
    · simp [hψr t (by linarith), hψr 1 (by norm_num)]
  obtain ⟨E, hE⟩ := (pointTurn X hψ).exists_diagram (centrePoint X) (centrePoint X)
    (pts_boundary_pointTurn X hψ).1 (pts_boundary_pointTurn X hψ).2
  have hP : (centrePoint X).pts = {((1 / 2, 1 / 2), (1, 0), X, true)} := rfl
  have hfig : E.figure = (centrePoint X).tubeFigure Block.fullTurn := by
    refine hE.trans (Prod.ext (Set.ext fun z => ?_) (Boundary.tubeFigure_snd _ _).symm)
    have hd : ∀ t : ℝ, deriv (fun s : ℝ => (((1 / 2 : ℝ), (1 / 2 : ℝ), s) : ℝ × ℝ × ℝ)) t =
        (0, 0, 1) := deriv_vertical_line (1 / 2, 1 / 2)
    have hs : ∀ t, 0 < Block.turnScale t := fun t => by
      rw [Block.turnScale]
      linarith [smoothStep_le_one (1 / 9) (2 / 9) t, smoothStep_nonneg (7 / 9) (8 / 9) t]
    rw [mem_figure_pointTurn, Boundary.mem_tubeFigure_single hP Block.contDiff_fullTurn]
    simp only [hd, Block.fullTurn_lin_one_zero, Block.tube, Block.fullTurn_app_centre,
      outward, if_true, mul_one, Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, add_zero,
      zero_add]
    constructor
    · rintro ⟨t, ht, x, hx, y, hy, w, rfl⟩
      refine ⟨t, ht, x, hx, y / Block.turnScale t, div_pos hy (hs t), w, ?_⟩
      rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (hs t).ne']
      rfl
    · rintro ⟨t, ht, x, hx, y, hy, w, rfl⟩
      refine ⟨t, ht, x, hx, y * Block.turnScale t, mul_pos hy (hs t), w, ?_⟩
      rw [mul_assoc, mul_assoc]
      rfl
  rw [← (isCentredEvaluation_presentedVal hθ).twist (centrePoint X) X true hP
    (isCentred_centrePoint X) E hfig]
  obtain ⟨δ, hδ, hr⟩ := h.2
  have hl : ∀ u t : ℝ, t ≤ min δ (4 / 9) → (1 - u) * φ t + u * ψ t = 0 := fun u t ht => by
    rw [((hr t).1 (ht.trans (min_le_left _ _))).1, h0, hψl t (ht.trans (min_le_right _ _))]
    ring
  have hu : ∀ u t : ℝ, 1 - min δ (4 / 9) ≤ t → (1 - u) * φ t + u * ψ t = 2 * Real.pi :=
    fun u t ht => by
    rw [((hr t).2 (by linarith [min_le_left δ (4 / 9)])).1, h1,
      hψr t (by linarith [min_le_right δ (4 / 9)])]
    ring
  have hm : 0 < min δ (4 / 9) := lt_min hδ (by norm_num)
  refine MovingPoints.presentedVal_eq_of_homotopy hθ (fun _ _ => (1 / 2, 1 / 2))
    (fun _ z => (Real.cos ((1 - z.1) * φ z.2 + z.1 * ψ z.2),
      Real.sin ((1 - z.1) * φ z.2 + z.1 * ψ z.2)))
    (fun _ => contDiff_const) (fun _ => ?_) (fun _ _ _ _ => RibbonDiagramB.centre_mem_openSquare)
    (fun _ u _ t e => ?_) (fun i j _ _ _ _ => Subsingleton.elim i j)
    ⟨min δ (4 / 9), hm, fun _ u _ t => ⟨fun ht => ⟨rfl, ?_⟩, fun ht => ⟨rfl, ?_⟩⟩⟩
    (pointTurn X h) (pointTurn X hψ) rfl rfl (fun _ t => ⟨rfl, by simp [pointTurn]⟩)
    (fun _ t => ⟨rfl, by simp [pointTurn]⟩) _ _ (pts_boundary_pointTurn X h).1
    (pts_boundary_pointTurn X h).2 hD hE
  · have hA : ContDiff ℝ ∞ fun z : ℝ × ℝ => (1 - z.1) * φ z.2 + z.1 * ψ z.2 :=
      ((contDiff_const.sub contDiff_fst).mul (h.1.comp contDiff_snd)).add
        (contDiff_fst.mul (hψ.1.comp contDiff_snd))
    exact (Real.contDiff_cos.comp hA).prodMk (Real.contDiff_sin.comp hA)
  · simp only [Prod.mk_eq_zero] at e
    simpa [e.1, e.2] using Real.sin_sq_add_cos_sq ((1 - u) * φ t + u * ψ t)
  · simp only [hl u t ht, hl 0 0 hm.le]
  · simp only [hu u t ht, hu 0 1 (by linarith)]

end DefectTQFT.RT

end
