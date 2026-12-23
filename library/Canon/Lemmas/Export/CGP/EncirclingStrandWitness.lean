/-
A strand through a circle: an encircling picture with a non-empty bundle.
-/
import Canon.Lemmas.Export.CGP.BoxDrawing
import Canon.Lemmas.Export.CGP.EncirclingPictureWitness
import Canon.Lemmas.RibbonDiagram.UprightFigure
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.InManifoldMap
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# A strand through the circle

The closure of one strand is drawn twice, once with the plain strand and once with the encircling
tangle in a small box on the strand.  A chart of space takes this box onto the model cube, and the
two pictures agree outside it.  So the plain picture, moved back by the standard chart, is a
straight bundle of one strand that is pictured with a circle round it.

## Main results

* `Export.exists_isEncirclingPicture_strand`: a bundle of one upward strand has an encircling
  picture, for either orientation of the circle.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open Skein (ofCoords3 ofCoords3_apply)
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace Export.EncirclingStrand

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The row of one upward strand, bracketed as the rows of bundles are. -/
abbrev strandRow (X : C) : FreeMonoidalCategory (C × Bool) :=
  (FreeMonoidalCategory.of (X, true)).tensor FreeMonoidalCategory.unit

/-- The closure of an upward strand with the tangle `T` in a box on the strand. -/
def sheath (X : C) (T : RibbonDiagramB C (strandRow X) (strandRow X)) :
    RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  open RibbonDiagramB in
  (cup X).comp
    ((((struct (ρ_ (FreeMonoidalCategory.of (X, true))).inv).comp
        (T.comp (struct (ρ_ (FreeMonoidalCategory.of (X, true))).hom))).tensor
        (RibbonDiagramB.id (FreeMonoidalCategory.of (X, false)))).comp
      ((crossing (FreeMonoidalCategory.of (X, true)) (FreeMonoidalCategory.of (X, false))).comp
        (cap X)))

/-! ### Boxes in the cube -/

/-- The retraction of the cube onto a box in the second and third coordinates. -/
def boxMap (c d e f : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, c + d * p.2.1, e + f * p.2.2)

/-- The linear part of a retraction onto a box. -/
def boxVec (d f : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (v.1, d * v.2.1, f * v.2.2)

/-- The coloured framed points of a figure, retracted onto a box. -/
def boxed (c d e f : ℝ) (F : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  (fun z => (boxMap c d e f z.1, boxVec d f z.2.1, boxVec d f z.2.2.1, z.2.2.2)) '' F

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem boxed_union (c d e f : ℝ) (F G : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)) :
    boxed c d e f (F ∪ G) = boxed c d e f F ∪ boxed c d e f G :=
  image_union _ _ _

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem boxed_boxed (c d e f c' d' e' f' : ℝ)
    (F : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)) :
    boxed c d e f (boxed c' d' e' f' F) =
      boxed (c + d * c') (d * d') (e + f * e') (f * f') F := by
  simp only [boxed, image_image]
  refine image_congr fun z _ => ?_
  simp only [boxMap, boxVec, Prod.mk.injEq]
  exact ⟨⟨trivial, by ring, by ring⟩, ⟨trivial, by ring, by ring⟩,
    ⟨trivial, by ring, by ring⟩, trivial⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem map_squeeze_fst (top : Bool) (F : Figure C) :
    (F.map (squeeze top)).1 = boxed 0 1 (level top / 2) (1 / 2) F.1 := by
  rw [Figure.map_squeeze]
  refine image_congr fun z _ => ?_
  simp only [boxMap, boxVec, squeeze, squeezeL_apply, Prod.mk.injEq]
  exact ⟨⟨trivial, by ring, by ring⟩, ⟨trivial, by ring, by ring⟩,
    ⟨trivial, by ring, by ring⟩, trivial⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem map_tube_fst (b : ℝ) (F : Figure C) :
    (F.map (Block.tube fun _ => Block.rect 0 1 b (1 / 2))).1 = boxed b (1 / 2) 0 1 F.1 := by
  rw [Figure.map_tube_rect]
  refine image_congr fun z _ => ?_
  simp only [boxMap, boxVec, Prod.mk.injEq]
  exact ⟨⟨trivial, by ring, by ring⟩, ⟨trivial, by ring, by ring⟩,
    ⟨trivial, by ring, by ring⟩, trivial⟩

/-- The pieces of the closure that surround the box of the tangle. -/
def surround (X : C) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  open RibbonDiagramB in
  boxed 0 1 0 (1 / 2) (cup X).figure.1 ∪
    boxed 0 (1 / 2) (1 / 2) (1 / 8) (struct (ρ_ (FreeMonoidalCategory.of (X, true))).inv).figure.1 ∪
    boxed 0 (1 / 2) (11 / 16) (1 / 16)
      (struct (ρ_ (FreeMonoidalCategory.of (X, true))).hom).figure.1 ∪
    boxed (1 / 2) (1 / 2) (1 / 2) (1 / 4)
      (RibbonDiagramB.id (FreeMonoidalCategory.of (X, false))).figure.1 ∪
    boxed 0 1 (3 / 4) (1 / 8)
      (crossing (FreeMonoidalCategory.of (X, true)) (FreeMonoidalCategory.of (X, false))).figure.1 ∪
    boxed 0 1 (7 / 8) (1 / 8) (cap X).figure.1

/-- The closure consists of the surrounding pieces and of the tangle in its box. -/
theorem sheath_figure_fst (X : C) (T : RibbonDiagramB C (strandRow X) (strandRow X)) :
    (sheath X T).figure.1 = surround X ∪ boxed 0 (1 / 2) (5 / 8) (1 / 16) T.figure.1 := by
  simp only [sheath, RibbonDiagramB.figure, Prod.fst_sup, sup_eq_union, Block.lHalf, Block.rHalf,
    map_squeeze_fst, map_tube_fst, boxed_union, boxed_boxed, surround, level]
  norm_num
  ac_rfl

/-! ### The box and the chart -/

/-- The lanes of one strand in the box: an increasing map that takes `1 / 4` to `0`. -/
def lane (y : ℝ) : ℝ :=
  2 * y - 1 + 2 * √2 / 5 * Real.sin (Real.pi * y) + 1 / 10 * Real.sin (2 * Real.pi * y)

/-- The derivative of the lane map. -/
def laneSlope (y : ℝ) : ℝ :=
  2 + 2 * √2 / 5 * (Real.cos (Real.pi * y) * Real.pi) +
    1 / 10 * (Real.cos (2 * Real.pi * y) * (2 * Real.pi))

theorem contDiff_lane : ContDiff ℝ ∞ lane := by
  unfold lane
  fun_prop

theorem hasDerivAt_lane (y : ℝ) : HasDerivAt lane (laneSlope y) y := by
  have h1 := ((hasDerivAt_id y).const_mul Real.pi).sin.const_mul (2 * √2 / 5)
  have h2 := ((hasDerivAt_id y).const_mul (2 * Real.pi)).sin.const_mul (1 / 10 : ℝ)
  have h0 := ((hasDerivAt_id y).const_mul (2 : ℝ)).sub_const 1
  refine ((h0.add h1).add h2).congr_deriv ?_
  simp [laneSlope]

theorem laneSlope_pos (y : ℝ) : 0 < laneSlope y := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hp0 := Real.pi_pos
  have hd : Real.pi ^ 2 * (16 / 25) < Real.pi * (16 / 5) := by nlinarith [Real.pi_lt_four]
  have hA : 0 < 4 * (2 * Real.pi / 5) := by positivity
  refine pos_of_mul_pos_right ?_ hA.le
  rw [laneSlope, show 2 * Real.pi * y = 2 * (Real.pi * y) by ring, Real.cos_two_mul]
  nlinarith [sq_nonneg (2 * (2 * Real.pi / 5) * Real.cos (Real.pi * y) + 2 * √2 / 5 * Real.pi)]

theorem strictMono_lane : StrictMono lane :=
  strictMono_of_deriv_pos fun y => by
    rw [(hasDerivAt_lane y).deriv]
    exact laneSlope_pos y

theorem lane_zero : lane 0 = -1 := by simp [lane]

theorem lane_one : lane 1 = 1 := by
  norm_num [lane, Real.sin_pi, Real.sin_two_pi]

theorem lane_quarter : lane (1 / 4) = 0 := by
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  rw [lane, show Real.pi * (1 / 4) = Real.pi / 4 by ring,
    show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_four, Real.sin_pi_div_two]
  nlinarith

/-- The coordinates of the chart that takes the box of the tangle onto the model cube. -/
def boxCoords (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (2 * p.1 - 1, lane (2 * p.2.1), 2 * (16 * (p.2.2 - 5 / 8)) - 1)

/-- The chart that takes the box of the tangle onto the model cube. -/
def boxChart (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ofCoords3 (boxCoords p)

theorem fderiv_boxCoords (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ boxCoords p v = (2 * v.1, laneSlope (2 * p.2.1) * 2 * v.2.1, 32 * v.2.2) := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_separate (p := p) (a := fun x => 2 * x - 1)
    (b := fun y => lane (2 * y)) (e := fun t => 2 * (16 * (t - 5 / 8)) - 1)
    (((hasDerivAt_id' p.1).const_mul (2 : ℝ)).sub_const 1)
    ((hasDerivAt_lane (2 * p.2.1)).comp p.2.1 ((hasDerivAt_id' p.2.1).const_mul (2 : ℝ)))
    (((((hasDerivAt_id' p.2.2).sub_const (5 / 8)).const_mul (16 : ℝ)).const_mul (2 : ℝ)).sub_const
      1)
  rw [show fderiv ℝ boxCoords p = L from hL.fderiv, hLv]
  norm_num

theorem contDiff_boxCoords : ContDiff ℝ ∞ boxCoords := by
  unfold boxCoords
  have := contDiff_lane
  fun_prop

theorem contMDiff_boxChart : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ boxChart :=
  contMDiff_iff_contDiff.2 ((ofCoords3 : (ℝ × ℝ × ℝ) →L[ℝ] _).contDiff.comp contDiff_boxCoords)

theorem injective_boxChart : Function.Injective boxChart := fun p q h => by
  have h' := injective_ofCoords3 h
  simp only [boxCoords, Prod.mk.injEq] at h'
  have hy := strictMono_lane.injective h'.2.1
  exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith [h'.2.2]))

theorem preserves_boxChart (p : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.euclidean 3) boxChart p := by
  refine Manifold.Orientation.PreservesAt.comp (preserves_ofCoords3 _)
    (preservesAt_space_of_det3_pos (f := boxCoords) (q := p) ?_)
    (ofCoords3.contMDiff.mdifferentiable (n := (⊤ : ℕ∞)) (by simp) _)
    ((contDiff_boxCoords.differentiable (by simp)) p).mdifferentiableAt
  simp only [fderiv_boxCoords, det3]
  have := laneSlope_pos (2 * p.2.1)
  nlinarith

theorem cubeToModel_eq (g : ℝ → ℝ) :
    cubeToModel g = fun p => ofCoords3 (2 * p.1 - 1, g p.2.1, 2 * p.2.2 - 1) :=
  funext fun _ => by rw [ofCoords3_apply]; rfl

/-- On the box the chart is the map of the cube onto the model cube. -/
theorem boxChart_boxMap (p : ℝ × ℝ × ℝ) :
    boxChart (boxMap 0 (1 / 2) (5 / 8) (1 / 16) p) = cubeToModel lane p := by
  rw [cubeToModel_eq]
  simp only [boxChart, boxCoords, boxMap]
  congr 1
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact congrArg lane (by ring)
  · ring

/-- The differential of the map of the cube onto the model cube. -/
theorem mfderiv_cubeToModel (p v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (cubeToModel lane) p v : EuclideanSpace ℝ (Fin 3)) =
      ofCoords3 (2 * v.1, laneSlope p.2.1 * v.2.1, 2 * v.2.2) := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_separate (p := p) (a := fun x => 2 * x - 1)
    (b := lane) (e := fun t => 2 * t - 1)
    (((hasDerivAt_id' p.1).const_mul (2 : ℝ)).sub_const 1) (hasDerivAt_lane p.2.1)
    (((hasDerivAt_id' p.2.2).const_mul (2 : ℝ)).sub_const 1)
  rw [mfderiv_eq_fderiv, cubeToModel_eq]
  refine (DFunLike.congr_fun
    ((ofCoords3 : (ℝ × ℝ × ℝ) →L[ℝ] _).hasFDerivAt.comp p hL).fderiv v).trans ?_
  refine congrArg ofCoords3 ((hLv v).trans ?_)
  simp

/-- On the box the differential of the chart is that of the map of the cube. -/
theorem mfderiv_boxChart_boxVec (p v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) boxChart (boxMap 0 (1 / 2) (5 / 8) (1 / 16) p)
        (boxVec (1 / 2) (1 / 16) v) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (cubeToModel lane) p v := by
  rw [mfderiv_cubeToModel, mfderiv_eq_fderiv,
    show boxChart = ofCoords3 ∘ boxCoords from rfl,
    ((ofCoords3 : (ℝ × ℝ × ℝ) →L[ℝ] _).hasFDerivAt.comp _
      ((contDiff_boxCoords.differentiable (by simp)) _).hasFDerivAt).fderiv]
  refine congrArg ofCoords3 ((fderiv_boxCoords _ _).trans ?_)
  simp only [boxMap, boxVec]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · rw [show 2 * (0 + 1 / 2 * p.2.1) = p.2.1 by ring]
    ring
  · ring

/-- The chart takes a point into the closed model cube when it lies in the box. -/
theorem boxChart_mem_closed_iff (p : ℝ × ℝ × ℝ) :
    (∀ i, |boxChart p i| ≤ 1) ↔
      p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2.1 ∈ Icc (0 : ℝ) (1 / 2) ∧
        p.2.2 ∈ Icc (5 / 8 : ℝ) (11 / 16) := by
  have hl : ∀ y, |lane y| ≤ 1 ↔ 0 ≤ y ∧ y ≤ 1 := fun y => by
    rw [abs_le, ← lane_zero]
    nth_rewrite 1 [← lane_one]
    rw [strictMono_lane.le_iff_le, strictMono_lane.le_iff_le]
  simp only [boxChart, ofCoords3_apply, boxCoords, Fin.forall_fin_succ, IsEmpty.forall_iff,
    and_true]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, hl, abs_le, mem_Icc]
  constructor <;> rintro ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Points of the open cube of the tangle go into the open model cube. -/
theorem cubeToModel_mem_open {p : ℝ × ℝ × ℝ} (hp : p ∈ openCube) :
    cubeToModel lane p ∈ openModelCube := by
  obtain ⟨⟨⟨a, b⟩, c, d⟩, e, f⟩ := hp
  intro i
  have h0 := strictMono_lane c
  have h1 := strictMono_lane d
  rw [lane_zero] at h0
  rw [lane_one] at h1
  rw [abs_lt]
  fin_cases i <;> simp [cubeToModel] <;> constructor <;> linarith

/-! ### The two closures -/

/-- A point of a drawn figure lies over the open square between the two faces. -/
theorem mem_range_of_mem_figure {X Y : FreeMonoidalCategory (C × Bool)}
    (D : RibbonDiagramB C X Y) {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ D.figure.1) :
    (z.1.1, z.1.2.1) ∈ openSquare ∧ z.1.2.2 ∈ Icc (0 : ℝ) 1 ∧
      (z.1 ∈ openCube ∨ z.1.2.2 = level false ∨ z.1.2.2 = level true) := by
  obtain ⟨E, hE⟩ := RibbonDiagramB.isDrawn D
  rw [← hE] at hz
  rcases E.mem_openCube_or_vertical_of_mem_figure hz with h | ⟨h, ht, -⟩
  · exact ⟨h.1, Ioo_subset_Icc_self h.2, Or.inl h⟩
  · refine ⟨h, ?_, Or.inr (by simpa [level] using ht)⟩
    rcases ht with ht | ht <;> rw [ht] <;> simp

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The element of the figure of a vertical ribbon moved along it to another height. -/
theorem mem_cylinder_of_height {A : Boundary C}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ A.cylinder.1) {t k : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hk : 0 < k) :
    ((z.1.1, z.1.2.1, t), boxVec 1 k z.2.1, boxVec 1 k z.2.2.1, z.2.2.2) ∈ A.cylinder.1 := by
  obtain ⟨a, ha, t₀, -, x, hx, y, hy, w, rfl⟩ := hz
  exact ⟨a, ha, t, ht, k * x, mul_pos hk hx, y, hy, k * w, by simp [boxVec, mul_assoc]⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The row of one strand has the point of the left half. -/
theorem boundary_strandRow_pts (X : C) :
    (RibbonDiagramB.boundary (strandRow X)).pts = {((1 / 2, 1 / 4), (1, 0), X, true)} := by
  show Boundary.movePt Block.lHalf '' {((1 / 2, 1 / 2), (1, 0), X, true)} ∪
    Boundary.movePt Block.rHalf '' ∅ = _
  norm_num [Boundary.movePt, Block.lHalf, Block.app_rect, Block.lin_rect]

/-- The part of the closure over the closed model cube is the tangle in its box. -/
theorem mem_box_of_mem_closed (X : C) (T : RibbonDiagramB C (strandRow X) (strandRow X))
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (sheath X T).figure.1)
    (hK : ∀ i, |boxChart z.1 i| ≤ 1) : z ∈ boxed 0 (1 / 2) (5 / 8) (1 / 16) T.figure.1 := by
  obtain ⟨-, ⟨-, hy⟩, ht0, ht1⟩ := (boxChart_mem_closed_iff _).1 hK
  rw [sheath_figure_fst] at hz
  rcases hz with (((((h | h) | h) | h) | h) | h) | h
  all_goals (obtain ⟨q, hq, rfl⟩ := h)
  all_goals simp only [boxMap] at hy ht0 ht1
  · linarith [(mem_range_of_mem_figure _ hq).2.1.2]
  · have hlev : q.1.2.2 = level true := le_antisymm
      (mem_range_of_mem_figure _ hq).2.1.2 (by simp only [level, if_true]; linarith)
    have hcyl := (RibbonDiagramB.mem_figure_iff_of_height_eq_level _ true hlev).1 hq
    refine ⟨((q.1.1, q.1.2.1, 0), boxVec 1 2 q.2.1, boxVec 1 2 q.2.2.1, q.2.2.2),
      (RibbonDiagramB.mem_figure_iff_of_height_eq_level T false (by simp [level])).2
        (mem_cylinder_of_height hcyl ⟨le_rfl, zero_le_one⟩ two_pos), ?_⟩
    simp only [boxMap, boxVec, level, if_true] at hlev ⊢
    simp only [Prod.mk.injEq, hlev]
    norm_num
    constructor <;> ring
  · have hlev : q.1.2.2 = level false := le_antisymm
      (by simp only [level, Bool.false_eq_true, if_false]; linarith)
      (mem_range_of_mem_figure _ hq).2.1.1
    have hcyl := (RibbonDiagramB.mem_figure_iff_of_height_eq_level _ false hlev).1 hq
    refine ⟨((q.1.1, q.1.2.1, 1), boxVec 1 1 q.2.1, boxVec 1 1 q.2.2.1, q.2.2.2),
      (RibbonDiagramB.mem_figure_iff_of_height_eq_level T true (by simp [level])).2
        (mem_cylinder_of_height hcyl ⟨zero_le_one, le_rfl⟩ one_pos), ?_⟩
    simp only [boxMap, boxVec, level, Bool.false_eq_true, if_false] at hlev ⊢
    simp only [Prod.mk.injEq, hlev]
    norm_num
  · linarith [(mem_range_of_mem_figure _ hq).1.2.1]
  · linarith [(mem_range_of_mem_figure _ hq).2.1.1]
  · linarith [(mem_range_of_mem_figure _ hq).2.1.1]
  · exact ⟨q, hq, rfl⟩

/-- Outside the open model cube all closures are the same. -/
theorem mem_sheath_of_not_mem_open (X : C) {T T' : RibbonDiagramB C (strandRow X) (strandRow X)}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (sheath X T).figure.1)
    (hU : boxChart z.1 ∉ openModelCube) : z ∈ (sheath X T').figure.1 := by
  rw [sheath_figure_fst] at hz ⊢
  rcases hz with h | ⟨q, hq, rfl⟩
  · exact Or.inl h
  refine Or.inr ⟨q, ?_, rfl⟩
  rw [boxChart_boxMap] at hU
  rcases (mem_range_of_mem_figure _ hq).2.2 with h | h | h
  · exact absurd (cubeToModel_mem_open h) hU
  · exact (RibbonDiagramB.mem_figure_iff_of_height_eq_level T' false h).2
      ((RibbonDiagramB.mem_figure_iff_of_height_eq_level T false h).1 hq)
  · exact (RibbonDiagramB.mem_figure_iff_of_height_eq_level T' true h).2
      ((RibbonDiagramB.mem_figure_iff_of_height_eq_level T true h).1 hq)

/-- A closure has no coupons when the tangle has none. -/
theorem sheath_figure_snd (X : C) {T : RibbonDiagramB C (strandRow X) (strandRow X)}
    (hT : T.figure.2 = ∅) : (sheath X T).figure.2 = ∅ :=
  comp_figure_snd (arcsFigure_snd _ _ _) (comp_figure_snd
    (tensor_figure_snd (comp_figure_snd (struct_figure_snd _)
      (comp_figure_snd hT (struct_figure_snd _))) rfl)
    (comp_figure_snd (crossing_figure_snd _ _).1 (arcsFigure_snd _ _ _)))

/-- The encircling tangle has no coupons. -/
theorem encirclingTangle_figure_snd (o : Bool) (U : C) (A : FreeMonoidalCategory (C × Bool)) :
    (encirclingTangle o U A).figure.2 = ∅ := by
  cases o <;> simp only [encirclingTangle, Bool.false_eq_true, if_false, if_true] <;>
    repeat' first
      | exact arcsFigure_snd _ _ _
      | exact Boundary.tubeFigure_snd _ _
      | exact struct_figure_snd _
      | exact (crossing_figure_snd _ _).1
      | exact (crossing_figure_snd _ _).2
      | exact rfl
      | apply comp_figure_snd
      | apply tensor_figure_snd

/-- The graph of space drawn by a closed diagram in the chart of the box. -/
def picture (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    InManifold C (Manifold.Orientation.euclidean 3) :=
  (InManifold.Drawing.mk D univ boxChart isOpen_univ (subset_univ _)
    contMDiff_boxChart.contMDiffOn injective_boxChart.injOn fun p _ => preserves_boxChart p).graph

/-- A picture without squares in its figure has no coupons. -/
theorem picture_coupons {D : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (h : D.figure.2 = ∅) : (picture D).coupons = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ ⟨_, hw, _⟩ => (h ▸ hw : _ ∈ (∅ : Set _)).elim

/-- The image of a coloured framed point in the chart of the box. -/
def chartPoint (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    Σ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C :=
  ⟨boxChart q.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) boxChart q.1 q.2.1,
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) boxChart q.1 q.2.2.1, q.2.2.2⟩

/-- The image of a coloured framed point under the map of the cube onto the model cube. -/
def cubePoint (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    Σ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C :=
  ⟨cubeToModel lane q.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (cubeToModel lane) q.1 q.2.1,
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (cubeToModel lane) q.1 q.2.2.1, q.2.2.2⟩

theorem picture_strands (D : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
    (picture D).strands = chartPoint '' D.figure.1 :=
  rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- In the box the chart is the map of the cube onto the model cube, vectors included. -/
theorem chartPoint_boxed (p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    chartPoint (boxMap 0 (1 / 2) (5 / 8) (1 / 16) p.1, boxVec (1 / 2) (1 / 16) p.2.1,
      boxVec (1 / 2) (1 / 16) p.2.2.1, p.2.2.2) = cubePoint p :=
  Sigma.ext (boxChart_boxMap p.1) (heq_of_eq (Prod.ext (mfderiv_boxChart_boxVec p.1 p.2.1)
    (Prod.ext (mfderiv_boxChart_boxVec p.1 p.2.2.1) rfl)))

/-- The inverse of the standard chart preserves the orientation of space. -/
theorem preserves_modelChartEquiv_symm :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      modelChartEquiv.symm := by
  rw [Manifold.Orientation.euclidean_preserves_continuousLinearEquiv_iff]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, modelChartEquiv]

theorem modelChartEquiv_symm_apply (p : EuclideanSpace ℝ (Fin 3)) :
    modelChartEquiv.symm p = !₂[4 / 3 * p 0, 4 / 3 * p 1, 3 / 2 * p 2] :=
  rfl

theorem mfderiv_modelChartEquiv_symm (x v : EuclideanSpace ℝ (Fin 3)) :
    (mfderiv (𝓡 3) (𝓡 3) (⇑modelChartEquiv.symm.toDiffeomorph) x v : EuclideanSpace ℝ (Fin 3)) =
      modelChartEquiv.symm v := by
  rw [mfderiv_eq_fderiv,
    show (⇑modelChartEquiv.symm.toDiffeomorph : EuclideanSpace ℝ (Fin 3) → _) =
      ⇑modelChartEquiv.symm from rfl, ContinuousLinearEquiv.fderiv]
  rfl

/-- A graph moved back by the standard chart has the graph as its image in the standard chart. -/
theorem isImageUnder_mapDiffeomorph_symm
    (T : InManifold C (Manifold.Orientation.euclidean 3)) :
    IsImageUnder modelChart
      (T.mapDiffeomorph modelChartEquiv.symm.toDiffeomorph preserves_modelChartEquiv_symm) T := by
  have hf : modelChart = ⇑modelChartEquiv := rfl
  have hd : ∀ x v : EuclideanSpace ℝ (Fin 3),
      (mfderiv (𝓡 3) (𝓡 3) modelChart x v : EuclideanSpace ℝ (Fin 3)) = modelChartEquiv v :=
    fun x v => by rw [hf, mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]; rfl
  refine ⟨?_, ?_⟩
  · show T.strands = _ '' (_ '' T.strands)
    rw [image_image]
    refine (image_id' _).symm.trans (image_congr fun z _ => ?_)
    refine Sigma.ext (modelChartEquiv.apply_symm_apply _).symm (heq_of_eq ?_)
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;>
      exact ((hd _ _).trans ((congrArg modelChartEquiv (mfderiv_modelChartEquiv_symm _ _)).trans
        (modelChartEquiv.apply_symm_apply _))).symm
  · show T.coupons = _ '' (_ '' T.coupons)
    rw [image_image]
    refine (image_id' _).symm.trans (image_congr fun w _ => Prod.ext (funext fun x => ?_) rfl)
    exact (modelChartEquiv.apply_symm_apply _).symm

/-- The plain closure, moved back by the standard chart, is a straight bundle of one strand. -/
theorem isStraightBundle_picture (X : C)
    {D : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hD : D.figure = (sheath X (RibbonDiagramB.id (strandRow X))).figure) :
    IsStraightBundle
      ((picture D).mapDiffeomorph modelChartEquiv.symm.toDiffeomorph
        preserves_modelChartEquiv_symm) [(X, true)]
      (Icc (-(4 / 3)) (4 / 3) ×ˢ Icc (-(4 / 3)) (4 / 3)) 1 (-(3 / 2)) (3 / 2) := by
  have hlane : bundleLane 1 1 0 = 0 := by norm_num [bundleLane]
  have hquarter : lane (4 : ℝ)⁻¹ = 0 := by rw [← one_div]; exact lane_quarter
  have hc : (picture D).coupons = ∅ :=
    picture_coupons (by rw [hD]; exact sheath_figure_snd X rfl)
  refine ⟨?_, ?_, ?_⟩
  · rintro z' ⟨z, hz, rfl⟩ hxy ht
    rw [picture_strands] at hz
    obtain ⟨q, hq, rfl⟩ := hz
    rw [hD] at hq
    have hbox : ∀ i, |boxChart q.1 i| ≤ 1 := fun i => by
      change (modelChartEquiv.symm (boxChart q.1) 0, modelChartEquiv.symm (boxChart q.1) 1) ∈ _
        at hxy
      change modelChartEquiv.symm (boxChart q.1) 2 ∈ _ at ht
      simp [modelChartEquiv_symm_apply] at hxy ht
      rw [abs_le]
      fin_cases i <;> constructor <;> simp <;>
        linarith [hxy.1.1, hxy.1.2, hxy.2.1, hxy.2.2, ht.1, ht.2]
    obtain ⟨p, hp, rfl⟩ := mem_box_of_mem_closed X _ hq hbox
    obtain ⟨a, ha, t, -, x, hx, y, hy, w, rfl⟩ := hp
    rw [boundary_strandRow_pts, mem_singleton_iff] at ha
    subst ha
    rw [chartPoint_boxed]
    refine ⟨⟨0, Nat.zero_lt_one⟩, ?_, ?_, rfl, ⟨3 * x, by positivity, ?_⟩, 8 / 3 * y,
      by positivity, 3 * w, ?_⟩
    · show modelChartEquiv.symm (cubeToModel lane _) 0 = 0
      simp [modelChartEquiv_symm_apply, cubeToModel]
    · show modelChartEquiv.symm (cubeToModel lane (1 / 2, 1 / 4, t)) 1 = bundleLane 1 1 0
      simp only [hlane, modelChartEquiv_symm_apply, cubeToModel]
      simp [hquarter]
    · refine (mfderiv_modelChartEquiv_symm _ _).trans ?_
      refine (congrArg modelChartEquiv.symm (mfderiv_cubeToModel _ _)).trans ?_
      rw [ofCoords3_apply]
      ext i
      fin_cases i <;> simp [modelChartEquiv_symm_apply, outward]
      ring
    · refine (mfderiv_modelChartEquiv_symm _ _).trans ?_
      refine (congrArg modelChartEquiv.symm (mfderiv_cubeToModel _ _)).trans ?_
      rw [ofCoords3_apply, modelChartEquiv_symm_apply]
      change (_ : EuclideanSpace ℝ (Fin 3)) =
        (8 / 3 * y) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (3 * w) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
      ext i
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
      fin_cases i <;> simp <;> ring
  · intro j h hh
    have ha : (((1 / 2 : ℝ), (1 / 4 : ℝ)), ((1 : ℝ), (0 : ℝ)), X, true) ∈
        (RibbonDiagramB.boundary (strandRow X)).pts := by
      rw [boundary_strandRow_pts]
      rfl
    have hmem : ((1 / 2, 1 / 4, h / 3 + 1 / 2), ((0 : ℝ), (0 : ℝ), (1 : ℝ) * outward true),
        ((1 : ℝ) * 1, (1 : ℝ) * 0, (0 : ℝ)), X) ∈
          (RibbonDiagramB.id (strandRow X)).figure.1 :=
      ⟨_, ha, h / 3 + 1 / 2, ⟨by linarith [hh.1], by linarith [hh.2]⟩, 1, one_pos, 1, one_pos, 0,
        rfl⟩
    have hq : (boxMap 0 (1 / 2) (5 / 8) (1 / 16) (1 / 2, 1 / 4, h / 3 + 1 / 2),
        boxVec (1 / 2) (1 / 16) (0, 0, 1 * outward true),
        boxVec (1 / 2) (1 / 16) (1 * 1, 1 * 0, 0), X) ∈ D.figure.1 := by
      rw [hD, sheath_figure_fst]
      exact Or.inr (mem_image_of_mem _ hmem)
    refine ⟨_, mem_image_of_mem _ ((picture_strands D).symm ▸ mem_image_of_mem chartPoint hq), ?_⟩
    show modelChartEquiv.symm (boxChart _) = _
    have hj : (j : ℕ) = 0 := Nat.lt_one_iff.1 j.2
    rw [boxChart_boxMap, hj]
    ext i
    simp only [List.length_singleton, hlane, modelChartEquiv_symm_apply, cubeToModel]
    fin_cases i <;> simp [hquarter]
    ring
  · rintro w ⟨w', hw', -⟩
    exact absurd hw' (by rw [hc]; exact notMem_empty _)

/-- Two closures have the same part outside the open model cube. -/
theorem part_picture_compl (X : C) {T T' : RibbonDiagramB C (strandRow X) (strandRow X)}
    (hT : T.figure.2 = ∅) (hT' : T'.figure.2 = ∅)
    {D D' : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hD : D.figure = (sheath X T).figure) (hD' : D'.figure = (sheath X T').figure) :
    ManifoldFigure.part (picture D).figure openModelCubeᶜ =
      ManifoldFigure.part (picture D').figure openModelCubeᶜ := by
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · show z ∈ (picture D).strands ∧ z.1 ∈ openModelCubeᶜ ↔
      z ∈ (picture D').strands ∧ z.1 ∈ openModelCubeᶜ
    rw [picture_strands, picture_strands]
    constructor <;> rintro ⟨⟨q, hq, rfl⟩, hU⟩ <;> refine ⟨⟨q, ?_, rfl⟩, hU⟩
    · rw [hD] at hq
      rw [hD']
      exact mem_sheath_of_not_mem_open X hq hU
    · rw [hD'] at hq
      rw [hD]
      exact mem_sheath_of_not_mem_open X hq hU
  · show {w ∈ (picture D).coupons | _} = {w ∈ (picture D').coupons | _}
    rw [picture_coupons (hD ▸ sheath_figure_snd X hT),
      picture_coupons (hD' ▸ sheath_figure_snd X hT')]

/-- The part of a closure in the closed model cube is the tangle in the cube. -/
theorem part_picture_closed (X : C) {T : RibbonDiagramB C (strandRow X) (strandRow X)}
    (hT : T.figure.2 = ∅)
    {D : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hD : D.figure = (sheath X T).figure) :
    ManifoldFigure.part (picture D).figure {p | ∀ i, |p i| ≤ 1} =
      Figure.image (𝓡 3) (cubeToModel lane) T.figure := by
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · show z ∈ (picture D).strands ∧ (∀ i, |z.1 i| ≤ 1) ↔ z ∈ cubePoint '' T.figure.1
    rw [picture_strands]
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hK⟩
      rw [hD] at hq
      obtain ⟨p, hp, rfl⟩ := mem_box_of_mem_closed X _ hq hK
      exact ⟨p, hp, (chartPoint_boxed p).symm⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨_, ?_, chartPoint_boxed p⟩, ?_⟩
      · rw [hD, sheath_figure_fst]
        exact Or.inr (mem_image_of_mem _ hp)
      · obtain ⟨hs, ht, -⟩ := mem_range_of_mem_figure _ hp
        show ∀ i, |cubeToModel lane p.1 i| ≤ 1
        rw [← boxChart_boxMap, boxChart_mem_closed_iff]
        simp only [boxMap]
        exact ⟨Ioo_subset_Icc_self hs.1, ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩,
          by linarith [ht.1], by linarith [ht.2]⟩
  · show {w ∈ (picture D).coupons | _} = _
    rw [picture_coupons (hD ▸ sheath_figure_snd X hT)]
    refine Set.ext fun w => ⟨fun h => absurd h.1 (notMem_empty _), ?_⟩
    rintro ⟨w₀, hw₀, -⟩
    exact absurd hw₀ (by rw [hT]; exact notMem_empty _)

end Export.EncirclingStrand

open Export.EncirclingStrand in
/-- **A strand through the circle.**  For either orientation of the circle there are a straight
bundle of one upward strand and a picture of it with a circle round it. -/
theorem Export.exists_isEncirclingPicture_strand {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] (o : Bool) (U X : C) :
    ∃ R S : InManifold C (Manifold.Orientation.euclidean 3),
      IsEncirclingPicture o U [(X, true)] R S := by
  obtain ⟨D₀, hD₀⟩ : ∃ D : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      D.figure = (sheath X (RibbonDiagramB.id (strandRow X))).figure :=
    RibbonDiagramB.isDrawn (sheath X (RibbonDiagramB.id (strandRow X)))
  obtain ⟨D₁, hD₁⟩ : ∃ D : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      D.figure = (sheath X (encirclingTangle o U (strandRow X))).figure :=
    RibbonDiagramB.isDrawn (sheath X (encirclingTangle o U (strandRow X)))
  obtain ⟨E, hE⟩ := RibbonDiagramB.isDrawn (encirclingTangle o U (strandRow X))
  have hT := encirclingTangle_figure_snd o U (strandRow X)
  refine ⟨_, picture D₁, isStraightBundle_picture X hD₀,
    ⟨picture D₀, isImageUnder_mapDiffeomorph_symm _, part_picture_compl X hT rfl hD₁ hD₀⟩,
    lane, strandRow X, E, E, rfl, contDiff_lane, fun y => ?_, lane_zero, lane_one, .refl _, hE,
    (part_picture_closed X hT hD₁).trans (congrArg _ hE.symm)⟩
  rw [(hasDerivAt_lane y).deriv]
  exact laneSlope_pos y

end
