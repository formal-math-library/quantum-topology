/-
The straight ribbon through the column.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PillowFigure
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal
import Canon.Lemmas.RibbonGraph.EvalLaws.ValFree
import Canon.Lemmas.RibbonGraph.MovingHomotopy

/-!
# The straight ribbon

In the first system the column shows the vertical through the barycentre only.  Read in the cube
it is the world line of one moving point that rests near both ends, framed with a positive part in
depth; the straight homotopy to the point at rest shows that its value is an identity.

## Main definitions

* `DefectTQFT.Pillow.straight`: the moving point.

## Main results

* `DefectTQFT.Pillow.spaceFigure_plain`: the dual graph of the first system.
* `DefectTQFT.Pillow.presentedVal_straight`: the value of the straight ribbon.
-/

open Set Function Filter CategoryTheory MonoidalCategory RibbonGraphB
open scoped ContDiff Topology
open DGGPR.Spanning (shift column columnSlab)

universe v u

noncomputable section

namespace DefectTQFT.Pillow

open Flatten TetraSystem
open DualModel hiding height

/-! ### The moving point -/

/-- The vertical through the barycentre over the cube, read in the cube. -/
def axisPlace (s : ℝ) : ℝ × ℝ :=
  let q := readBack (0, 0, (2 * s - 1) * cubeLevel)
  (q.1, q.2.1)

/-- The slope of the framings that the chart sends to the depth direction. -/
def axisSlope (z : ℝ) : ℝ :=
  -(skew z * (2 * halfDepth z)) / ((1 - slant z * skew z) * (rightEdge z - leftEdge z))

theorem readBack_axisPlace (s : ℝ) :
    readBack (0, 0, (2 * s - 1) * cubeLevel) = ((axisPlace s).1, (axisPlace s).2, s) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp [readBack, cubeLevel]
  ring

theorem abs_slant_mul_offset_lt (z : ℝ) : |slant z * offset z| < halfDepth z := by
  obtain ⟨-, -, h₀, h₁⟩ := offset_bounds z
  obtain ⟨hs₀, hs₁⟩ := slant_mem z
  have hd := (halfDepth_mem z).1
  rw [abs_lt]
  simp only [corner] at h₀ h₁
  rcases le_or_gt z (-1 / 5) with hz | hz
  · rw [slant_of_le (by linarith), halfDepth_of_le hz]
    constructor <;> linarith
  rcases le_or_gt (3 / 40) z with hz' | hz'
  · rw [slant_of_ge hz']
    constructor <;> linarith
  rw [offset_eq (by linarith) (by linarith)]
  rcases le_or_gt z (-9 / 100) with hz'' | hz''
  · rw [slant_of_le hz'']
    constructor <;> linarith
  · constructor <;> nlinarith

theorem axisPlace_mem (s : ℝ) : axisPlace s ∈ openSquare := by
  set z := 4 * |(2 * s - 1) * cubeLevel| - 1 with hz
  have hd : 0 < halfDepth z := lt_of_lt_of_le (by norm_num) (halfDepth_mem z).1
  obtain ⟨-, -, h₀, h₁⟩ := offset_bounds z
  obtain ⟨hl, hr, -⟩ := edges_bound z
  simp only [corner] at h₀ h₁
  have hu := abs_lt.1 (abs_slant_mul_offset_lt z)
  have hx : (axisPlace s).1 = 1 / 2 + slant z * offset z / (2 * halfDepth z) := by
    simp [axisPlace, readBack, z, besideLoop, abs_mul, smoothStep_of_ge
      (show (-11 / 20 : ℝ) < -1 / 2 by norm_num) (show (-1 / 2 : ℝ) ≤ 0 by norm_num)]
  have hy : (axisPlace s).2 = (offset z - leftEdge z) / (rightEdge z - leftEdge z) := by
    simp [axisPlace, readBack, z, abs_mul]
  have hb : -(1 / 2) < slant z * offset z / (2 * halfDepth z) ∧
      slant z * offset z / (2 * halfDepth z) < 1 / 2 := by
    rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    constructor <;> linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [hx]; linarith
  · rw [hx]; linarith
  · rw [hy]; exact div_pos (by linarith) (by linarith)
  · rw [hy, div_lt_one (by linarith)]; linarith

theorem contDiff_axisPlace : ContDiff ℝ ∞ axisPlace := by
  have h := contDiff_readBack.comp
    (show ContDiff ℝ ∞ fun s : ℝ => ((0 : ℝ), (0 : ℝ), (2 * s - 1) * cubeLevel) by fun_prop)
  exact h.fst.prodMk h.snd.fst

theorem one_sub_slant_mul_skew_pos (z : ℝ) : 0 < 1 - slant z * skew z := by
  obtain ⟨h₀, h₁⟩ := slant_mem z
  have h₂ := smoothStep_nonneg (3 / 40) (9 / 100) z
  have h₃ := smoothStep_le_one (3 / 40) (9 / 100) z
  have := mul_le_of_le_one_right h₀ (show skew z ≤ 1 by simp only [skew]; linarith)
  linarith

theorem axisSlope_of_ge {z : ℝ} (h : 9 / 100 ≤ z) : axisSlope z = 0 := by
  simp [axisSlope, skew_of_ge h]

theorem contDiff_axisSlope : ContDiff ℝ ∞ fun s : ℝ =>
    axisSlope (4 * |(2 * s - 1) * cubeLevel| - 1) := by
  have hk : ContDiff ℝ ∞ axisSlope := by
    refine ((contDiff_skew.mul (contDiff_const.mul contDiff_halfDepth)).neg).div
      ((contDiff_const.sub (contDiff_slant.mul contDiff_skew)).mul
        (contDiff_rightEdge.sub contDiff_leftEdge)) fun z => ?_
    exact (mul_pos (one_sub_slant_mul_skew_pos z) (sub_pos.2 (leftEdge_lt_rightEdge z))).ne'
  refine (contDiff_comp_abs hk (c := axisSlope (-9 / 10)) fun z hz => ?_).comp (by fun_prop)
  simp only [axisSlope, skew_of_le (show z ≤ 3 / 40 by linarith), slant_of_le
    (show z ≤ -9 / 100 by linarith), halfDepth_of_le (show z ≤ -1 / 5 by linarith),
    leftEdge_of_le (show z ≤ -9 / 100 by linarith),
    rightEdge_of_le (show z ≤ -9 / 100 by linarith)]
  norm_num [skew_of_le, slant_of_le, halfDepth_of_le, leftEdge_of_le, rightEdge_of_le]

/-- Near the ends of the time interval the point rests on the centre line. -/
theorem axis_rest {s : ℝ} (h : s ≤ 1 / 25 ∨ 24 / 25 ≤ s) :
    axisPlace s = (1 / 2, axisY) ∧ axisSlope (4 * |(2 * s - 1) * cubeLevel| - 1) = 0 := by
  have hz : 1 / 5 + corner ≤ 4 * |(2 * s - 1) * cubeLevel| - 1 := by
    rw [abs_mul]
    rcases h with h | h
    · rw [abs_of_nonpos (show 2 * s - 1 ≤ 0 by linarith)]
      norm_num [cubeLevel, corner]
      linarith
    · rw [abs_of_nonneg (show 0 ≤ 2 * s - 1 by linarith)]
      norm_num [cubeLevel, corner]
      linarith
  refine ⟨?_, axisSlope_of_ge (le_trans (by norm_num [corner]) hz)⟩
  simp only [axisPlace, readBack_axis hz]

variable {C : Type u}

/-- The straight ribbon as a moving point. -/
def straight (X : C) : MovingPoints (Fin 1) C where
  pos _ := axisPlace
  frame _ s := (1, axisSlope (4 * |(2 * s - 1) * cubeLevel| - 1))
  colour _ := X
  dir _ := true
  pos_contDiff _ := contDiff_axisPlace
  frame_contDiff _ := contDiff_const.prodMk contDiff_axisSlope
  pos_mem _ := axisPlace_mem
  frame_ne_zero _ _ h := one_ne_zero (congrArg Prod.fst h)
  pos_injective _ _ _ _ := Subsingleton.elim _ _
  const_near := by
    refine ⟨1 / 25, by norm_num, fun _ t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · obtain ⟨e₁, e₂⟩ := axis_rest (Or.inl ht)
      obtain ⟨f₁, f₂⟩ := axis_rest (Or.inl (show (0 : ℝ) ≤ 1 / 25 by norm_num))
      exact ⟨e₁.trans f₁.symm, by rw [e₂, f₂]⟩
    · obtain ⟨e₁, e₂⟩ := axis_rest (Or.inr (show 24 / 25 ≤ t by linarith))
      obtain ⟨f₁, f₂⟩ := axis_rest (Or.inr (show (24 / 25 : ℝ) ≤ 1 by norm_num))
      exact ⟨e₁.trans f₁.symm, by rw [e₂, f₂]⟩

theorem curve_straight (X : C) (i : Fin 1) (s : ℝ) :
    (straight X).curve i s = readBack (0, 0, (2 * s - 1) * cubeLevel) :=
  (readBack_axisPlace s).symm

theorem pts_axisBoundary (X : C) (t : ℝ) (h : t = 0 ∨ t = 1) :
    (axisBoundary X).pts = ((straight X).boundary t).pts := by
  obtain ⟨e₁, e₂⟩ := axis_rest (s := t) (by rcases h with rfl | rfl <;> norm_num)
  show {((1 / 2, axisY), ((1 : ℝ), (0 : ℝ)), X, true)} = range _
  simp only [straight, e₁, e₂, range_const]

/-- The reading moves the depth direction on the vertical to a multiple of the framing. -/
theorem exists_fderiv_readBack_axis (g : ℝ) :
    ∃ a > (0 : ℝ), fderiv ℝ readBack (0, 0, g) (1, 0, 0) =
      a • ((1 : ℝ), axisSlope (4 * |g| - 1), (0 : ℝ)) := by
  set z := 4 * |g| - 1 with hz
  have hd : halfDepth z ≠ 0 := (lt_of_lt_of_le (by norm_num) (halfDepth_mem z).1).ne'
  have hw : rightEdge z - leftEdge z ≠ 0 := (sub_pos.2 (leftEdge_lt_rightEdge z)).ne'
  have hp := one_sub_slant_mul_skew_pos z
  refine ⟨(1 - slant z * skew z) / (2 * halfDepth z), div_pos hp
    (mul_pos two_pos (lt_of_lt_of_le (by norm_num) (halfDepth_mem z).1)), ?_⟩
  have hev : (fun r : ℝ => readBack (r, 0, g)) =ᶠ[𝓝 0] fun r =>
      (1 / 2 + (r + slant z * (-(skew z * r) + offset z)) / (2 * halfDepth z),
        (-(skew z * r) + offset z - leftEdge z) / (rightEdge z - leftEdge z),
        1 / 2 + g / (2 * cubeLevel)) := by
    have hc : ∀ᶠ r : ℝ in 𝓝 0, -1 / 2 < -(skew z * r) :=
      ((continuous_const.mul continuous_id).neg.tendsto' 0 0 (by simp)).eventually
        (eventually_gt_nhds (by norm_num))
    filter_upwards [hc] with r hr
    simp only [readBack, ← hz, zero_sub, besideLoop,
      smoothStep_of_ge (show (-11 / 20 : ℝ) < -1 / 2 by norm_num) hr.le, mul_one]
  have hu : HasDerivAt (fun r : ℝ => -(skew z * r) + offset z) (-skew z) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul (skew z)).neg.add_const _).congr_deriv (by simp)
  have h : HasDerivAt (fun r : ℝ => readBack (r, 0, g))
      ((1 + slant z * -skew z) / (2 * halfDepth z), -skew z / (rightEdge z - leftEdge z), 0) 0 :=
    (((((hasDerivAt_id (0 : ℝ)).add (hu.const_mul (slant z))).div_const _).const_add _).prodMk
      (((hu.sub_const _).div_const _).prodMk (hasDerivAt_const _ _))).congr_of_eventuallyEq hev
  rw [((contDiff_readBack.differentiable (by simp) (0, 0, g)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
      (hasDerivAt_const (0 : ℝ) g))) rfl).unique h]
  simp only [Prod.smul_mk, smul_eq_mul, axisSlope, mul_one, mul_zero]
  refine Prod.ext (by ring) (Prod.ext ?_ rfl)
  field_simp
  rw [mul_comm (skew z) (slant z), mul_div_assoc, div_self hp.ne', mul_one]

/-- **The straight ribbon seen in the column.** -/
theorem image_straight [Category.{v} C] [MonoidalCategory C] (σ : Bool) (X : C) :
    (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C =>
        (chartOn σ z.1, fderiv ℝ (chartOn σ) z.1 z.2.1, fderiv ℝ (chartOn σ) z.1 z.2.2.1,
          z.2.2.2)) '' ribbonSet ((straight X).curve 0) ((straight X).normal 0) 1 X (Icc 0 1) =
      axisSet X (Icc (-(thin * cubeLevel)) (thin * cubeLevel)) := by
  have hcl : (0 : ℝ) < cubeLevel := by norm_num [cubeLevel]
  have ht : (0 : ℝ) < thin := by norm_num [thin]
  have hcurve : (straight X).curve 0 = fun s => readBack (0, 0, (2 * s - 1) * cubeLevel) :=
    funext (curve_straight X 0)
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ((0 : ℝ), (0 : ℝ), (2 * s - 1) * cubeLevel))
      (0, 0, 2 * cubeLevel) s := fun s =>
    ((hasDerivAt_const s (0 : ℝ)).prodMk ((hasDerivAt_const s (0 : ℝ)).prodMk
      ((((hasDerivAt_id s).const_mul 2).sub_const 1).mul_const cubeLevel))).congr_deriv
        (by simp)
  have hd : ∀ s : ℝ, DifferentiableAt ℝ (fun s => readBack (0, 0, (2 * s - 1) * cubeLevel)) s :=
    fun s => (contDiff_readBack.differentiable (by simp) _).comp s (hline s).differentiableAt
  rw [hcurve, image_ribbonSet (fun s _ => hd s)
    fun s _ => (contDiff_chartOn σ).differentiable (by simp) _]
  have himg : Icc (-(thin * cubeLevel)) (thin * cubeLevel) =
      (fun s => thin * ((2 * s - 1) * cubeLevel)) '' Icc 0 1 := by
    rw [show (fun s : ℝ => thin * ((2 * s - 1) * cubeLevel)) =
      fun s => (2 * thin * cubeLevel) * s + -(thin * cubeLevel) from funext fun s => by ring,
      image_affine_Icc' (by positivity)]
    congr 1 <;> ring
  rw [himg]
  refine ribbonSet_eq_axisSet _ (fun _ => thin * (2 * cubeLevel)) fun s hs => ?_
  set g := (2 * s - 1) * cubeLevel with hg
  have hle : |((0 : ℝ), (0 : ℝ), g).2.2| ≤ cubeLevel := by
    rw [hg, abs_le]
    constructor <;> nlinarith [hs.1, hs.2]
  obtain ⟨h₁, h₂⟩ := chartOn_readBack σ hle
  refine ⟨h₁.trans (by simp), ?_, by positivity, ?_⟩
  · refine (((contDiff_chartOn σ).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      ((contDiff_readBack.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
        (hline s))).deriv.trans ?_
    exact (h₂ _).trans (by simp)
  · obtain ⟨a, ha, e⟩ := exists_fderiv_readBack_axis g
    refine ⟨a⁻¹, inv_pos.2 ha, 0, ?_⟩
    show fderiv ℝ (chartOn σ) (readBack (0, 0, g)) ((1 : ℝ), axisSlope (4 * |g| - 1), (0 : ℝ)) = _
    have := h₂ (1, 0, 0)
    rw [e, map_smul] at this
    rw [← inv_smul_smul₀ ha.ne' (fderiv ℝ (chartOn σ) _ _), this]
    simp

/-! ### The dual graph of the first system -/

theorem baseChart_plain (σ : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ piece) :
    (onBall σ plain).spaceChart (0 : Fin 1) =ᶠ[𝓝 p] fun q => onSide (!σ) (nearBase true q) := by
  have h₀ : plain.spaceChart (0 : Fin 1) =ᶠ[𝓝 p] fun q => baseCell true (bary q) :=
    (eventually_bary_mem (piece_subset hp).1).mono fun q hq => spaceChart_plain _ hq.2
  have h := (h₀.trans (base_eventuallyEq true (least_faceBelow_gt hp))).fun_comp (onSide (!σ))
  exact (EventuallyEq.of_eq (spaceChart_onBall σ plain _)).trans h

theorem mirrorHeights_symm (σ : Bool) (a : ℝ) : mirrorHeights σ (Icc (-a) a) = Icc (-a) a := by
  cases σ
  · simp [mirrorHeights, outward]
  · rw [mirrorHeights]
    simp [outward]

theorem plainHeights_eq :
    Ico axisStart (thin / 3) =
      restHeights ∪ cylinderHeights ∪ Icc (-(thin * cubeLevel)) (thin * cubeLevel) := by
  rw [restHeights_union, outerHeights, union_right_comm,
    Icc_union_Icc_eq_Icc (by norm_num [axisStart, thin, cubeLevel])
      (by norm_num [thin, cubeLevel]),
    Icc_union_Ico_eq_Ico (by norm_num [axisStart, thin, cubeLevel])
      (by norm_num [thin, cubeLevel])]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The dual graph of the first system.** -/
theorem spaceFigure_plain (σ : Bool) (d : (onBall σ plain).DualData C) {X : C}
    (hX : d.obj ((0 : Fin 1), 1) = X) (D : Diagram (axisBoundary X) (axisBoundary X))
    (hD : D.figure = (straight X).figure) :
    d.spaceFigure =
      restFigure σ (fun j => d.obj ((0 : Fin 1), j)) (fun _ => X) (Arrow.mk (d.coupon (0 : Fin 1))) ⊔
        Figure.map (chartOn σ)
          (RT.drawingColumn (axisBoundary X) (axisBoundary X) D.figure) := by
  have hpos : (onBall σ plain).positive (0 : Fin 1) = !σ := by cases σ <;> rfl
  have hcross : (⨆ (a) (b) (_ : (onBall σ plain).mate a = some b ∧
      (onBall σ plain).outgoing a = true),
        Figure.map ((onBall σ plain).spaceSew a b) (crossFigure (d.obj a))) = ⊥ := by
    simp [onBall, plain]
  have hfig : (straight X).figure.1 =
      ribbonSet ((straight X).curve 0) ((straight X).normal 0) 1 X (Icc 0 1) := by
    rw [← MovingPoints.figure_diagram]
    refine (strandFigure_of_shape (D := (straight X).diagram) rfl).1.trans ?_
    exact (iSup_unique (α := Set _) (ι := Fin 1) _).trans rfl
  have hfig₂ : (straight X).figure.2 = ∅ := rfl
  have hone : (⨆ t, Figure.map ((onBall σ plain).spaceChart t)
      (pieceFigure ((onBall σ plain).positive t) (fun j => d.obj (t, j))
        (Arrow.mk (d.coupon t)))) =
      Figure.map ((onBall σ plain).spaceChart (0 : Fin 1))
        (pieceFigure (!σ) (fun j => d.obj ((0 : Fin 1), j))
          (Arrow.mk (d.coupon (0 : Fin 1)))) := by
    rw [← hpos]
    exact iSup_unique (ι := Fin 1) _
  rw [DualData.spaceFigure, hone, hcross, sup_bot_eq]
  refine Prod.ext ?_ ?_
  · erw [image_base σ true (fun p hp => baseChart_plain σ hp)]
    show _ = commonStrands σ _ ∪ colouredAxis σ (fun _ => X) _ ∪
      _ '' (RT.drawingColumn (axisBoundary X) (axisBoundary X) D.figure).1
    have hF : ∀ z ∈ D.figure.1, z.1 ∈ columnSlab := by
      intro z hz
      rw [hD, hfig] at hz
      obtain ⟨s, hs, e⟩ := fst_mem_of_mem_ribbonSet hz
      obtain ⟨⟨hx₀, hx₁⟩, hy₀, hy₁⟩ := axisPlace_mem s
      rw [← e]
      exact ⟨⟨⟨hx₀.le, hx₁.le⟩, hy₀.le, hy₁.le⟩, show -1 < s by linarith [hs.1],
        show s < 2 by linarith [hs.2]⟩
    have hcol : (RT.drawingColumn (axisBoundary X) (axisBoundary X) D.figure).1 =
        {z ∈ ((axisBoundary X).cylinder.map (shift (-1))).1 ∪
          ((axisBoundary X).cylinder.map (shift 1)).1 | z.1 ∈ columnSlab} ∪ D.figure.1 := by
      ext z
      simp only [RT.drawingColumn, mem_ofPred_eq, mem_union]
      constructor
      · rintro ⟨(h | h) | h, hs⟩
        exacts [Or.inl ⟨Or.inl h, hs⟩, Or.inr h, Or.inl ⟨Or.inr h, hs⟩]
      · rintro (⟨h | h, hs⟩ | h)
        exacts [⟨Or.inl (Or.inl h), hs⟩, ⟨Or.inr h, hs⟩, ⟨Or.inl (Or.inr h), hF z h⟩]
    rw [hcol, image_union, image_cylinders σ fun _ => X, hD, hfig, image_straight σ X]
    erw [hX]
    rw [colouredAxis_const, colouredAxis_const, ← mirrorHeights_symm σ (thin * cubeLevel),
      union_assoc (commonStrands σ _),
      ← axisSet_union, ← axisSet_union, ← mirrorHeights_union, ← mirrorHeights_union,
      ← union_assoc, ← plainHeights_eq]
    simp [outward]
  · erw [chart_baseSquare σ true (fun p hp => baseChart_plain σ hp)]
    show _ = {(baseSquare σ, _)} ∪ _ '' D.figure.2
    rw [hD, hfig₂, image_empty, union_empty]

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The value of the straight ribbon is an identity.** -/
theorem presentedVal_straight (hθ : TensorCat.IsRibbon θ) (X : C)
    (D : Diagram (axisBoundary X) (axisBoundary X)) (hD : D.figure = (straight X).figure) :
    D.presentedVal hθ (isCentred_axisBoundary X) (isCentred_axisBoundary X) = 𝟙 _ := by
  let W : MovingPoints (Fin 1) C :=
    { pos := fun _ _ => (1 / 2, axisY)
      frame := fun _ _ => (1, 0)
      colour := fun _ => X
      dir := fun _ => true
      pos_contDiff := fun _ => contDiff_const
      frame_contDiff := fun _ => contDiff_const
      pos_mem := fun _ _ => ⟨⟨by norm_num, by norm_num⟩, axisY_mem⟩
      frame_ne_zero := fun _ _ h => one_ne_zero (congrArg Prod.fst h)
      pos_injective := fun _ _ _ _ => Subsingleton.elim _ _
      const_near := ⟨1, one_pos, fun _ _ => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩⟩ }
  have hpts : ∀ t, (axisBoundary X).pts = (W.boundary t).pts := fun t => by
    show {((1 / 2, axisY), ((1 : ℝ), (0 : ℝ)), X, true)} = range _
    simp [W]
  obtain ⟨E, hE⟩ := W.exists_diagram_shape (hpts 0) (hpts 1)
  have hEfig : E.figure = W.figure := by
    rw [← MovingPoints.figure_diagram]
    refine Prod.ext ((strandFigure_of_shape hE).1.trans
      (strandFigure_of_shape (D := W.diagram) rfl).1.symm) ?_
    exact (strandFigure_of_shape hE).2.trans (strandFigure_of_shape (D := W.diagram) rfl).2.symm
  have hmono : E.IsMonotone := by
    cases E
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hE
    simp only [heq_eq_eq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    intro (r : Fin 1) s _
    have hd : deriv (fun s : ℝ => ((1 / 2 : ℝ), axisY, s)) s = (0, 0, 1) :=
      ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk
        ((hasDerivAt_const s axisY).prodMk (hasDerivAt_id s))).deriv
    exact ⟨rfl, one_pos, by
      show (deriv (fun s : ℝ => ((1 / 2 : ℝ), axisY, s)) s).2.2 ≠ 0
      rw [hd]; exact one_ne_zero⟩
  have hrest : ∀ u t : ℝ, t ≤ 1 / 25 ∨ 24 / 25 ≤ t →
      (1 - u) • axisPlace t + u • ((1 / 2 : ℝ), axisY) = (1 / 2, axisY) ∧
        ((1 : ℝ), (1 - u) * axisSlope (4 * |(2 * t - 1) * cubeLevel| - 1)) = (1, 0) := by
    intro u t ht
    obtain ⟨e₁, e₂⟩ := axis_rest ht
    rw [e₁, e₂, ← add_smul, sub_add_cancel, one_smul, mul_zero]
    exact ⟨rfl, rfl⟩
  have h0 : (0 : ℝ) ≤ 1 / 25 ∨ (24 / 25 : ℝ) ≤ 0 := Or.inl (by norm_num)
  have h1 : (1 : ℝ) ≤ 1 / 25 ∨ (24 / 25 : ℝ) ≤ 1 := Or.inr (by norm_num)
  rw [MovingPoints.presentedVal_eq_of_homotopy hθ
    (fun _ z => (1 - z.1) • axisPlace z.2 + z.1 • ((1 / 2 : ℝ), axisY))
    (fun _ z => (1, (1 - z.1) * axisSlope (4 * |(2 * z.2 - 1) * cubeLevel| - 1)))
    (fun _ => ((contDiff_const.sub contDiff_fst).smul (contDiff_axisPlace.comp contDiff_snd)).add
      (contDiff_fst.smul contDiff_const))
    (fun _ => contDiff_const.prodMk
      ((contDiff_const.sub contDiff_fst).mul (contDiff_axisSlope.comp contDiff_snd)))
    (fun _ u hu t => ((convex_Ioo (0 : ℝ) 1).prod (convex_Ioo 0 1)) (axisPlace_mem t)
      ⟨⟨by norm_num, by norm_num⟩, axisY_mem⟩ (sub_nonneg.2 hu.2) hu.1 (by ring))
    (fun _ _ _ _ h => one_ne_zero (congrArg Prod.fst h))
    (fun _ _ _ _ _ _ => Subsingleton.elim _ _)
    ⟨1 / 25, by norm_num, fun _ u _ t =>
      ⟨fun ht => ⟨(hrest u t (Or.inl ht)).1.trans (hrest 0 0 h0).1.symm,
        (hrest u t (Or.inl ht)).2.trans (hrest 0 0 h0).2.symm⟩,
      fun ht => ⟨(hrest u t (Or.inr (by linarith))).1.trans (hrest 0 1 h1).1.symm,
        (hrest u t (Or.inr (by linarith))).2.trans (hrest 0 1 h1).2.symm⟩⟩⟩
    (straight X) W rfl rfl (fun _ t => ⟨by simp [straight], by simp [straight]⟩)
    (fun _ t => ⟨by simp [W], by simp [W]⟩) (isCentred_axisBoundary X) (isCentred_axisBoundary X)
    (pts_axisBoundary X 0 (Or.inl rfl)) (pts_axisBoundary X 1 (Or.inr rfl)) hD hEfig,
    Diagram.presentedVal_eq_val hθ _ _ hmono.annular_eq_false,
    hmono.val_eq hθ (congrArg (fun p => p.1.coupons) hE) (isCentred_axisBoundary X)
      (isCentred_axisBoundary X) rfl]
  rfl

end DefectTQFT.Pillow

end
