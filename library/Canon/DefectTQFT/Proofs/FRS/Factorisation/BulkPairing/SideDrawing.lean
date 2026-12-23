/-
A drawing of the loop of a side of the two-point sphere with the value of the loop.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.SideLifted
import Canon.DefectTQFT.Proofs.FRS.SphereParts
import Canon.Lemmas.Skein.RibbonSkein.Local

/-!
# The drawing of a side

Through the screen of a side its loop is the diagram of a lifted loop of an arc ball in a chart of
the three-sphere. So it has the number of `a ≫ e ▷ Y ≫ ε`.

## Main results

* `DefectTQFT.FRS.SphereSketch.exists_sideDrawing`: the drawing.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB TensorCat Set
open DGGPR.StateSpace.SphereGluing (near injective_near isLocalDiffeomorph_near preservesAt_near)
open DGGPR.Spanning (column)
open LatticeConjectures.Skein (IsSpaceChart)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS.SphereSketch

theorem isSpaceChart_sideChart (above : Bool) :
    IsSpaceChart (BordismB.sphere 2).orientation
      ((near ∘ drawingSpace) ∘ sideUnscreen above) univ where
  isOpen := isOpen_univ
  contMDiffOn :=
    (isLocalDiffeomorph_near.contMDiff.comp
      (contDiff_drawingSpace.comp (contDiff_sideUnscreen above)).contMDiff).contMDiffOn
  injOn := ((injective_near.comp drawingSpace_injective).comp
    (sideUnscreen_injective above)).injOn
  preservesAt p _ := by
    refine (preservesAt_near _).comp ((preservesAt_space_of_det3_pos
        (det3_fderiv_drawingSpace _)).comp
      (preservesAt_space_of_det3_pos (det3_fderiv_sideUnscreen above p))
      ((contDiff_drawingSpace.differentiable (by simp)) _).mdifferentiableAt
      (((contDiff_sideUnscreen above).differentiable (by simp)) p).mdifferentiableAt)
      (isLocalDiffeomorph_near.contMDiff.mdifferentiableAt (by simp))
      (((contDiff_drawingSpace.comp (contDiff_sideUnscreen above)).differentiable (by simp))
        p).mdifferentiableAt

/-- The square at the bottom through the screen. -/
theorem sideUnscreen_edge_cap (above : Bool) (δ : ℝ) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    sideUnscreen above (1 / 2, edgeAcross above δ 0 q.1, edgeHeight above 0 q.2) =
      capSquare above q := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (Rect.cap above).square_mem hq
  have hsq : sideScreen above (capSquare above q) =
      (1 / 2, edgeAcross above δ 0 q.1, edgeHeight above 0 q.2) := by
    rw [sideScreen_of_left above
      (show (capSquare above q).2.1 ≤ -4 by
        refine le_trans h2 ?_
        cases above <;> norm_num [Rect.sides])
      (show (capSquare above q).2.2 ≤ 46 by
        refine le_trans h4 ?_
        cases above <;> norm_num [Rect.sides])]
    refine Prod.ext (by simp [capSquare]) (Prod.ext ?_ ?_) <;>
      simp [capSquare, Rect.square, edgeAcross, edgeHeight]
  rw [← hsq, sideUnscreen_sideScreen]

/-- The square on the diameter through the screen. -/
theorem sideUnscreen_edge_inner (above : Bool) {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    sideUnscreen above (1 / 2, edgeAcross above δ 1 q.1, edgeHeight above 1 q.2) =
      innerSquare above δ q := by
  obtain ⟨⟨q1, q1'⟩, q2, q2'⟩ := hq
  obtain ⟨d1, d2⟩ := hδ
  have hL : squareLevel δ q ∈ Icc (67 / 100 : ℝ) (73 / 100) := by
    constructor <;> simp only [squareLevel] <;> nlinarith
  have hx : -1 ≤ 2 * (δ * (q.1 - 1 / 2)) ∧ 2 * (δ * (q.1 - 1 / 2)) ≤ 1 := by
    constructor <;> nlinarith
  obtain ⟨s1, s2⟩ := sideSlope_mem above
  have hX : (innerSquare above δ q).2.1 = -(sideSlope above * squareLevel δ q) :=
    shear_side_mul above (by linarith [hL.1])
  have hκ := (sideSlope_pos above).ne'
  have hsq : sideScreen above (innerSquare above δ q) =
      (1 / 2, edgeAcross above δ 1 q.1, edgeHeight above 1 q.2) := by
    rw [sideScreen_of_linear above (by rw [hX]; nlinarith [hL.1, hL.2]) (by
      rw [hX]
      simp only [innerSquare]
      field_simp
      nlinarith [hL.1, hL.2, hx.1, hx.2]), hX]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [innerSquare, edgeAcross, edgeHeight, squareLevel] <;> field_simp <;> ring
  rw [← hsq, sideUnscreen_sideScreen]

theorem innerRadius_lt_one {z : ℝ} (h : |z| < 1) : innerRadius z < 1 := by
  rcases le_or_gt (9 / 40) (z ^ 2) with h' | h'
  · rwa [innerRadius_of_ge h']
  · have := innerRadius_le_abs_add z
    have h2 : |z| < 1 / 2 := by nlinarith [sq_abs z, abs_nonneg z]
    linarith [(innerPush_mem z).2]

/-- Only at the poles is the loop at the height of a sheet. -/
theorem abs_sideCurve_fst_ne (above : Bool) {z : ℝ}
    (h : z ∈ Icc (-(1 + outerRate false above)) (1 + outerRate true above)) (h1 : |z| ≠ 1) :
    |(sideCurve above z).1| ≠ 1 := by
  rcases h1.lt_or_gt with hin | hout
  · rw [sideCurve_of_mem hin.le, innerPoint_eq, abs_mul,
      show |side above| = 1 by cases above <;> simp [side], one_mul,
      abs_of_pos (by linarith [(innerLevel_mem hin.le).1])]
    refine ne_of_lt ((strictMono_innerLevel (innerRadius_lt_one hin)).trans_le ?_)
    rw [innerLevel_of_ge (by norm_num)]
    norm_num
  · obtain ⟨b, hb⟩ : ∃ b, poleLevel b * z ∈ Ioc (1 : ℝ) (1 + outerRate b above) := by
      rcases lt_abs.1 hout with hz | hz
      exacts [⟨true, by simp [poleLevel]; exact ⟨hz, h.2⟩⟩,
        ⟨false, by simp [poleLevel]; constructor <;> linarith [h.1]⟩]
    have hm := columnTime_mem (above := above) (Ioc_subset_Icc_self hb)
    have hlt : columnTime b above z < 1 := by
      have := div_pos (sub_pos.2 hb.1) (outerRate_pos b above)
      simp only [columnTime]
      linarith
    rw [sideCurve_of_pole b above hb.1.le, ← outerLevel_columnTime b above z]
    exact ((one_le_abs_outerCurve b above hm).2 hlt).ne'

theorem columnTime_pole (b above : Bool) (s : ℝ) :
    columnTime b above (poleLevel b * (1 + outerRate b above * (1 - s))) = s := by
  have hp : poleLevel b * poleLevel b = 1 := by cases b <;> norm_num [poleLevel]
  rw [columnTime, ← mul_assoc, hp, one_mul, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (outerRate_pos b above).ne', sub_sub_cancel]

/-- An outer column in the curve of the loop. -/
theorem outerCurve_eq_sideCurve (b above : Bool) {s : ℝ} (hs : s ≤ 1) :
    1 ≤ poleLevel b * (poleLevel b * (1 + outerRate b above * (1 - s))) ∧
    outerCurve b above s = sideCurve above (poleLevel b * (1 + outerRate b above * (1 - s))) ∧
    outerFrame b above s = sideFrame above (poleLevel b * (1 + outerRate b above * (1 - s))) ∧
    deriv (outerCurve b above) s = (-(poleLevel b * outerRate b above)) •
      deriv (sideCurve above) (poleLevel b * (1 + outerRate b above * (1 - s))) := by
  have hp : poleLevel b * poleLevel b = 1 := by cases b <;> norm_num [poleLevel]
  have h1 : 1 ≤ poleLevel b * (poleLevel b * (1 + outerRate b above * (1 - s))) := by
    rw [← mul_assoc, hp, one_mul]
    nlinarith [outerRate_pos b above]
  have hl := outerLevel_columnTime b above (poleLevel b * (1 + outerRate b above * (1 - s)))
  rw [columnTime_pole] at hl
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [sideCurve_of_pole b above h1, ← hl]
    rfl
  · rw [sideFrame_eq_outerFrame b above h1, columnTime_pole]
  · rw [deriv_outerCurve, deriv_sideCurve_column b above h1, ← hl, smul_smul]
    congr 1
    rw [show -(poleLevel b * outerRate b above) * -(2 * scale * poleLevel b) =
      poleLevel b * poleLevel b * (2 * scale * outerRate b above) by ring, hp, one_mul, outerRate]
    field_simp [scale_pos.ne']

/-- The ranges of the two ribbons on the loop. -/
def sideRange (above : Bool) : Fin 2 → Set ℝ :=
  ![Icc (51 / 100) (1 + outerRate true above), Icc (-(1 + outerRate false above)) (49 / 100)]

theorem sideTime_image (above : Bool) (r : Fin 2) :
    sideTime above r '' Icc 0 1 = sideRange above r := by
  have h1 := outerRate_pos true above
  have h2 := outerRate_pos false above
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨s, hs, rfl⟩
    fin_cases r
    exacts [sideTime_mem_left above hs, sideTime_mem_right above hs]
  · fin_cases r <;> simp [sideRange] at hz
    · refine ⟨(1 + outerRate true above - z) / (1 + outerRate true above - 51 / 100),
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
      have e := div_mul_cancel₀ (1 + outerRate true above - z)
        (show (1 : ℝ) + outerRate true above - 51 / 100 ≠ 0 by linarith)
      simp [sideTime, sideEnds]
      linear_combination -e
    · refine ⟨(z + (1 + outerRate false above)) / (49 / 100 + (1 + outerRate false above)),
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
      have e := div_mul_cancel₀ (z + (1 + outerRate false above))
        (show (49 : ℝ) / 100 + (1 + outerRate false above) ≠ 0 by linarith)
      simp [sideTime, sideEnds]
      linear_combination e

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The coloured vectors of a ribbon over a place of the loop. -/
def sideVectors (above : Bool) (col : Bool → C) (r : Fin 2) (z : ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  {w | ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ, w = (sideCurve above z,
    (a * outward (r == 1)) • deriv (sideCurve above) z,
    b • sideFrame above z + e • deriv (sideCurve above) z, col (r == 0))}

/-- The ribbons of a loop on the screen, back in the drawing. -/
theorem map_strandFigure (above : Bool) (col : Bool → C) (a : 𝟙_ C ⟶ col true ⊗ col false)
    (e : col true ⟶ (col false)ᘁ) {κ : Fin 2 → ℝ × ℝ → ℝ × ℝ × ℝ}
    {D : Diagram (ballLoopRow (C := C)) ballLoopRow}
    (hD : D.shape = ⟨ballLoopGraph, ballLoopColouring a e, sideStrand above, sideFraming above,
      κ⟩) :
    ((D.ofShape _ hD).figure.map (sideUnscreen above)).1 =
      ⋃ r, ⋃ z ∈ sideRange above r, sideVectors above col r z := by
  have hv : ∀ r s, deriv (sideStrand above r) s =
      ((sideEnds above r).2 - (sideEnds above r).1) • fderiv ℝ (sideScreen above)
        (sideCurve above (sideTime above r s))
        (deriv (sideCurve above) (sideTime above r s)) := fun r s => by
    rw [(hasDerivAt_sideStrand above r s).deriv, deriv_screenCurve]
  have hcol : ∀ r : Fin 2, (ballLoopColouring a e).ribbon r = col (r == 0) := by
    intro r
    fin_cases r <;> rfl
  have hc : ∀ r : Fin 2,
      0 < ((sideEnds above r).2 - (sideEnds above r).1) * outward (r == 1) := by
    have h1 := outerRate_pos true above
    have h2 := outerRate_pos false above
    intro r
    fin_cases r <;> simp [sideEnds, outward] <;> linarith
  have hsq : ∀ r : Fin 2, outward (r == 1) * outward (r == 1) = 1 := fun r => by
    cases (r == 1) <;> simp [outward]
  ext w
  simp only [mem_iUnion]
  constructor
  · rintro ⟨-, ⟨r, s, hs, a', ha, b, hb, t, rfl⟩, rfl⟩
    change Fin 2 at r
    refine ⟨r, sideTime above r s, sideTime_image above r ▸ mem_image_of_mem _ hs,
      a' * (((sideEnds above r).2 - (sideEnds above r).1) * outward (r == 1)), mul_pos ha (hc r),
      b, hb, t * ((sideEnds above r).2 - (sideEnds above r).1), ?_⟩
    dsimp only [Diagram.ofShape, Shape.strand, Shape.framing, Shape.colouring, Shape.graph]
    simp only [show outward (ballLoopGraph.dir r) = 1 from rfl, hv r s, hcol r, sideFraming,
      map_add, map_smul, smul_smul, fderiv_sideUnscreen_fderiv_sideScreen, sideStrand,
      sideUnscreen_sideScreen, mul_one]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    dsimp only
    congr 1
    rw [mul_assoc, mul_assoc, hsq, mul_one]
  · rintro ⟨r, z, hz, a', ha, b, hb, t, rfl⟩
    rw [← sideTime_image above r] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    set c := (sideEnds above r).2 - (sideEnds above r).1 with hcdef
    have hne : c ≠ 0 := left_ne_zero_of_mul (hc r).ne'
    refine ⟨_, ⟨r, s, hs, a' / (c * outward (r == 1)), div_pos ha (hc r), b, hb, t / c, rfl⟩, ?_⟩
    dsimp only [Diagram.ofShape, Shape.strand, Shape.framing, Shape.colouring, Shape.graph]
    simp only [show outward (ballLoopGraph.dir r) = 1 from rfl, hv r s, hcol r, sideFraming,
      map_add, map_smul, smul_smul, fderiv_sideUnscreen_fderiv_sideScreen, sideStrand,
      sideUnscreen_sideScreen, mul_one, ← hcdef, div_mul_cancel₀ _ hne]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    dsimp only
    congr 1
    field_simp [hne]
    rw [← hsq r]
    field_simp

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Off the poles the vectors of a ribbon are those of the diameter or of a column. -/
theorem sideVectors_inner (above : Bool) (col : Bool → C) (r : Fin 2) {z : ℝ} (h : |z| ≤ 1)
    (w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    w ∈ sideVectors above col r z ↔ ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ, w =
      (innerPoint above z, (a * outward (r == 1)) • deriv (innerPoint above) z,
        b • innerFrame above + e • deriv (innerPoint above) z, col (r == 0)) := by
  have hf : ∀ b : ℝ, b • sideFrame above z = (b / 2) • innerFrame above := fun b => by
    rw [sideFrame_of_mem above h, innerFrame]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  simp only [sideVectors, mem_ofPred_eq, sideCurve_of_mem h,
    (eventuallyEq_innerPoint above h).deriv_eq]
  constructor
  · rintro ⟨a, ha, b, hb, e, rfl⟩
    exact ⟨a, ha, b / 2, half_pos hb, e, by rw [hf]⟩
  · rintro ⟨a, ha, b, hb, e, rfl⟩
    exact ⟨a, ha, 2 * b, by positivity, e, by rw [hf, mul_div_cancel_left₀ _ two_ne_zero]⟩

/-- The ribbon of a pole. -/
def poleRibbon (b : Bool) : Fin 2 :=
  if b then 0 else 1

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem sideVectors_outer (b above : Bool) (col : Bool → C) {s : ℝ} (hs : s ≤ 1)
    (w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    w ∈ sideVectors above col (poleRibbon b)
        (poleLevel b * (1 + outerRate b above * (1 - s))) ↔
      ∃ a > (0 : ℝ), ∃ β > (0 : ℝ), ∃ e : ℝ, w =
        (outerCurve b above s, (a * outward true) • deriv (outerCurve b above) s,
          β • outerFrame b above s + e • deriv (outerCurve b above) s, col b) := by
  obtain ⟨-, e1, e2, e3⟩ := outerCurve_eq_sideCurve b above hs
  have hk := outerRate_pos b above
  have hcol : col (poleRibbon b == 0) = col b := by cases b <;> rfl
  have ho : outward (poleRibbon b == 1) = -poleLevel b := by
    cases b <;> simp [poleRibbon, outward, poleLevel]
  have hne : -(poleLevel b * outerRate b above) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero (by cases b <;> norm_num [poleLevel]) hk.ne')
  simp only [sideVectors, mem_ofPred_eq, e1, e2, e3, hcol, ho, smul_smul,
    show outward true = (1 : ℝ) from rfl, mul_one]
  constructor
  · rintro ⟨a, ha, β, hβ, e, rfl⟩
    refine ⟨a / outerRate b above, div_pos ha hk, β, hβ,
      e / -(poleLevel b * outerRate b above), ?_⟩
    rw [div_mul_cancel₀ _ hne, show a / outerRate b above * -(poleLevel b * outerRate b above) =
      a * -poleLevel b by field_simp]
  · rintro ⟨a, ha, β, hβ, e, rfl⟩
    refine ⟨a * outerRate b above, mul_pos ha hk, β, hβ,
      e * -(poleLevel b * outerRate b above), ?_⟩
    rw [show a * outerRate b above * -poleLevel b = a * -(poleLevel b * outerRate b above) by
      ring]

theorem mem_sideMarks_iff (above : Bool) {z : ℝ}
    (h : z ∈ Icc (-(1 + outerRate false above)) (1 + outerRate true above)) :
    sideCurve above z ∈ sideMarks above ↔ |z| = 1 := by
  have hmark : ∀ b, outerCurve b above 1 = sideCurve above (poleLevel b) := fun b => by
    rw [(outerCurve_eq_sideCurve b above le_rfl).2.1, sub_self, mul_zero, add_zero, mul_one]
  constructor
  · rintro ⟨b, hb⟩
    by_contra hne
    refine abs_sideCurve_fst_ne above h hne ?_
    rw [← hb]
    show |(outerCurve b above 1).1| = 1
    rw [hmark b, sideCurve_of_mem (by cases b <;> norm_num [poleLevel]), innerPoint_pole]
    cases above <;> simp [side]
  · intro habs
    rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl
    · exact ⟨true, (hmark true).trans (by simp [poleLevel])⟩
    · exact ⟨false, (hmark false).trans (by simp [poleLevel])⟩

/-- A ribbon off the poles is its half of the diameter or its column. -/
theorem mem_sideRange_cases (above : Bool) {r : Fin 2} {z : ℝ} (hz : z ∈ sideRange above r) :
    |z| ≤ 1 ∧ z ∈ (![Icc (51 / 100) 1, Icc (-1) (49 / 100)] : Fin 2 → Set ℝ) r ∨
      ∃ b, r = poleRibbon b ∧ ∃ s ∈ Ico (0 : ℝ) 1,
        z = poleLevel b * (1 + outerRate b above * (1 - s)) := by
  have h1 := outerRate_pos true above
  have h2 := outerRate_pos false above
  fin_cases r <;> simp [sideRange] at hz
  · rcases le_or_gt z 1 with hin | hout
    · exact Or.inl ⟨abs_le.2 ⟨by linarith, hin⟩, hz.1, hin⟩
    · refine Or.inr ⟨true, rfl, 1 - (z - 1) / outerRate true above, ⟨?_, ?_⟩, ?_⟩
      · rw [sub_nonneg, div_le_one h1]
        linarith
      · linarith [div_pos (sub_pos.2 hout) h1]
      · simp [poleLevel]
        field_simp
        ring
  · rcases le_or_gt (-1) z with hin | hout
    · exact Or.inl ⟨abs_le.2 ⟨hin, by linarith⟩, hin, hz.2⟩
    · refine Or.inr ⟨false, rfl, 1 - (-z - 1) / outerRate false above, ⟨?_, ?_⟩, ?_⟩
      · rw [sub_nonneg, div_le_one h2]
        linarith
      · linarith [div_pos (show 0 < -z - 1 by linarith) h2]
      · simp [poleLevel]
        field_simp
        ring

theorem pole_mem_sideRange (b above : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    poleLevel b * (1 + outerRate b above * (1 - s)) ∈ sideRange above (poleRibbon b) := by
  have h := outerRate_pos b above
  have h' : 0 ≤ outerRate b above * (1 - s) := mul_nonneg h.le (by linarith [hs.2])
  have h'' : outerRate b above * (1 - s) ≤ outerRate b above :=
    mul_le_of_le_one_right h.le (by linarith [hs.1])
  cases b <;> simp [sideRange, poleRibbon, poleLevel] <;> constructor <;> linarith

theorem sideRange_subset (above : Bool) (r : Fin 2) :
    sideRange above r ⊆ Icc (-(1 + outerRate false above)) (1 + outerRate true above) := by
  have h1 := outerRate_pos true above
  have h2 := outerRate_pos false above
  fin_cases r <;> simp [sideRange] <;> refine Icc_subset_Icc ?_ ?_ <;> linarith

/-- **Off the marks the ribbons are those of the figure of the side.** -/
theorem sideVectors_off_marks (above : Bool) (δ : ℝ) (col : Bool → C)
    (a : 𝟙_ C ⟶ col true ⊗ col false) (e : col true ⟶ (col false)ᘁ) :
    {w ∈ ⋃ r, ⋃ z ∈ sideRange above r, sideVectors above col r z | w.1 ∉ sideMarks above} =
      (sideFigure above δ col a e).1 := by
  ext w
  simp only [sideFigure, mem_ofPred_eq, mem_union, mem_iUnion, curveFigureOn]
  constructor
  · rintro ⟨⟨r, z, hz, hw⟩, hm⟩
    have hne : |z| ≠ 1 := by
      obtain ⟨_, -, _, -, _, rfl⟩ := id hw
      exact fun habs => hm ((mem_sideMarks_iff above (sideRange_subset above r hz)).2 habs)
    rcases mem_sideRange_cases above hz with ⟨hin, hz'⟩ | ⟨b, rfl, s, hs, rfl⟩
    · rw [sideVectors_inner above col r hin] at hw
      obtain ⟨l1, l2⟩ := abs_lt.1 (lt_of_le_of_ne hin hne)
      fin_cases r
      · refine Or.inl (Or.inl ⟨z, ⟨hz'.1, l2⟩, ?_⟩)
        simpa [outward] using hw
      · refine Or.inl (Or.inr ⟨z, ⟨l1, hz'.2⟩, ?_⟩)
        simpa [outward] using hw
    · exact Or.inr ⟨b, s, hs, (sideVectors_outer b above col hs.2.le w).1 hw⟩
  · have h1 := outerRate_pos true above
    have h2 := outerRate_pos false above
    rintro ((⟨z, hz, hw⟩ | ⟨z, hz, hw⟩) | ⟨b, s, hs, hw⟩)
    · have hin : |z| < 1 := abs_lt.2 ⟨by linarith [hz.1], hz.2⟩
      have hr : z ∈ sideRange above 0 := by
        simp [sideRange]
        exact ⟨hz.1, by linarith [hz.2]⟩
      refine ⟨⟨0, z, hr, (sideVectors_inner above col 0 hin.le w).2 (by simpa [outward] using hw)⟩,
        ?_⟩
      obtain ⟨_, -, _, -, _, rfl⟩ := hw
      rw [show (innerPoint above z) = sideCurve above z from (sideCurve_of_mem hin.le).symm,
        mem_sideMarks_iff above (sideRange_subset above 0 hr)]
      exact hin.ne
    · have hin : |z| < 1 := abs_lt.2 ⟨hz.1, by linarith [hz.2]⟩
      have hr : z ∈ sideRange above 1 := by
        simp [sideRange]
        exact ⟨by linarith [hz.1], hz.2⟩
      refine ⟨⟨1, z, hr, (sideVectors_inner above col 1 hin.le w).2 (by simpa [outward] using hw)⟩,
        ?_⟩
      obtain ⟨_, -, _, -, _, rfl⟩ := hw
      rw [show (innerPoint above z) = sideCurve above z from (sideCurve_of_mem hin.le).symm,
        mem_sideMarks_iff above (sideRange_subset above 1 hr)]
      exact hin.ne
    · have hr := pole_mem_sideRange b above (Ico_subset_Icc_self hs)
      refine ⟨⟨poleRibbon b, _, hr, (sideVectors_outer b above col hs.2.le w).2 hw⟩, ?_⟩
      obtain ⟨_, -, _, -, _, rfl⟩ := hw
      rw [(outerCurve_eq_sideCurve b above hs.2.le).2.1,
        mem_sideMarks_iff above (sideRange_subset above _ hr), abs_mul,
        show |poleLevel b| = 1 by cases b <;> norm_num [poleLevel], one_mul]
      have : 0 < outerRate b above * (1 - s) :=
        mul_pos (outerRate_pos b above) (by linarith [hs.2])
      rw [abs_of_pos (by linarith)]
      linarith

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of the ribbons. -/
theorem fst_image_sideVectors (above : Bool) (col : Bool → C) :
    Prod.fst '' (⋃ r, ⋃ z ∈ sideRange above r, sideVectors above col r z) =
      innerPoint above '' (Icc (-1) (49 / 100) ∪ Icc (51 / 100) 1) ∪
        ⋃ b, outerCurve b above '' Icc 0 1 := by
  have h1 := outerRate_pos true above
  have h2 := outerRate_pos false above
  have key : Prod.fst '' (⋃ r, ⋃ z ∈ sideRange above r, sideVectors above col r z) =
      ⋃ r, sideCurve above '' sideRange above r := by
    ext p
    simp only [mem_image, mem_iUnion]
    constructor
    · rintro ⟨w, ⟨r, z, hz, _, -, _, -, _, rfl⟩, rfl⟩
      exact ⟨r, z, hz, rfl⟩
    · rintro ⟨r, z, hz, rfl⟩
      exact ⟨_, ⟨r, z, hz, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
  rw [key]
  ext p
  simp only [mem_iUnion, mem_image, mem_union]
  constructor
  · rintro ⟨r, z, hz, rfl⟩
    rcases mem_sideRange_cases above hz with ⟨hin, hz'⟩ | ⟨b, -, s, hs, rfl⟩
    · refine Or.inl ⟨z, ?_, (sideCurve_of_mem hin).symm⟩
      fin_cases r
      exacts [Or.inr hz', Or.inl hz']
    · exact Or.inr ⟨b, s, Ico_subset_Icc_self hs,
        (outerCurve_eq_sideCurve b above hs.2.le).2.1⟩
  · rintro (⟨z, hz | hz, rfl⟩ | ⟨b, s, hs, rfl⟩)
    · refine ⟨1, z, ?_, sideCurve_of_mem (abs_le.2 ⟨hz.1, by linarith [hz.2]⟩)⟩
      simp [sideRange]
      exact ⟨by linarith [hz.1], hz.2⟩
    · refine ⟨0, z, ?_, sideCurve_of_mem (abs_le.2 ⟨by linarith [hz.1], hz.2⟩)⟩
      simp [sideRange]
      exact ⟨hz.1, by linarith [hz.2]⟩
    · exact ⟨poleRibbon b, _, pole_mem_sideRange b above hs,
        (outerCurve_eq_sideCurve b above hs.2).2.1.symm⟩

section Drawing

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

omit [IsAlgClosed k] [MonoidalLinear k C] in
/-- **The drawing of a side**: through a chart of the three-sphere it is the loop of the side, and
its value is the number of `a ≫ e ▷ col false ≫ ε`. -/
theorem exists_sideDrawing (hθ : IsModular k θ) (col : Bool → C)
    (a : 𝟙_ C ⟶ col true ⊗ col false) (e : col true ⟶ (col false)ᘁ) (above : Bool)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ∃ (X Y : Boundary C) (_hX : X.pts = ∅) (_hY : Y.pts = ∅) (hcX : X.IsCentred)
      (hcY : Y.IsCentred) (d : Diagram X Y) (eX : X.evalObj = Y.evalObj)
      (χ : ℝ × ℝ × ℝ → (BordismB.sphere 2).carrier) (U : Set (ℝ × ℝ × ℝ)),
      IsSpaceChart (BordismB.sphere 2).orientation χ U ∧ column ⊆ U ∧
      (∀ c, ∀ q ∈ unitSquare, (d.plaque c q).1 = 1 / 2 ∧
        ∃ t : ℝ, 0 < t ∧ fderiv ℝ (d.plaque c) q (0, 1) = (0, 0, t)) ∧
      d.presentedVal hθ.1.2 hcX hcY =
        endScalar k (a ≫ (e ▷ (col false)) ≫ (ε_ (col false) ((col false)ᘁ : C))) • eqToHom eX ∧
      {z ∈ (Figure.image (𝓡∂ (2 + 1)) χ d.figure).1 |
          z.1 ∉ (near ∘ drawingSpace) '' sideMarks above} =
        (Figure.image (𝓡∂ (2 + 1)) (near ∘ drawingSpace) (sideFigure above δ col a e)).1 ∧
      (Figure.image (𝓡∂ (2 + 1)) χ d.figure).2 =
        (Figure.image (𝓡∂ (2 + 1)) (near ∘ drawingSpace) (sideFigure above δ col a e)).2 ∧
      Sigma.fst '' (Figure.image (𝓡∂ (2 + 1)) χ d.figure).1 ∪
          ⋃ w ∈ (Figure.image (𝓡∂ (2 + 1)) χ d.figure).2, range w.1 =
        (near ∘ drawingSpace) '' sidePoints above δ := by
  have := hθ.1.1
  obtain ⟨D₀, hD₀, hval⟩ := exists_liftedBallLoop hθ.1.2 a e k TensorCat.IsTensor.unit_end
    (isUprightBox_side above hδ) (isBallLoopOrdered_side above hδ)
    (isLiftedBallLoop_side above hδ)
  set d := D₀.ofShape _ hD₀ with hd
  have hinj : Function.Injective (near ∘ drawingSpace) :=
    injective_near.comp drawingSpace_injective
  have hβ : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (near ∘ drawingSpace) :=
    (isLocalDiffeomorph_near.contMDiff.comp
      contDiff_drawingSpace.contMDiff).mdifferentiable (by simp)
  have himg := (Figure.image_map hβ
    ((contDiff_sideUnscreen above).differentiable (by simp)) d.figure).symm
  have hsq : (d.figure.map (sideUnscreen above)).2 = (sideFigure above δ col a e).2 := by
    have hκ : ∀ c : Fin 2, (unitSquare.domRestrict
        (fun q => sideUnscreen above (1 / 2, edgeAcross above δ c q.1, edgeHeight above c q.2))) =
        unitSquare.domRestrict (if c = 0 then capSquare above else innerSquare above δ) := by
      intro c
      funext q
      fin_cases c
      exacts [sideUnscreen_edge_cap above δ q.2, sideUnscreen_edge_inner above hδ q.2]
    show (fun w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C => (sideUnscreen above ∘ w.1, w.2)) ''
      range _ = _
    rw [← range_comp]
    ext w
    constructor
    · rintro ⟨c, rfl⟩
      change Fin 2 at c
      have h := hκ c
      fin_cases c
      exacts [Or.inl (Prod.ext h rfl), Or.inr (Prod.ext h rfl)]
    · rintro (rfl | rfl)
      exacts [⟨(0 : Fin 2), Prod.ext (hκ 0) rfl⟩, ⟨(1 : Fin 2), Prod.ext (hκ 1) rfl⟩]
  have hstr := map_strandFigure above col a e hD₀
  refine ⟨ballLoopRow, ballLoopRow, rfl, rfl, RibbonDiagramB.isCentred_boundary _,
    RibbonDiagramB.isCentred_boundary _, d, rfl, (near ∘ drawingSpace) ∘ sideUnscreen above, univ,
    isSpaceChart_sideChart above, subset_univ _, fun c q hq => ?_, ?_, ?_, ?_, ?_⟩
  · change Fin 2 at c
    refine ⟨rfl, _, (isUprightBox_side above hδ c).climbing q.2 hq.2, ?_⟩
    refine ((isUprightBox_side above hδ c).fderiv_apply q (0, 1)).trans ?_
    simp
  · rw [hd, Diagram.ofShape_eq]
    simpa using hval
  · rw [himg]
    show {z ∈ _ '' (d.figure.map (sideUnscreen above)).1 | _} = _ '' (sideFigure above δ col a e).1
    rw [← sideVectors_off_marks above δ col a e, ← hstr]
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hm⟩
      exact ⟨w, ⟨hw, fun h => hm ⟨w.1, h, rfl⟩⟩, rfl⟩
    · rintro ⟨w, ⟨hw, hm⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, fun ⟨p, hp, e'⟩ => hm (hinj e' ▸ hp)⟩
  · rw [himg]
    show {w | ∃ w₀ ∈ (d.figure.map (sideUnscreen above)).2, _} = _
    rw [hsq]
    rfl
  · rw [himg, Figure.image_fst_union_iUnion_range, hstr, hsq, fst_image_sideVectors]
    congr 1
    simp only [sideFigure, sidePoints, mem_insert_iff, mem_singleton_iff, iUnion_iUnion_eq_or_left,
      iUnion_iUnion_eq_left, range_domRestrict]

end Drawing

end DefectTQFT.FRS.SphereSketch

end
