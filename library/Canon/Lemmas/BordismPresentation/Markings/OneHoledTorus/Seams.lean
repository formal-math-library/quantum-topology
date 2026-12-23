/-
The three seams of the standard marking of the one-holed torus.
-/
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.BackContinuous
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Twists
import Canon.Lemmas.Surface.EncirclingSeams

/-!
# The seams of the standard marking

The seams span a triangle in the lower half of the pair of pants: two of them, the arcs, run
from the point of the curve to the marked point, the third is the circle `w = i`.  A
homeomorphism which fixes the boundary and the marking keeps each of them: near the marked point
the boundary tells the two arcs apart.

## Main definitions

* `BordismPresentation.OneHoledTorus.fill`: the triangle, parametrised by a square.
* `BordismPresentation.OneHoledTorus.arc`: the arcs.

## Main results

* `BordismPresentation.OneHoledTorus.image_arc_of_isImage`,
  `BordismPresentation.OneHoledTorus.image_seam_of_isImage`.
-/

open scoped Manifold ContDiff Topology
open Set Function Surface Surface.Planar

noncomputable section

namespace BordismPresentation.OneHoledTorus

/-- The triangle of the standard seams, parametrised by a square. -/
def fill (p : ℝ × ℝ) : ℂ :=
  ⟨(1 - clamp p.2) * (2 * clamp p.1 - 1), -(1 / 2) - 3 / 2 * clamp p.2⟩

/-- The parametrisation of the triangle is continuous. -/
theorem continuous_fill : Continuous fill := by
  refine Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk ?_ ?_) <;>
    · unfold clamp
      fun_prop

/-- A point of the disc below the holes is in the pair of pants. -/
theorem mem_holedDisc_of_im {z : ℂ} (h : weight z ≤ 19 / 4) (hi : z.im ≤ -(1 / 2)) :
    z ∈ holedDisc 2 pantsHoles := by
  refine mem_holedDisc_iff.2 ⟨h, ?_⟩
  unfold weight
  nlinarith [sq_abs z.re, sq_nonneg (|z.re| - 1)]

/-- Below the holes one is off the curve. -/
theorem off_curve_of_im {z : ℂ} (hi : z.im < -(1 / 2)) : weight z ≠ 2 * |z.re| := by
  intro h
  unfold weight at h
  nlinarith [sq_abs z.re, sq_nonneg (|z.re| - 1)]

/-- The triangle lies in the pair of pants. -/
theorem fill_mem (p : ℝ × ℝ) : fill p ∈ holedDisc 2 pantsHoles := by
  obtain ⟨a0, a1⟩ := clamp_mem p.1
  obtain ⟨b0, b1⟩ := clamp_mem p.2
  refine mem_holedDisc_of_im ?_ ?_
  · show ((1 - clamp p.2) * (2 * clamp p.1 - 1)) ^ 2 + (-(1 / 2) - 3 / 2 * clamp p.2) ^ 2 +
      3 / 4 ≤ 19 / 4
    have h : (2 * clamp p.1 - 1) ^ 2 ≤ 1 := by nlinarith [mul_nonneg a0 (sub_nonneg.2 a1)]
    have h' := mul_le_mul_of_nonneg_left h (sq_nonneg (1 - clamp p.2))
    nlinarith [mul_nonneg b0 (sub_nonneg.2 b1)]
  · show -(1 / 2) - 3 / 2 * clamp p.2 ≤ _
    linarith

/-- The top edge of the square goes to the lowest point of the outer circle. -/
theorem fill_top (s : ℝ) : fill (s, 1) = outerPoint := by
  have h : clamp 1 = 1 := clamp_of_mem (right_mem_Icc.2 zero_le_one)
  apply Complex.ext <;> simp [fill, h, outerPoint] <;> norm_num

/-- The lower corners go to the lowest points of the holes. -/
theorem fill_ends : fill (0, 0) = leftPoint ∧ fill (1, 0) = rightPoint := by
  have h0 : clamp 0 = 0 := clamp_of_mem (left_mem_Icc.2 zero_le_one)
  have h1 : clamp 1 = 1 := clamp_of_mem (right_mem_Icc.2 zero_le_one)
  constructor <;> apply Complex.ext <;> norm_num [fill, h0, h1, leftPoint, rightPoint]

/-- The bottom edge goes to the segment between the holes. -/
theorem fill_bottom_mem (s : ℝ) : fill (s, 0) ∈ segment ℝ leftPoint rightPoint := by
  obtain ⟨a0, a1⟩ := clamp_mem s
  have h0 : clamp 0 = 0 := clamp_of_mem (left_mem_Icc.2 zero_le_one)
  refine mem_seamSegment.2 ⟨by simp [fill, h0], ?_⟩
  show |(1 - clamp 0) * (2 * clamp s - 1)| ≤ 1
  rw [h0, abs_le]
  constructor <;> linarith

/-- Above the bottom edge the triangle lies below the holes. -/
theorem im_fill_lt {s t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : (fill (s, t)).im < -(1 / 2) := by
  show -(1 / 2) - 3 / 2 * clamp t < _
  rw [clamp_of_mem (Ioc_subset_Icc_self ht)]
  linarith [ht.1]

/-- A vertical line of the square goes to a segment. -/
theorem segment_eq_fill (s : ℝ) :
    segment ℝ (fill (s, 0)) outerPoint = (fun t => fill (s, t)) '' Icc (0 : ℝ) 1 := by
  rw [segment_eq_image]
  refine image_congr fun t ht => ?_
  have h0 : clamp 0 = 0 := clamp_of_mem (left_mem_Icc.2 zero_le_one)
  apply Complex.ext <;> simp [fill, h0, clamp_of_mem ht, outerPoint] <;> ring

/-- The arcs from the point of the curve to the marked point, for `s = 0` and `s = 1`. -/
def arc (s : ℝ) : Set Body :=
  (fun t => chart (fill (s, t))) '' Icc (0 : ℝ) 1

/-- An arc does not cross itself. -/
theorem injOn_arc {s : ℝ} (hs : s = 0 ∨ s = 1) :
    InjOn (fun t => chart (fill (s, t))) (Icc (0 : ℝ) 1) := by
  have h0 : chart (fill (s, 0)) = basePoint := by
    rcases hs with rfl | rfl
    exacts [fill_ends.1 ▸ chart_ends.1, fill_ends.2 ▸ chart_ends.2]
  have key : ∀ t ∈ Ioc (0 : ℝ) 1, chart (fill (s, t)) ≠ basePoint := fun t ht e =>
    off_curve_of_im (im_fill_lt ht)
      ((chart_fst_eq_iff (fill_mem _)).1 (congrArg (fun x : Body => (x : ℂ × ℂ).1) e))
  intro t ht u hu e
  simp only at e
  rcases ht.1.eq_or_lt with rfl | ht'
  · rcases hu.1.eq_or_lt with rfl | hu'
    · rfl
    · exact absurd (e.symm.trans h0) (key u ⟨hu', hu.2⟩)
  rcases hu.1.eq_or_lt with rfl | hu'
  · exact absurd (e.trans h0) (key t ⟨ht', ht.2⟩)
  have h : (fill (s, t)).im = (fill (s, u)).im := by
    rw [← back_chart (fill_mem _) (off_curve_of_im (im_fill_lt ⟨ht', ht.2⟩)), e,
      back_chart (fill_mem _) (off_curve_of_im (im_fill_lt ⟨hu', hu.2⟩))]
  simp only [fill, clamp_of_mem ht, clamp_of_mem hu] at h
  linarith

/-- Both arcs reach the marked point. -/
theorem mem_arc_outer (s : ℝ) : chart outerPoint ∈ arc s :=
  ⟨1, right_mem_Icc.2 zero_le_one, congrArg chart (fill_top s)⟩

/-- The marked point is on the boundary. -/
theorem outer_mem_boundary : chart outerPoint ∈ (𝓡∂ 2).boundary Body :=
  image_chart_outer ▸ mem_image_of_mem _ (by simp [outerPoint])

/-- The closed seam misses the marked point. -/
theorem outer_notMem_seam : chart outerPoint ∉ seam := fun h => by
  have hb := outer_mem_boundary
  rw [boundary_eq] at hb
  have h2 : (chart outerPoint : ℂ × ℂ).2 = Complex.I := h
  have hu := (abs_le.1 (abs_circle_re_le (toTorus (chart outerPoint)).1)).2
  rw [coe_toTorus_fst] at hu
  change level _ = 0 at hb
  unfold level at hb
  rw [h2, Complex.I_re] at hb
  linarith

/-- The arcs differ. -/
theorem arc_zero_ne_arc_one : arc 0 ≠ arc 1 := fun e => by
  obtain ⟨t, ht, h⟩ := e.subset (mem_image_of_mem (fun t => chart (fill (0, t)))
    (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num))
  simp only at h
  have hh := off_curve_of_im (im_fill_lt (s := 0) (t := 1 / 2) (by norm_num))
  rcases ht.1.eq_or_lt with rfl | ht'
  · exact hh ((chart_fst_eq_iff (fill_mem _)).1 (h ▸ (fill_ends.2.symm ▸ chart_ends.2 :
      chart (fill (1, 0)) = basePoint) ▸ rfl))
  have e' : fill (1, t) = fill (0, 1 / 2) := by
    rw [← back_chart (fill_mem _) (off_curve_of_im (im_fill_lt ⟨ht', ht.2⟩)), h,
      back_chart (fill_mem _) hh]
  have h1 := congrArg Complex.re e'
  have h2 := congrArg Complex.im e'
  simp only [fill, clamp_of_mem ht, clamp_of_mem (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num),
    clamp_of_mem (left_mem_Icc.2 zero_le_one), clamp_of_mem (right_mem_Icc.2 zero_le_one)] at h1 h2
  linarith

/-- The seams of the marking are the closed seam and the two arcs. -/
theorem seams_marking : marking.seams = {seam, arc 0, arc 1} := by
  have ha : ∀ s, chart '' segment ℝ (fill (s, 0)) outerPoint = arc s := fun s => by
    rw [segment_eq_fill, image_image]
    rfl
  show ⋃ φ ∈ ({chart} : Set (ℂ → Body)), (fun s => φ '' s) '' standardSeams = _
  rw [biUnion_singleton, standardSeams, image_insert_eq, image_insert_eq, image_singleton,
    ← fill_ends.1, ← fill_ends.2, ha, ha, fill_ends.1, fill_ends.2]
  rw [show chart '' segment ℝ leftPoint rightPoint = seam from image_chart_seam]

section Fixed

variable {g : homeoGroup orientation (∅ : Set Body)}

/-- The marked point is fixed. -/
theorem apply_outer : (g : Body ≃ₜ Body) (chart outerPoint) = chart outerPoint :=
  g.2.2.1 _ outer_mem_boundary

/-- The point of the curve is fixed by a symmetry of the marking. -/
theorem apply_basePoint (hg : Marking.IsImage (X := eSurface) (g : Body ≃ₜ Body) marking marking) :
    (g : Body ≃ₜ Body) basePoint = basePoint := by
  have h := hg.2.1.symm.subset (mem_image_of_mem _ (mem_singleton basePoint))
  exact h

/-- The curve is kept by a symmetry of the marking. -/
theorem image_curve_of_isImage
    (hg : Marking.IsImage (X := eSurface) (g : Body ≃ₜ Body) marking marking) :
    (g : Body ≃ₜ Body) '' curve = curve :=
  hg.1.symm.subset (mem_image_of_mem _ (mem_singleton curve))

/-- An arc does not go to the other one, as the boundary is fixed. -/
theorem image_arc_zero_ne
    (h0 : (g : Body ≃ₜ Body) '' arc 0 = arc 1) : (g : Body ≃ₜ Body) '' arc 1 ≠ arc 0 := by
  intro h1
  set G : ℂ → Circle × Circle := fun z => toTorus ((g : Body ≃ₜ Body) (chart z)) with hG
  set D := holedDisc 2 pantsHoles
  have hGc : ContinuousOn G D := isEmbedding_toTorus.continuous.comp_continuousOn
    ((g : Body ≃ₜ Body).continuous.comp_continuousOn continuousOn_chart)
  set U := {p : Circle × Circle | 0 ≤ level (coords p) ∧ (p.1 : ℂ) ≠ -1}
  have hq : outerPoint ∈ D := outer_subset (by simp [outerPoint])
  have hqn : weight outerPoint ≠ 2 * |outerPoint.re| := off_curve_of_im (by norm_num [outerPoint])
  have hGq : G outerPoint = toTorus (chart outerPoint) := congrArg toTorus apply_outer
  have hqU : G outerPoint ∈ U := by
    rw [hGq]
    exact ⟨(chart outerPoint).2.2, fun e => hqn ((chart_fst_eq_iff hq).1 e)⟩
  -- near the lowest point of the outer circle the image stays below the holes
  have h1' : ∀ᶠ z in 𝓝[D] outerPoint, G z ∈ U := by
    have hne : ∀ᶠ z in 𝓝[D] outerPoint, ((G z).1 : ℂ) ≠ -1 :=
      ((continuous_subtype_val.comp continuous_fst).continuousAt.comp_continuousWithinAt
        (hGc outerPoint hq)).eventually_ne hqU.2
    exact hne.mono fun z hz => ⟨((g : Body ≃ₜ Body) (chart z)).2.2, hz⟩
  have hb : ContinuousWithinAt (back ∘ G) D outerPoint :=
    (continuousOn_back _ hqU).comp_of_preimage_mem_nhdsWithin (hGc outerPoint hq) h1'
  have h2' : ∀ᶠ z in 𝓝[D] outerPoint, (back (G z)).im < -1 := by
    refine (Complex.continuous_im.continuousAt.comp_continuousWithinAt hb).eventually
      (eventually_lt_nhds ?_)
    show (back (G outerPoint)).im < -1
    rw [hGq, back_chart hq hqn]
    norm_num [outerPoint]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (h1'.and h2')
  obtain ⟨ε, hε0, hε4, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 4 ∧ 3 * ε < δ :=
    ⟨min (1 / 8) (δ / 4), lt_min (by norm_num) (by linarith),
      (min_le_left _ _).trans_lt (by norm_num), by linarith [min_le_right (1 / 8) (δ / 4)]⟩
  -- a path from the second arc to the boundary on the right of the first
  set r := √(4 - ε ^ 2) with hr
  have hr2 : r ^ 2 = 4 - ε ^ 2 := Real.sq_sqrt (by nlinarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrle : r ≤ 2 := by nlinarith
  have hrge : 2 - ε ^ 2 ≤ r := by nlinarith
  set γ : ℝ → ℂ := fun t => ⟨ε, (1 - t) * (-2 + 3 / 2 * ε) + t * (-r)⟩ with hγ
  have hγc : Continuous γ := by
    refine Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk ?_ ?_) <;> fun_prop
  have hγim : ∀ t ∈ Icc (0 : ℝ) 1,
      -r ≤ (γ t).im ∧ (γ t).im ≤ -2 + 3 / 2 * ε := fun t ht => by
    obtain ⟨t0, t1⟩ := ht
    show -r ≤ (1 - t) * (-2 + 3 / 2 * ε) + t * (-r) ∧
      (1 - t) * (-2 + 3 / 2 * ε) + t * (-r) ≤ _
    have hle : -r ≤ -2 + 3 / 2 * ε := by nlinarith
    constructor <;> nlinarith [mul_nonneg t0 (sub_nonneg.2 hle),
      mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 hle)]
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball outerPoint δ ∩ D := fun t ht => by
    obtain ⟨a, b⟩ := hγim t ht
    refine ⟨?_, mem_holedDisc_of_im ?_ (by linarith)⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      simp only [Complex.sub_re, Complex.sub_im, outerPoint]
      norm_num
      rw [show (γ t).re = ε from rfl, abs_of_pos hε0, abs_of_nonneg (by linarith)]
      linarith
    · show ε ^ 2 + (γ t).im ^ 2 + 3 / 4 ≤ 19 / 4
      nlinarith
  have hpath : ContinuousOn (fun t => (back (G (γ t)))) (Icc 0 1) :=
    (continuousOn_back.comp (hGc.comp hγc.continuousOn fun t ht => (hmem t ht).2)
      fun t ht => (hball (hmem t ht)).1)
  set ℓ : ℂ → ℝ := fun z => 3 / 2 * z.re - (z.im + 2) with hℓ
  have hcont : ContinuousOn (fun t => ℓ (back (G (γ t)))) (Icc 0 1) :=
    (by fun_prop : Continuous ℓ).comp_continuousOn hpath
  have hstart : ℓ (back (G (γ 0))) < 0 := by
    have h2 : γ 0 = fill (1, 1 - ε) := by
      apply Complex.ext <;>
        simp [hγ, fill, clamp_of_mem (show (1 - ε : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> linarith),
          clamp_of_mem (right_mem_Icc.2 (zero_le_one' ℝ))] <;> ring
    obtain ⟨u, hu, hue⟩ := h1.subset (mem_image_of_mem _ (h2 ▸ mem_image_of_mem
      (fun t => chart (fill (1, t))) (show 1 - ε ∈ Icc (0 : ℝ) 1 by constructor <;> linarith) :
        chart (γ 0) ∈ arc 1))
    simp only at hue
    have hne : u ≠ 1 := by
      rintro rfl
      rw [fill_top, ← apply_outer (g := g)] at hue
      have := (g : Body ≃ₜ Body).injective hue
      rw [← fill_top 1, h2] at this
      linarith [injOn_arc (Or.inr rfl) (right_mem_Icc.2 zero_le_one)
        (show 1 - ε ∈ Icc (0 : ℝ) 1 by constructor <;> linarith) this]
    have hU := (hball (hmem 0 (left_mem_Icc.2 zero_le_one))).1
    have hw : back (G (γ 0)) = fill (0, u) := by
      show back (toTorus ((g : Body ≃ₜ Body) (chart (γ 0)))) = _
      rw [← hue]
      refine back_chart (fill_mem _) fun e => hU.2 ?_
      show ((g : Body ≃ₜ Body) (chart (γ 0)) : ℂ × ℂ).1 = -1
      rw [← hue]
      exact (chart_fst_eq_iff (fill_mem _)).2 e
    rw [hw]
    show 3 / 2 * ((1 - clamp u) * (2 * clamp 0 - 1)) - (-(1 / 2) - 3 / 2 * clamp u + 2) < 0
    rw [clamp_of_mem (left_mem_Icc.2 zero_le_one), clamp_of_mem hu]
    linarith [lt_of_le_of_ne hu.2 hne]
  have hend : 0 < ℓ (back (G (γ 1))) := by
    have hz := (hmem 1 (right_mem_Icc.2 zero_le_one)).2
    have hout : γ 1 ∈ Metric.sphere (0 : ℂ) 2 := by
      rw [mem_outer_iff]
      show ε ^ 2 + ((1 - 1) * (-2 + 3 / 2 * ε) + 1 * -r) ^ 2 + 3 / 4 = 19 / 4
      linear_combination hr2
    have hfix : G (γ 1) = toTorus (chart (γ 1)) :=
      congrArg toTorus (g.2.2.1 _ (image_chart_outer ▸ mem_image_of_mem _ hout))
    rw [hfix, back_chart hz (off_curve_of_im
      (by have := (hγim 1 (right_mem_Icc.2 zero_le_one)).2; linarith))]
    show 0 < 3 / 2 * ε - ((1 - 1) * (-2 + 3 / 2 * ε) + 1 * -r + 2)
    nlinarith
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc zero_le_one hcont ⟨hstart.le, hend.le⟩
  obtain ⟨hU, hlow⟩ := hball (hmem t ht)
  change ℓ (back (G (γ t))) = 0 at hzero
  have hw := back_spec hU.1 hU.2
  set w := back (G (γ t)) with hwdef
  have hchart : chart w = (g : Body ≃ₜ Body) (chart (γ t)) := chart_back hU.2
  have hwle := (mem_holedDisc_iff.1 hw.1).1
  -- the image is on the second arc
  obtain ⟨a, b⟩ := w
  have hab : b = 3 / 2 * a - 2 := by
    change 3 / 2 * a - (b + 2) = 0 at hzero
    linarith
  change b < -1 at hlow
  have ha : 0 ≤ a := by
    change a ^ 2 + b ^ 2 + 3 / 4 ≤ 19 / 4 at hwle
    by_contra hneg
    rw [hab] at hwle
    nlinarith
  have hwarc : (g : Body ≃ₜ Body) (chart (γ t)) ∈ (g : Body ≃ₜ Body) '' arc 0 := by
    rw [h0, ← hchart]
    refine ⟨1 - a, ⟨by linarith, by linarith⟩, congrArg chart ?_⟩
    apply Complex.ext <;>
      simp [fill, clamp_of_mem (show (1 - a : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> linarith),
        clamp_of_mem (right_mem_Icc.2 (zero_le_one' ℝ)), hab] <;> ring
  rw [(g : Body ≃ₜ Body).injective.mem_set_image] at hwarc
  obtain ⟨v, hv, hve⟩ := hwarc
  simp only at hve
  -- so the point was on the first arc, which the path avoids
  have hzim : (γ t).im < -(1 / 2) := by linarith [(hγim t ht).2]
  have hzv : γ t = fill (0, v) := by
    rw [← back_chart (hmem t ht).2 (off_curve_of_im hzim), ← hve]
    refine back_chart (fill_mem _) fun e => off_curve_of_im hzim ?_
    refine (chart_fst_eq_iff (hmem t ht).2).1 ?_
    rw [← hve]
    exact (chart_fst_eq_iff (fill_mem _)).2 e
  have hre : ε = (1 - clamp v) * (2 * clamp 0 - 1) := congrArg Complex.re hzv
  rw [clamp_of_mem (left_mem_Icc.2 zero_le_one), clamp_of_mem hv] at hre
  linarith [hv.2]

/-- The arcs are kept. -/
theorem image_arc_of_isImage
    (hg : Marking.IsImage (X := eSurface) (g : Body ≃ₜ Body) marking marking) {s : ℝ}
    (hs : s = 0 ∨ s = 1) : (g : Body ≃ₜ Body) '' arc s = arc s := by
  have hmap : ∀ s', s' = 0 ∨ s' = 1 →
      (g : Body ≃ₜ Body) '' arc s' = arc 0 ∨ (g : Body ≃ₜ Body) '' arc s' = arc 1 := by
    intro s' hs'
    have h : (g : Body ≃ₜ Body) '' arc s' ∈ marking.seams := hg.2.2.symm.subset
      (mem_image_of_mem _ (by rw [seams_marking]; rcases hs' with rfl | rfl <;> simp))
    rw [seams_marking] at h
    rcases h with h | h | h
    · exact absurd (h.subset ⟨_, mem_arc_outer s', apply_outer⟩) outer_notMem_seam
    · exact Or.inl h
    · exact Or.inr h
  have hinj := (image_injective.2 (g : Body ≃ₜ Body).injective)
  rcases hmap 0 (Or.inl rfl) with a | a <;> rcases hmap 1 (Or.inr rfl) with b | b
  · exact absurd (hinj (a.trans b.symm)) arc_zero_ne_arc_one
  · rcases hs with rfl | rfl <;> assumption
  · exact absurd b (image_arc_zero_ne a)
  · exact absurd (hinj (a.trans b.symm)) arc_zero_ne_arc_one

/-- The closed seam is kept. -/
theorem image_seam_of_isImage
    (hg : Marking.IsImage (X := eSurface) (g : Body ≃ₜ Body) marking marking) :
    (g : Body ≃ₜ Body) '' seam = seam := by
  have h : (g : Body ≃ₜ Body) '' seam ∈ marking.seams :=
    hg.2.2.symm.subset (mem_image_of_mem _ (by rw [seams_marking]; simp))
  have hne : ∀ s, s = 0 ∨ s = 1 → (g : Body ≃ₜ Body) '' seam ≠ arc s := fun s hs e =>
    outer_notMem_seam ((image_injective.2 (g : Body ≃ₜ Body).injective
      ((image_arc_of_isImage hg hs).trans e.symm)).subset (mem_arc_outer s))
  rw [seams_marking] at h
  rcases h with h | h | h
  exacts [h, absurd h (hne 0 (Or.inl rfl)), absurd h (hne 1 (Or.inr rfl))]

end Fixed

end BordismPresentation.OneHoledTorus
