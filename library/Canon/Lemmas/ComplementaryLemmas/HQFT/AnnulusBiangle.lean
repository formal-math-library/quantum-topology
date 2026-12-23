/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.HQFT.AnnulusSkeleton
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# A biangle in a skeleton of the annulus

A part of the lower leg of the cross in the annulus is replaced by a circle.  The result is again a
skeleton of the annulus, and the replacement is a biangular move.

## Main definitions

* `ComplementaryLemmas.AnnulusBiangle.chart`: a plane in the annulus around a part of the lower leg.
* `ComplementaryLemmas.AnnulusBiangle.biangleSkeleton`: the skeleton with the circle.

## Main results

* `ComplementaryLemmas.AnnulusBiangle.isBigonMove`: the skeletons are related by a biangular move.
-/

open ComplementaryLemmas.AnnulusRegion ComplementaryLemmas.AnnulusSkeleton Bordism.HQFTBridge
  Canon.Models.Annulus HQFT Metric Set Topology Topology.CWComplex

noncomputable section

namespace ComplementaryLemmas.AnnulusBiangle

/-! ### Coordinates around the segment -/

/-- The signed distance of a point to the segment of angle `1 / 2`. -/
def offset (p : Ann) : ℝ := L 0 p.1 - 1 / 2

/-- The signed distance to the segment is at most `1 / 2`. -/
theorem offset_mem (p : Ann) : offset p ∈ Ico (-(1 / 2) : ℝ) (1 / 2) := by
  obtain ⟨h₀, h₁⟩ := L_mem 0 p.1
  constructor <;> unfold offset <;> linarith

/-- The signed distance to the segment of a point. -/
theorem offset_point {v : ℝ} (hv : v ∈ Ico (-(1 / 2) : ℝ) (1 / 2)) (t : ℝ) :
    offset (point (1 / 2 + v) t) = v := by
  have h : L 0 ((1 / 2 + v : ℝ) : Circ) = 1 / 2 + v :=
    AddCircle.equivIco_coe_of_mem ⟨by linarith [hv.1], by linarith [hv.2]⟩
  exact sub_eq_of_eq_add' h

/-- A point is determined by its signed distance to the segment and its height. -/
theorem point_offset (p : Ann) : point (1 / 2 + offset p) p.2 = p :=
  Prod.ext ((congrArg _ (add_sub_cancel _ _)).trans (coe_L 0 p.1)) (projIcc_val zero_le_one p.2)

/-- The signed distance to the segment is continuous on a neighbourhood of the segment. -/
theorem continuousOn_offset : ContinuousOn offset {p | p.1 ≠ 0} := fun _ hp =>
  (((continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco 1 0 hp)).comp
    continuous_fst.continuousAt).sub continuousAt_const).continuousWithinAt

/-- The angle in terms of the signed distance to the segment. -/
theorem angle_eq (p : Ann) : angle p = 1 / 2 + offset p ∧ 0 ≤ offset p ∨
    angle p = 3 / 2 + offset p ∧ offset p < 0 := by
  obtain ⟨h₀, h₁⟩ := offset_mem p
  rcases le_or_gt 0 (offset p) with h | h
  · refine .inl ⟨?_, h⟩
    conv_lhs => rw [← point_offset p]
    exact angle_point ⟨by linarith, by linarith⟩ _
  · refine .inr ⟨?_, h⟩
    conv_lhs => rw [← point_offset p, ← point_add_one]
    rw [angle_point ⟨by linarith, by linarith⟩]
    ring

/-- The points of angle `1 / 2` are those at distance zero to the segment. -/
theorem angle_eq_half_iff {p : Ann} : angle p = 1 / 2 ↔ offset p = 0 := by
  obtain ⟨h₀, h₁⟩ := offset_mem p
  rcases angle_eq p with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> constructor <;> intro h₂ <;> linarith

/-- The region of a collar in terms of the signed distance to the segment. -/
theorem mem_region_iff {w : ℝ → ℝ} (h₀ : ∀ t, 0 ≤ w t) {b : Bool} {p : Ann} :
    p ∈ region w b ↔ fs b p.2 < 1 / 2 ∧ w (fs b p.2) < |offset p| := by
  have h := h₀ (fs b p.2)
  obtain ⟨h₁, h₂⟩ := offset_mem p
  refine and_congr_right fun _ => ?_
  rw [lt_abs]
  rcases angle_eq p with ⟨ha, h₃⟩ | ⟨ha, h₃⟩ <;> rw [ha] <;> constructor
  · exact fun h' => .inl (by linarith [h'.1])
  · rintro (h' | h') <;> constructor <;> linarith
  · exact fun h' => .inr (by linarith [h'.2])
  · rintro (h' | h') <;> constructor <;> linarith

/-! ### A disc around a part of the segment -/

/-- The squared distance to the point of height `1 / 4` of the segment. -/
def sqDist (p : Ann) : ℝ := offset p ^ 2 + ((p.2 : ℝ) - 1 / 4) ^ 2

/-- The coordinates of a point near the segment. -/
theorem coord_point {x y : ℝ} (hx : |x| < 1 / 4) (hy : |y| < 1 / 4) :
    offset (point (1 / 2 + x) (1 / 4 + y)) = x ∧
      ((point (1 / 2 + x) (1 / 4 + y)).2 : ℝ) = 1 / 4 + y := by
  rw [abs_lt] at hx hy
  exact ⟨offset_point ⟨by linarith, by linarith⟩ _, snd_point _ ⟨by linarith, by linarith⟩⟩

/-- The squared distance of a point near the segment. -/
theorem sqDist_point {x y : ℝ} (hx : |x| < 1 / 4) (hy : |y| < 1 / 4) :
    sqDist (point (1 / 2 + x) (1 / 4 + y)) = x ^ 2 + y ^ 2 := by
  rw [sqDist, (coord_point hx hy).1, (coord_point hx hy).2, add_sub_cancel_left]

/-- The squared distance is continuous. -/
theorem continuousOn_sqDist : ContinuousOn sqDist {p | p.1 ≠ 0} :=
  (continuousOn_offset.pow 2).add (Continuous.continuousOn (by fun_prop))

/-- A disc around a point of the segment does not go around the annulus. -/
theorem fst_ne_zero {p : Ann} (hp : sqDist p < 1 / 32) : p.1 ≠ 0 := by
  intro h
  have h' : offset p = -(1 / 2) := by
    rw [offset, h, ← AddCircle.coe_zero, L, AddCircle.equivIco_coe_of_mem (by norm_num)]
    norm_num
  rw [sqDist, h'] at hp
  linarith [sq_nonneg ((p.2 : ℝ) - 1 / 4)]

/-- A disc around a point of the segment is open. -/
theorem isOpen_sqDist_lt {r : ℝ} (hr : r ≤ 1 / 32) : IsOpen {p | sqDist p < r} := by
  convert continuousOn_sqDist.isOpen_inter_preimage (isOpen_ne_fun continuous_fst continuous_const)
    (isOpen_Iio (a := r)) using 1
  exact (inter_eq_right.2 fun p hp => fst_ne_zero (lt_of_lt_of_le hp hr)).symm

/-- The radius of the disc. -/
def radius : ℝ := √2 / 8

/-- The square of the radius. -/
theorem radius_sq : radius ^ 2 = 1 / 32 := by
  rw [radius, div_pow, Real.sq_sqrt zero_le_two]
  norm_num

/-- The radius is positive. -/
theorem radius_pos : 0 < radius := by
  unfold radius
  positivity

/-- The disc of the given radius is small. -/
theorem abs_radius_mul_lt {x : ℝ} (hx : |x| ≤ 1) : |radius * x| < 1 / 4 := by
  refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
  rw [mul_pow, radius_sq]
  have := (sq_le_one_iff_abs_le_one x).2 hx
  linarith

/-- The map from the unit disc to the annulus. -/
def discMap (z : ℂ) : Ann := point (1 / 2 + radius * z.im) (1 / 4 + radius * z.re)

/-- The coordinates of a point of the disc. -/
theorem coord_discMap {z : ℂ} (hz : ‖z‖ ≤ 1) :
    offset (discMap z) = radius * z.im ∧ ((discMap z).2 : ℝ) = 1 / 4 + radius * z.re :=
  coord_point (abs_radius_mul_lt ((Complex.abs_im_le_norm z).trans hz))
    (abs_radius_mul_lt ((Complex.abs_re_le_norm z).trans hz))

/-- The squared distance of a point of the disc to its centre. -/
theorem sqDist_discMap {z : ℂ} (hz : ‖z‖ ≤ 1) : sqDist (discMap z) = ‖z‖ ^ 2 / 32 := by
  rw [sqDist, (coord_discMap hz).1, (coord_discMap hz).2, add_sub_cancel_left, mul_pow, mul_pow,
    radius_sq, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The unit disc as a disc in the annulus. -/
def disc : OpenPartialHomeomorph ℂ Ann where
  toFun := discMap
  invFun p := Complex.equivRealProdCLM.symm ((p.2 - 1 / 4) / radius, offset p / radius)
  source := ball 0 1
  target := {p | sqDist p < 1 / 32}
  map_source' z hz := by
    rw [mem_ball_zero_iff] at hz
    have := (sq_lt_one_iff₀ (norm_nonneg z)).2 hz
    exact (sqDist_discMap hz.le).trans_lt (by linarith)
  map_target' p hp := by
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    change (p.2 - 1 / 4) / radius * ((p.2 - 1 / 4) / radius) +
      offset p / radius * (offset p / radius) < 1
    rw [← sq, ← sq, div_pow, div_pow, radius_sq, add_comm, ← add_div, div_lt_one (by norm_num)]
    exact hp
  left_inv' z hz := by
    rw [mem_ball_zero_iff] at hz
    rw [(coord_discMap hz.le).1, (coord_discMap hz.le).2, add_sub_cancel_left,
      mul_div_cancel_left₀ _ radius_pos.ne', mul_div_cancel_left₀ _ radius_pos.ne']
    rfl
  right_inv' p hp := by
    change point (1 / 2 + radius * (offset p / radius)) (1 / 4 + radius * ((p.2 - 1 / 4) / radius))
      = p
    rw [mul_div_cancel₀ _ radius_pos.ne', mul_div_cancel₀ _ radius_pos.ne', add_sub_cancel,
      point_offset]
  open_source := isOpen_ball
  open_target := isOpen_sqDist_lt le_rfl
  continuousOn_toFun := Continuous.continuousOn (by unfold discMap; fun_prop)
  continuousOn_invFun := by
    refine Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (.prodMk ?_ ?_)
    · exact Continuous.continuousOn (by fun_prop)
    · exact (continuousOn_offset.mono fun p => fst_ne_zero).div_const _

/-- The plane as a disc in the annulus. -/
def chart : OpenPartialHomeomorph ℂ Ann := OpenPartialHomeomorph.univUnitBall.trans' disc rfl

/-- The plane is embedded. -/
theorem isOpenEmbedding_chart : IsOpenEmbedding chart := chart.isOpenEmbedding rfl

/-- The image of the plane. -/
theorem range_chart : range chart = {p | sqDist p < 1 / 32} := by
  rw [← image_univ]
  exact chart.image_source_eq_target

/-- The point of the unit disc that corresponds to a point of the plane. -/
theorem norm_unitBall_lt (z : ℂ) : ‖OpenPartialHomeomorph.univUnitBall z‖ < 1 :=
  mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ z))

/-- The signed distance of a point of the chart to the segment. -/
theorem offset_chart (z : ℂ) : offset (chart z) = radius * ((√(1 + ‖z‖ ^ 2))⁻¹ * z.im) := by
  refine (coord_discMap (norm_unitBall_lt z).le).1.trans ?_
  rw [OpenPartialHomeomorph.univUnitBall_apply, Complex.real_smul, Complex.im_ofReal_mul]

/-- The height of a point of the chart. -/
theorem height_chart (z : ℂ) :
    ((chart z).2 : ℝ) = 1 / 4 + radius * ((√(1 + ‖z‖ ^ 2))⁻¹ * z.re) := by
  refine (coord_discMap (norm_unitBall_lt z).le).2.trans ?_
  rw [OpenPartialHomeomorph.univUnitBall_apply, Complex.real_smul, Complex.re_ofReal_mul]

/-- The ends of the diameter in the chart. -/
theorem chart_ofReal {s : ℝ} (hs : |s| = 1) : chart s = point (1 / 2) (1 / 4 + s / 8) := by
  refine (point_offset _).symm.trans ?_
  rw [offset_chart, height_chart, Complex.ofReal_im, Complex.ofReal_re, mul_zero, mul_zero,
    add_zero, Complex.norm_real, Real.norm_eq_abs, hs, radius]
  congr 2
  norm_num
  field_simp

/-- The squared distance of a point of the chart to its centre. -/
theorem sqDist_chart (z : ℂ) :
    sqDist (chart z) - 1 / 64 = (‖z‖ ^ 2 - 1) / (64 * (1 + ‖z‖ ^ 2)) := by
  have h : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have h' : sqDist (chart z) = ‖OpenPartialHomeomorph.univUnitBall z‖ ^ 2 / 32 :=
    sqDist_discMap (norm_unitBall_lt z).le
  rw [h', OpenPartialHomeomorph.univUnitBall_apply, norm_smul, mul_pow, norm_inv, inv_pow,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt h.le]
  field_simp
  ring

/-- The points of the open unit disc are those near the centre. -/
theorem sqDist_chart_lt_iff {z : ℂ} : sqDist (chart z) < 1 / 64 ↔ ‖z‖ < 1 := by
  rw [← sub_neg, sqDist_chart, div_lt_iff₀ (by positivity), zero_mul, sub_neg,
    sq_lt_one_iff₀ (norm_nonneg z)]

/-- The points of the closed unit disc are those near the centre. -/
theorem sqDist_chart_le_iff {z : ℂ} : sqDist (chart z) ≤ 1 / 64 ↔ ‖z‖ ≤ 1 := by
  rw [← sub_nonpos, sqDist_chart, div_le_iff₀ (by positivity), zero_mul, sub_nonpos,
    sq_le_one_iff₀ (norm_nonneg z)]

/-- The image of a set of points of the plane, given by a condition on the images. -/
theorem image_chart {S : Set ℂ} {T : Set Ann} (hT : ∀ p ∈ T, sqDist p ≤ 1 / 64)
    (h : ∀ z, chart z ∈ T ↔ z ∈ S) : chart '' S = T := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (h z).2 hz
  · intro hp
    obtain ⟨z, rfl⟩ := range_chart.superset ((hT p hp).trans_lt (by norm_num))
    exact ⟨z, (h z).1 hp, rfl⟩

/-- The open unit disc in the chart. -/
theorem image_ball : chart '' ball 0 1 = {p | sqDist p < 1 / 64} :=
  image_chart (fun _ hp => le_of_lt hp) fun _ => sqDist_chart_lt_iff.trans mem_ball_zero_iff.symm

/-- The closed unit disc in the chart. -/
theorem image_closedBall : chart '' closedBall 0 1 = {p | sqDist p ≤ 1 / 64} :=
  image_chart (fun _ hp => hp) fun _ => sqDist_chart_le_iff.trans mem_closedBall_zero_iff.symm

/-- The unit circle in the chart. -/
theorem image_sphere : chart '' sphere 0 1 = {p | sqDist p = 1 / 64} := by
  refine image_chart (fun _ hp => le_of_eq hp) fun z => ?_
  rw [mem_sphere_zero_iff_norm]
  exact (le_antisymm_iff.trans (and_congr sqDist_chart_le_iff
    (not_lt.symm.trans (sqDist_chart_lt_iff.not.trans not_lt)))).trans le_antisymm_iff.symm

/-- The diameter in the chart. -/
theorem image_diameter :
    chart '' ((↑) '' Icc (-1 : ℝ) 1) = {p | sqDist p ≤ 1 / 64 ∧ offset p = 0} := by
  refine image_chart (fun _ hp => hp.1) fun z => ?_
  have h : 0 < (√(1 + ‖z‖ ^ 2))⁻¹ := by positivity
  refine (and_congr sqDist_chart_le_iff (?_ : _ ↔ z.im = 0)).trans ?_
  · rw [offset_chart, mul_eq_zero_iff_left radius_pos.ne', mul_eq_zero_iff_left h.ne']
  · constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨z.re, abs_le.1 ((Complex.abs_re_le_norm z).trans h₁), ?_⟩
      exact Complex.ext rfl h₂.symm
    · rintro ⟨s, hs, rfl⟩
      exact ⟨(Complex.norm_real s).trans_le (abs_le.2 hs), Complex.ofReal_im s⟩

/-- The heights of the points in the chart. -/
theorem abs_height_le {p : Ann} (hp : sqDist p ≤ 1 / 64) : |(p.2 : ℝ) - 1 / 4| ≤ 1 / 8 := by
  refine abs_le_of_sq_le_sq ?_ (by norm_num)
  rw [sqDist] at hp
  linarith [sq_nonneg (offset p)]

attribute [local instance] ArcGraph.cwComplex

/-- The chart is an edge chart of the cross, around a part of the lower leg. -/
theorem isEdgeChart_chart : crossSkeleton.IsEdgeChart chart := by
  refine ⟨isOpenEmbedding_chart, ?_, ⟨(cross.toEdge .lower true).1, ?_⟩, ?_⟩
  · refine disjoint_left.2 fun p hp hp' => ?_
    have hp : offset p ^ 2 + ((p.2 : ℝ) - 1 / 4) ^ 2 < 1 / 32 := range_chart.subset hp
    rcases mem_boundary_iff.1 hp' with h | h <;> rw [h] at hp <;> linarith [sq_nonneg (offset p)]
  · refine image_diameter.subset.trans ?_
    rintro p ⟨h₁, h₂⟩
    have h := abs_le.1 (abs_height_le h₁)
    refine (cross.openCell_eq _).superset ⟨4 * p.2 - 1, ⟨by linarith, by linarith⟩, ?_⟩
    refine Eq.trans ?_ (point_offset p)
    rw [h₂, add_zero]
    exact congrArg (point _) (by ring)
  · refine (congrArg (cross.carrier ∩ ·) image_closedBall).trans (Eq.trans ?_ image_diameter.symm)
    ext p
    refine and_comm.trans (and_congr_right fun hp => mem_cross_iff.trans ?_)
    have h := abs_le.1 (abs_height_le hp)
    rw [angle_eq_half_iff, or_iff_left]
    intro h'
    linarith

/-! ### The graph with a biangle -/

/-- The vertices of the cross with a biangle: those of the cross and the two ends of the biangle. -/
inductive Vertex
  | bottom
  | low
  | high
  | middle
  | top
  deriving DecidableEq

/-- There are five vertices. -/
instance : Fintype Vertex :=
  ⟨{.bottom, .low, .high, .middle, .top}, by rintro (_ | _ | _ | _ | _) <;> simp⟩

/-- The edges of the cross with a biangle: the lower half of the segment consists of the foot, the
two sides of the biangle and the neck. -/
inductive Edge
  | foot
  | left
  | right
  | neck
  | upper
  | around
  deriving DecidableEq

/-- There are six edges. -/
instance : Fintype Edge :=
  ⟨{.foot, .left, .right, .neck, .upper, .around}, by rintro (_ | _ | _ | _ | _ | _) <;> simp⟩

/-- The points of the vertices. -/
def vertexPoint : Vertex → Ann
  | .bottom => point (1 / 2) 0
  | .low => point (1 / 2) (1 / 8)
  | .high => point (1 / 2) (3 / 8)
  | .middle => point (1 / 2) (1 / 2)
  | .top => point (1 / 2) 1

/-- The edges as arcs. -/
def edgeArc : Edge → ℝ → Ann
  | .foot, s => point (1 / 2) ((1 + s) / 16)
  | .left, s => point (1 / 2 + -√(1 - s ^ 2) / 8) (1 / 4 + s / 8)
  | .right, s => point (1 / 2 + √(1 - s ^ 2) / 8) (1 / 4 + s / 8)
  | .neck, s => point (1 / 2) ((7 + s) / 16)
  | .upper, s => point (1 / 2) ((3 + s) / 4)
  | .around, s => point (1 + s / 2) (1 / 2)

/-- The vertex where a directed edge starts. -/
def start : Edge × Bool → Vertex
  | (.foot, true) => .bottom
  | (.foot, false) => .low
  | (.left, true) => .low
  | (.left, false) => .high
  | (.right, true) => .low
  | (.right, false) => .high
  | (.neck, true) => .high
  | (.upper, false) => .top
  | _ => .middle

/-- The parameter of a point of an edge. -/
def param : Edge → Ann → ℝ
  | .foot, p => 16 * p.2 - 1
  | .left, p => 8 * p.2 - 2
  | .right, p => 8 * p.2 - 2
  | .neck, p => 16 * p.2 - 7
  | .upper, p => 4 * p.2 - 3
  | .around, p => 2 * (angle p - 1)

/-- The vertex or the edge to which a point with given signed distance to the segment and given
height belongs. -/
def labelOf (v t : ℝ) : Vertex ⊕ Edge :=
  if t = 1 / 2 then if v = 0 then .inl .middle else .inr .around
  else if 0 < v then .inr .right
  else if v < 0 then .inr .left
  else if t = 0 then .inl .bottom
  else if t < 1 / 8 then .inr .foot
  else if t = 1 / 8 then .inl .low
  else if t = 3 / 8 then .inl .high
  else if t < 1 / 2 then .inr .neck
  else if t < 1 then .inr .upper
  else .inl .top

/-- The signed distance of a point of the segment. -/
theorem offset_half (t : ℝ) : offset (point (1 / 2) t) = 0 := by
  rw [← offset_point (v := 0) (by norm_num) t, add_zero]

/-- The sides of the biangle are near the segment. -/
theorem sqrt_mem {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) : 0 < √(1 - s ^ 2) ∧ √(1 - s ^ 2) ≤ 1 := by
  refine ⟨Real.sqrt_pos.2 (sub_pos.2 ?_), Real.sqrt_le_one.2 (by linarith [sq_nonneg s])⟩
  exact (sq_lt_one_iff_abs_lt_one s).2 (abs_lt.2 hs)

/-- The segment of angle `1 / 2` with a biangle, and the circle of height `1 / 2`. -/
def biangle : ArcGraph Ann Vertex Edge where
  vertex := vertexPoint
  arc := edgeArc
  start := start
  label p := labelOf (offset p) p.2
  param := param
  continuous_arc e := by cases e <;> unfold edgeArc <;> fun_prop
  continuousOn_param e := by
    cases e
    iterate 5 exact Continuous.continuousOn (by unfold param; fun_prop)
    refine continuousOn_const.mul ((continuousOn_angle.mono ?_).sub continuousOn_const)
    rintro _ ⟨s, hs, rfl⟩
    change angle (point (1 + s / 2) (1 / 2)) ≠ 1 / 2
    rw [angle_point ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    linarith [hs.1]
  arc_neg_one e := by
    cases e <;> simp only [edgeArc, start, vertexPoint] <;> norm_num
  arc_one e := by
    cases e <;> simp only [edgeArc, start, vertexPoint]
    iterate 5 norm_num
    exact (congrArg (point · _) (by norm_num)).trans (point_add_one _ _)
  label_vertex v := by
    cases v <;> unfold vertexPoint <;> dsimp only <;>
      rw [offset_half, snd_point _ (by norm_num)] <;> norm_num [labelOf]
  label_arc e s hs := by
    obtain ⟨h₀, h₁⟩ := hs
    obtain ⟨h₂, h₃⟩ := sqrt_mem ⟨h₀, h₁⟩
    cases e <;> unfold edgeArc <;> dsimp only
    · rw [offset_half, snd_point _ ⟨by linarith, by linarith⟩, labelOf, if_neg (by linarith),
        if_neg (lt_irrefl _), if_neg (lt_irrefl _), if_neg (by linarith), if_pos (by linarith)]
    · rw [offset_point ⟨by linarith, by linarith⟩, snd_point _ ⟨by linarith, by linarith⟩, labelOf,
        if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
    · rw [offset_point ⟨by linarith, by linarith⟩, snd_point _ ⟨by linarith, by linarith⟩, labelOf,
        if_neg (by linarith), if_pos (by linarith)]
    · rw [offset_half, snd_point _ ⟨by linarith, by linarith⟩, labelOf, if_neg (by linarith),
        if_neg (lt_irrefl _), if_neg (lt_irrefl _), if_neg (by linarith), if_neg (by linarith),
        if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
    · rw [offset_half, snd_point _ ⟨by linarith, by linarith⟩, labelOf, if_neg (by linarith),
        if_neg (lt_irrefl _), if_neg (lt_irrefl _), if_neg (by linarith), if_neg (by linarith),
        if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]
    · rw [snd_point _ (by norm_num), labelOf, if_pos rfl, if_neg]
      rw [← angle_eq_half_iff, angle_point ⟨by linarith, by linarith⟩]
      linarith
  param_arc e s hs := by
    obtain ⟨h₀, h₁⟩ := hs
    cases e <;> simp only [edgeArc, param]
    iterate 5
      rw [snd_point _ ⟨by linarith, by linarith⟩]
      ring
    rw [angle_point ⟨by linarith, by linarith⟩]
    ring

/-- The distance of the sides of the biangle to the segment, at a given height; zero above and below
the biangle. -/
def width (t : ℝ) : ℝ := √(1 / 64 - (t - 1 / 4) ^ 2)

/-- The width of the biangle in terms of the parameter of its sides. -/
theorem width_eq (s : ℝ) : width (1 / 4 + s / 8) = √(1 - s ^ 2) / 8 := by
  rw [width, show (1 : ℝ) / 64 - (1 / 4 + s / 8 - 1 / 4) ^ 2 = (1 - s ^ 2) / 8 ^ 2 by ring,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]

/-- The width is zero above and below the biangle. -/
theorem width_eq_zero {t : ℝ} (ht : t ≤ 1 / 8 ∨ 3 / 8 ≤ t) : width t = 0 := by
  refine Real.sqrt_eq_zero_of_nonpos ?_
  rcases ht with ht | ht <;> nlinarith

/-- The width is small. -/
theorem width_le (t : ℝ) : width t ≤ 1 / 8 := by
  refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  linarith [sq_nonneg (t - 1 / 4)]

/-- The width is continuous. -/
theorem continuous_width : Continuous width := by
  unfold width
  fun_prop

/-- The points of the segment above and below the biangle. -/
theorem abs_offset_half {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (ht : t ≤ 1 / 8 ∨ 3 / 8 ≤ t) :
    |offset (point (1 / 2) t)| = width (point (1 / 2) t).2 := by
  rw [offset_half, snd_point _ ⟨h₀, h₁⟩, width_eq_zero ht, abs_zero]

/-- The graph with a biangle in terms of the distance to the segment. -/
theorem mem_biangle_iff {p : Ann} :
    p ∈ biangle.carrier ↔ (p.2 : ℝ) = 1 / 2 ∨ |offset p| = width p.2 := by
  constructor
  · rintro (⟨v, rfl⟩ | h)
    · cases v <;> exact .inr (abs_offset_half (by norm_num) (by norm_num) (by norm_num))
    · obtain ⟨e, s, ⟨h₀, h₁⟩, rfl⟩ := mem_iUnion.1 h
      obtain ⟨h₂, h₃⟩ := sqrt_mem ⟨h₀, h₁⟩
      cases e
      · exact .inr (abs_offset_half (by linarith) (by linarith) (.inl (by linarith)))
      · refine .inr ?_
        change |offset (point _ _)| = width (point _ _).2
        rw [offset_point ⟨by linarith, by linarith⟩, snd_point _ ⟨by linarith, by linarith⟩,
          width_eq, neg_div, abs_neg, abs_of_pos (by linarith)]
      · refine .inr ?_
        change |offset (point _ _)| = width (point _ _).2
        rw [offset_point ⟨by linarith, by linarith⟩, snd_point _ ⟨by linarith, by linarith⟩,
          width_eq, abs_of_pos (by linarith)]
      · exact .inr (abs_offset_half (by linarith) (by linarith) (.inr (by linarith)))
      · exact .inr (abs_offset_half (by linarith) (by linarith) (.inr (by linarith)))
      · exact .inl (snd_point _ (by norm_num))
  · have hv (v : Vertex) (h : vertexPoint v = p) : p ∈ biangle.carrier := .inl ⟨v, h⟩
    have he (e : Edge) (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 1) (h : edgeArc e s = p) :
        p ∈ biangle.carrier := .inr (mem_iUnion.2 ⟨e, s, hs, h⟩)
    have hp := point_offset p
    have hp' := point_angle p
    obtain ⟨ht₀, ht₁⟩ := p.2.2
    generalize (p.2 : ℝ) = t at *
    rintro (rfl | h)
    · obtain ⟨h₀, h₁⟩ := angle_mem p
      rcases h₀.eq_or_lt with h | h
      · exact hv .middle ((congrArg (point · _) h).trans hp')
      · refine he .around (2 * (angle p - 1)) ⟨by linarith, by linarith⟩ (Eq.trans ?_ hp')
        exact congrArg (point · _) (by ring)
    by_cases ht : 1 / 8 < t ∧ t < 3 / 8
    · have hs : t = 1 / 4 + (8 * t - 2) / 8 := by ring
      have hs' : 8 * t - 2 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
      rw [hs, width_eq] at h
      rw [hs] at hp
      rcases eq_or_eq_neg_of_abs_eq h with h | h
      · exact he .right _ hs' (by rwa [h] at hp)
      · exact he .left _ hs' (by rwa [h, ← neg_div] at hp)
    · rw [not_and_or, not_lt, not_lt] at ht
      rw [width_eq_zero ht, abs_eq_zero] at h
      rw [h, add_zero] at hp
      rcases ht₀.eq_or_lt with rfl | ht₀
      · exact hv .bottom hp
      rcases ht₁.eq_or_lt with rfl | ht₁
      · exact hv .top hp
      rcases ht with ht | ht <;> rcases ht.eq_or_lt with rfl | ht
      · exact hv .low hp
      · exact he .foot (16 * t - 1) ⟨by linarith, by linarith⟩
          ((congrArg (point _) (by ring)).trans hp)
      · exact hv .high hp
      rcases lt_trichotomy t (1 / 2) with h | rfl | h
      · exact he .neck (16 * t - 7) ⟨by linarith, by linarith⟩
          ((congrArg (point _) (by ring)).trans hp)
      · exact hv .middle hp
      · exact he .upper (4 * t - 3) ⟨by linarith, by linarith⟩
          ((congrArg (point _) (by ring)).trans hp)

/-- The interior of the biangle. -/
def inside : Set Ann := {p | sqDist p < 1 / 64}

/-- The interior of the biangle in terms of the distance to the segment. -/
theorem mem_inside_iff {p : Ann} : p ∈ inside ↔ |offset p| < width p.2 := by
  change sqDist p < 1 / 64 ↔ _
  rw [width, Real.lt_sqrt (abs_nonneg _), sq_abs, sqDist, lt_sub_iff_add_lt]

/-- The interior of the biangle is open. -/
theorem isOpen_inside : IsOpen inside := isOpen_sqDist_lt (by norm_num)

/-- The interior of the biangle is a disc. -/
def insideHomeo : inside ≃ₜ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  (Homeomorph.setCongr image_ball.symm).trans
    ((isOpenEmbedding_chart.isEmbedding.homeomorphImage (ball 0 1)).symm.trans
      (Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by
        simp only [mem_ball_zero_iff, LinearIsometryEquiv.coe_toHomeomorph,
          LinearIsometryEquiv.norm_map]))

/-- The width is not negative. -/
theorem width_nonneg (t : ℝ) : 0 ≤ width t := Real.sqrt_nonneg _

/-- The rest of the annulus consists of two half-open discs and the interior of the biangle. -/
theorem compl_biangle : biangle.carrierᶜ = region width false ∪ region 0 true ∪ inside := by
  ext p
  have h₁ (h : (3 / 8 : ℝ) ≤ p.2) : width p.2 = 0 := width_eq_zero (.inr h)
  have h₂ := abs_nonneg (offset p)
  rw [mem_compl_iff, mem_biangle_iff, mem_union, mem_union, mem_region_iff width_nonneg,
    mem_region_iff (w := 0) fun _ => le_rfl, mem_inside_iff, fs_false, fs_true, Pi.zero_apply,
    not_or]
  constructor
  · rintro ⟨h, h'⟩
    rcases lt_or_gt_of_ne h' with h' | h'
    · exact .inr h'
    rcases lt_or_gt_of_ne h with h | h
    · exact .inl (.inl ⟨h, h'⟩)
    · exact .inl (.inr ⟨by linarith, (width_nonneg _).trans_lt h'⟩)
  · rintro ((⟨h, h'⟩ | ⟨h, h'⟩) | h)
    · exact ⟨h.ne, h'.ne'⟩
    · exact ⟨by linarith, h₁ (by linarith) ▸ h'.ne'⟩
    · refine ⟨fun h' => ?_, h.ne⟩
      rw [h₁ (by linarith)] at h
      linarith

/-- The interior of the biangle does not meet the half-open discs. -/
theorem disjoint_inside : Disjoint (region width false ∪ region 0 true) inside := by
  refine disjoint_left.2 fun p hp hp' => ?_
  rw [mem_inside_iff] at hp'
  rcases hp with hp | hp
  · rw [mem_region_iff width_nonneg, fs_false] at hp
    linarith [hp.2]
  · have h := hp.1
    rw [fs_true] at h
    rw [width_eq_zero (.inr (by linarith))] at hp'
    linarith [abs_nonneg (offset p)]

/-- The valency of a vertex. -/
theorem valency_biangle (v : Vertex) :
    valency (biangle.toVertex v) = Fintype.card {ε : Edge × Bool // start ε = v} :=
  (biangle.valency_toVertex v).trans ENat.card_eq_coe_fintype_card

/-- The cross with a biangle in its lower leg, as a skeleton of the annulus. -/
def biangleSkeleton : oddRowAnnulus.Skeleton where
  carrier := biangle.carrier
  cwComplex := biangle.cwComplex
  isGraph := biangle.isGraph
  finite := biangle.finite
  valency_ne_zero v := by
    refine ne_of_eq_of_ne (valency_biangle v) ?_
    cases v <;> decide
  component p hp := by
    have h₁ := isOpen_region continuous_width width_nonneg false
    have h₂ := isOpen_region continuous_zero (fun _ => le_rfl) true
    have h₃ := disjoint_region width 0 false
    obtain ⟨h₄, h₅⟩ := disjoint_union_left.1 disjoint_inside
    rcases compl_biangle.subset hp with (hp | hp) | hp
    · obtain ⟨h, hh⟩ := exists_homeo continuous_width width_nonneg
        (fun t => (width_le t).trans_lt (by norm_num)) false
        (compl_biangle.trans (union_assoc _ _ _)) (h₂.union isOpen_inside)
        (disjoint_union_right.2 ⟨h₃, h₄⟩) hp
      exact .inr ⟨h, fun q => mem_boundary_iff.trans (hh q)⟩
    · obtain ⟨h, hh⟩ := exists_homeo continuous_zero (fun _ => le_rfl) (fun _ => one_half_pos) true
        (compl_biangle.trans ((congrArg (· ∪ inside) (union_comm _ _)).trans (union_assoc _ _ _)))
        (h₁.union isOpen_inside) (disjoint_union_right.2 ⟨h₃.symm, h₅⟩) hp
      exact .inr ⟨h, fun q => mem_boundary_iff.trans (hh q)⟩
    · have hc : IsPreconnected inside := by
        rw [inside, ← image_ball]
        exact (convex_ball (0 : ℂ) 1).isPreconnected.image _
          isOpenEmbedding_chart.continuous.continuousOn
      have he := connectedComponentIn_eq (compl_biangle.trans (union_comm _ _)) isOpen_inside
        (h₁.union h₂) disjoint_inside.symm hc hp
      refine .inl ⟨disjoint_left.2 fun q hq hq' => ?_, ⟨(Homeomorph.setCongr he).trans insideHomeo⟩⟩
      have h := abs_le.1 (abs_height_le (le_of_lt (he.subset hq)))
      rcases mem_boundary_iff.1 hq' with h' | h' <;> linarith
  boundary_vertex p hp hp' := by
    have hp₁ := mem_biangle_iff.1 hp
    have hp₂ := point_offset p
    rcases mem_boundary_iff.1 hp' with h | h
    · rw [h, width_eq_zero (by norm_num), abs_eq_zero] at hp₁
      rw [h, hp₁.resolve_left (by norm_num), add_zero] at hp₂
      exact ⟨biangle.toVertex .bottom, hp₂, valency_biangle .bottom⟩
    · rw [h, width_eq_zero (by norm_num), abs_eq_zero] at hp₁
      rw [h, hp₁.resolve_left (by norm_num), add_zero] at hp₂
      exact ⟨biangle.toVertex .top, hp₂, valency_biangle .top⟩
  disjoint_basepoints := by
    refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨h, h'⟩ := angle_eq_one hp'
    have h₁ := offset_mem p
    have h₂ : offset p = -(1 / 2) := by
      rcases angle_eq p with ⟨h₃, -⟩ | ⟨h₃, -⟩ <;> linarith [h₁.2]
    rcases mem_biangle_iff.1 hp with h₃ | h₃
    · rcases mem_boundary_iff.1 h' with h' | h' <;> linarith
    · rw [h₂, abs_neg, abs_of_pos one_half_pos] at h₃
      linarith [width_le p.2]

/-- The biangle replaces a part of the lower leg. -/
theorem carrier_biangle :
    biangle.carrier = cross.carrier \ chart '' ball 0 1 ∪ chart '' sphere 0 1 := by
  rw [image_ball, image_sphere]
  ext p
  have h₀ : sqDist p < 1 / 64 ↔ |offset p| < width p.2 := mem_inside_iff
  have h₁ := abs_nonneg (offset p)
  rw [mem_biangle_iff, mem_union, mem_sdiff, mem_cross_iff, angle_eq_half_iff]
  constructor
  · rintro (h | h)
    · refine .inl ⟨.inr h, fun h' => ?_⟩
      have h' := h₀.1 h'
      rw [h, width_eq_zero (by norm_num)] at h'
      linarith
    · by_cases hw : offset p = 0
      · exact .inl ⟨.inl hw, fun h' => (h₀.1 h').ne h⟩
      · have h₂ := Real.sqrt_pos.1 (h ▸ abs_pos.2 hw)
        refine .inr ?_
        change offset p ^ 2 + ((p.2 : ℝ) - 1 / 4) ^ 2 = 1 / 64
        rw [← sq_abs, h, width, Real.sq_sqrt h₂.le, sub_add_cancel]
  · rintro (⟨h | h, h'⟩ | h)
    · refine .inr (le_antisymm ?_ (not_lt.1 (h₀.not.1 h')))
      rw [h, abs_zero]
      exact width_nonneg _
    · exact .inl h
    · have h : offset p ^ 2 + ((p.2 : ℝ) - 1 / 4) ^ 2 = 1 / 64 := h
      exact .inr (by rw [width, ← eq_sub_iff_add_eq.2 h, Real.sqrt_sq_eq_abs])

/-- The biangle has two new vertices. -/
theorem range_vertexPoint : range vertexPoint =
    insert (chart 1) (insert (chart (-1)) (range AnnulusSkeleton.vertexPoint)) := by
  have h₁ : chart 1 = vertexPoint .high := by
    rw [← Complex.ofReal_one, chart_ofReal abs_one]
    exact congrArg (point _) (by norm_num)
  have h₂ : chart (-1) = vertexPoint .low := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_neg, chart_ofReal (by simp)]
    exact congrArg (point _) (by norm_num)
  rw [h₁, h₂]
  ext p
  constructor
  · rintro ⟨_ | _ | _ | _ | _, rfl⟩
    · exact .inr (.inr ⟨.bottom, rfl⟩)
    · exact .inr (.inl rfl)
    · exact .inl rfl
    · exact .inr (.inr ⟨.middle, rfl⟩)
    · exact .inr (.inr ⟨.top, rfl⟩)
  · rintro (rfl | rfl | ⟨_ | _ | _, rfl⟩)
    · exact ⟨.high, rfl⟩
    · exact ⟨.low, rfl⟩
    · exact ⟨.bottom, rfl⟩
    · exact ⟨.middle, rfl⟩
    · exact ⟨.top, rfl⟩

/-- The biangular move on the lower leg of the cross. -/
theorem isBigonMove : crossSkeleton.IsBigonMove biangleSkeleton :=
  ⟨chart, isEdgeChart_chart, carrier_biangle, biangle.vertices_eq.trans
    (range_vertexPoint.trans (congrArg (insert (chart 1) <| insert (chart (-1)) ·)
      cross.vertices_eq.symm))⟩

end ComplementaryLemmas.AnnulusBiangle
