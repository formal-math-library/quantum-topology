/-
The chart in space of the drawing of the pants.
-/
import Canon.Lemmas.CGP.Pants.Diagram
import Canon.Lemmas.CGP.Pants.PositiveMap

/-!
# The chart in space of the drawing of the pants

A neighbourhood of the drawing of the pants in the cube is mapped into the region of the pants
in space: the tubes around the two vertical ribbons onto the straight tubes, the tube of the
cap onto the tube around the middle segment, and a box around the coupon onto a box around the
square `[-1, 1] × {0} × [2, 3]`.

## Main definitions and results

* `CGP.Pants.nhd`: the neighbourhood of the drawing; `CGP.Pants.spaceChart`: the chart.
* `CGP.Pants.contDiffOn_spaceChart`, `CGP.Pants.injOn_spaceChart`,
  `CGP.Pants.preservesAt_spaceChart`: it is smooth, injective and orientation-preserving, and
  `CGP.Pants.spaceChart_mem`: its values are interior points of the region.
* `CGP.Pants.spaceChart_strand_zero`, `CGP.Pants.spaceChart_capArc`,
  `CGP.Pants.spaceChart_strand_two`, `CGP.Pants.spaceChart_plaque`: its values along the
  drawing, which are the points of the first axis and of the square.
-/

open scoped Manifold ContDiff Topology
open RibbonGraphB Set CategoryTheory MonoidalCategory QuantumGroup.UnrolledSl2

noncomputable section

namespace CGP.Pants

open CGP.UnitBall

/-! ### The four pieces of the chart -/

/-- The tube around the first strand in the cube. -/
def leftNhd : Set (ℝ × ℝ × ℝ) :=
  {p | ((p.1 - 1 / 8, p.2.1 - 1 / 2, p.2.2) : ℝ × ℝ × ℝ) ∈ lineDomain}

/-- The tube around the third strand in the cube. -/
def rightNhd : Set (ℝ × ℝ × ℝ) :=
  {p | ((p.1 - 7 / 8, p.2.1 - 1 / 2, p.2.2) : ℝ × ℝ × ℝ) ∈ lineDomain}

/-- A box around the coupon in the cube. -/
def couponNhd : Set (ℝ × ℝ × ℝ) :=
  {p | 5 / 16 < p.1 ∧ p.1 < 11 / 16 ∧ 1 / 4 < p.2.1 ∧ p.2.1 < 3 / 4 ∧ 9 / 16 < p.2.2 ∧
    p.2.2 < 15 / 16}

/-- The neighbourhood of the drawing of the pants in the cube: the tubes around the three
strands and the box around the coupon. -/
def nhd : Set (ℝ × ℝ × ℝ) :=
  leftNhd ∪ capNhd ∪ rightNhd ∪ couponNhd

/-- The affine chart of the box around the coupon: it carries the square of the coupon onto
the square `[-1, 1] × {0} × [2, 3]` of space. -/
def couponChart (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-1 + 8 * (p.1 - 3 / 8), p.2.1 - 1 / 2, 2 + 4 * (p.2.2 - 5 / 8))

open Classical in
/-- The chart of the drawing of the pants in space: the straight tubes around the segments
from `(-3, 0, 0)` to `(-4, 0, 0)` and from `(3, 0, 0)` to `(4, 0, 0)`, the tube around the
segment from `(1, 0, 0)` to `(-1, 0, 0)`, and the affine chart of the coupon. -/
def spaceChart (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if p ∈ leftNhd then lineTube (p.1 - 1 / 8, p.2.1 - 1 / 2, p.2.2)
  else if p ∈ rightNhd then lineTubeR (p.1 - 7 / 8, p.2.1 - 1 / 2, p.2.2)
  else if p ∈ capNhd then capChart p
  else couponChart p

/-- The tube around the first strand is open. -/
theorem isOpen_leftNhd : IsOpen leftNhd := by
  have hc : Continuous fun p : ℝ × ℝ × ℝ =>
      ((p.1 - 1 / 8, p.2.1 - 1 / 2, p.2.2) : ℝ × ℝ × ℝ) := by
    fun_prop
  exact isOpen_lineDomain.preimage hc

/-- The tube around the third strand is open. -/
theorem isOpen_rightNhd : IsOpen rightNhd := by
  have hc : Continuous fun p : ℝ × ℝ × ℝ =>
      ((p.1 - 7 / 8, p.2.1 - 1 / 2, p.2.2) : ℝ × ℝ × ℝ) := by
    fun_prop
  exact isOpen_lineDomain.preimage hc

/-- The box around the coupon is open. -/
theorem isOpen_couponNhd : IsOpen couponNhd := by
  have h1 : Continuous fun p : ℝ × ℝ × ℝ => p.1 := continuous_fst
  have h2 : Continuous fun p : ℝ × ℝ × ℝ => p.2.1 := continuous_fst.comp continuous_snd
  have h3 : Continuous fun p : ℝ × ℝ × ℝ => p.2.2 := continuous_snd.comp continuous_snd
  exact (isOpen_lt continuous_const h1).inter ((isOpen_lt h1 continuous_const).inter
    ((isOpen_lt continuous_const h2).inter ((isOpen_lt h2 continuous_const).inter
      ((isOpen_lt continuous_const h3).inter (isOpen_lt h3 continuous_const)))))

/-- The neighbourhood of the drawing is open. -/
theorem isOpen_nhd : IsOpen nhd :=
  ((isOpen_leftNhd.union isOpen_capNhd).union isOpen_rightNhd).union isOpen_couponNhd

/-- The four pieces of the neighbourhood are open. -/
theorem isOpen_pieces :
    IsOpen leftNhd ∧ IsOpen rightNhd ∧ IsOpen capNhd ∧ IsOpen couponNhd :=
  ⟨isOpen_leftNhd, isOpen_rightNhd, isOpen_capNhd, isOpen_couponNhd⟩

/-- On the tube around the first strand the chart is the left straight tube. -/
theorem spaceChart_of_mem_leftNhd {p : ℝ × ℝ × ℝ} (hp : p ∈ leftNhd) :
    spaceChart p = lineTube (p.1 - 1 / 8, p.2.1 - 1 / 2, p.2.2) := by
  rw [spaceChart, if_pos hp]

/-- The tube around the first strand lies over the first coordinates between `1/16` and
`3/16`. -/
theorem fst_bounds_of_mem_leftNhd {p : ℝ × ℝ × ℝ} (hp : p ∈ leftNhd) :
    1 / 16 < p.1 ∧ p.1 < 3 / 16 := by
  have h1 : (p.1 - 1 / 8) ^ 2 + (p.2.1 - 1 / 2) ^ 2 < (1 / 16) ^ 2 := hp.1
  have h2 : (p.1 - 1 / 8) ^ 2 < (1 / 16 : ℝ) ^ 2 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) h1
  obtain ⟨h3, h4⟩ := abs_lt_of_sq_lt_sq' h2 (by norm_num)
  constructor <;> linarith

/-- The tube around the third strand lies over the first coordinates between `13/16` and
`15/16`. -/
theorem fst_bounds_of_mem_rightNhd {p : ℝ × ℝ × ℝ} (hp : p ∈ rightNhd) :
    13 / 16 < p.1 ∧ p.1 < 15 / 16 := by
  have h1 : (p.1 - 7 / 8) ^ 2 + (p.2.1 - 1 / 2) ^ 2 < (1 / 16) ^ 2 := hp.1
  have h2 : (p.1 - 7 / 8) ^ 2 < (1 / 16 : ℝ) ^ 2 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) h1
  obtain ⟨h3, h4⟩ := abs_lt_of_sq_lt_sq' h2 (by norm_num)
  constructor <;> linarith

/-- On the tube around the third strand the chart is the right straight tube. -/
theorem spaceChart_of_mem_rightNhd {p : ℝ × ℝ × ℝ} (hp : p ∈ rightNhd) :
    spaceChart p = lineTubeR (p.1 - 7 / 8, p.2.1 - 1 / 2, p.2.2) := by
  have hl : p ∉ leftNhd := fun h => by
    linarith [(fst_bounds_of_mem_leftNhd h).2, (fst_bounds_of_mem_rightNhd hp).1]
  rw [spaceChart, if_neg hl, if_pos hp]

/-- On the tube of the cap the chart is the chart of the cap. -/
theorem spaceChart_of_mem_capNhd {p : ℝ × ℝ × ℝ} (hp : p ∈ capNhd) :
    spaceChart p = capChart p := by
  obtain ⟨h1, h2, -⟩ := capNhd_subset hp
  have hl : p ∉ leftNhd := fun h => by linarith [(fst_bounds_of_mem_leftNhd h).2]
  have hr : p ∉ rightNhd := fun h => by linarith [(fst_bounds_of_mem_rightNhd h).1]
  rw [spaceChart, if_neg hl, if_neg hr, if_pos hp]

/-- On the box around the coupon the chart is the affine chart of the coupon. -/
theorem spaceChart_of_mem_couponNhd {p : ℝ × ℝ × ℝ} (hp : p ∈ couponNhd) :
    spaceChart p = couponChart p := by
  obtain ⟨h1, h2, -, -, h5, -⟩ := hp
  have hl : p ∉ leftNhd := fun h => by linarith [(fst_bounds_of_mem_leftNhd h).2]
  have hr : p ∉ rightNhd := fun h => by linarith [(fst_bounds_of_mem_rightNhd h).1]
  have hc : p ∉ capNhd := fun h => by linarith [(capNhd_subset h).2.2.2.2.2]
  rw [spaceChart, if_neg hl, if_neg hr, if_neg hc]

/-- A map of space which agrees on an open set with a map smooth on this set is smooth at the
points of the set. -/
theorem contDiffAt_of_eqOn_of_isOpen {f g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (h : EqOn f g U) {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    ContDiffAt ℝ ∞ f p :=
  (hg.contDiffAt (hU.mem_nhds hp)).congr_of_eventuallyEq (h.eventuallyEq_of_mem (hU.mem_nhds hp))

/-- The affine chart of the coupon is smooth. -/
theorem contDiff_couponChart : ContDiff ℝ ∞ couponChart := by
  unfold couponChart
  fun_prop

/-- The chart of the drawing is smooth. -/
theorem contDiffOn_spaceChart : ContDiffOn ℝ ∞ spaceChart nhd := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  rcases hp with ((hp | hp) | hp) | hp
  · have hc : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ =>
        ((x.1 - 1 / 8, x.2.1 - 1 / 2, x.2.2) : ℝ × ℝ × ℝ) := by
      fun_prop
    have h1 : ContDiffOn ℝ ∞
        (fun x : ℝ × ℝ × ℝ => lineTube (x.1 - 1 / 8, x.2.1 - 1 / 2, x.2.2)) leftNhd :=
      contDiffOn_lineTube.comp hc.contDiffOn fun x hx => hx
    exact contDiffAt_of_eqOn_of_isOpen isOpen_leftNhd h1
      (fun x hx => spaceChart_of_mem_leftNhd hx) hp
  · exact contDiffAt_of_eqOn_of_isOpen isOpen_capNhd contDiffOn_capChart
      (fun x hx => spaceChart_of_mem_capNhd hx) hp
  · have hc : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ =>
        ((x.1 - 7 / 8, x.2.1 - 1 / 2, x.2.2) : ℝ × ℝ × ℝ) := by
      fun_prop
    have h1 : ContDiffOn ℝ ∞
        (fun x : ℝ × ℝ × ℝ => lineTubeR (x.1 - 7 / 8, x.2.1 - 1 / 2, x.2.2)) rightNhd :=
      contDiffOn_lineTubeR.comp hc.contDiffOn fun x hx => hx
    exact contDiffAt_of_eqOn_of_isOpen isOpen_rightNhd h1
      (fun x hx => spaceChart_of_mem_rightNhd hx) hp
  · exact contDiffAt_of_eqOn_of_isOpen isOpen_couponNhd contDiff_couponChart.contDiffOn
      (fun x hx => spaceChart_of_mem_couponNhd hx) hp

/-- The second coordinate of a point of the middle tube is less than `1` in absolute value. -/
theorem abs_segTube_snd_fst_lt {u : ℝ × ℝ × ℝ} (hu : u ∈ tubeDomain) :
    |(segTube u).2.1| < 1 := by
  have hb := ballScale_pos u.1
  have hb1 := ballScale_lt_one hu.1
  have h1 : u.2.1 ^ 2 < (1 / 8 : ℝ) ^ 2 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) hu.2
  obtain ⟨h3, h4⟩ := abs_lt_of_sq_lt_sq' h1 (by norm_num)
  show |(2 - ballScale u.1) * u.2.1 / 2| < 1
  rw [abs_lt]
  constructor <;> nlinarith

/-- The chart of the drawing carries the tube around the first strand into the left part of
the pants, and the tube around the third strand into the right part. -/
theorem spaceChart_mem_of_mem_leftNhd_or_rightNhd {p : ℝ × ℝ × ℝ} :
    (p ∈ leftNhd → (spaceChart p).1 ^ 2 + (spaceChart p).2.1 ^ 2 + (spaceChart p).2.2 ^ 2 <
        4 ^ 2 ∧ 1 < ((spaceChart p).1 + 2) ^ 2 + (spaceChart p).2.1 ^ 2 + (spaceChart p).2.2 ^ 2 ∧
        (spaceChart p).1 < -2) ∧
      (p ∈ rightNhd → (spaceChart p).1 ^ 2 + (spaceChart p).2.1 ^ 2 + (spaceChart p).2.2 ^ 2 <
        4 ^ 2 ∧ 1 < ((spaceChart p).1 - 2) ^ 2 + (spaceChart p).2.1 ^ 2 + (spaceChart p).2.2 ^ 2 ∧
        2 < (spaceChart p).1) := by
  constructor
  · intro hp
    rw [spaceChart_of_mem_leftNhd hp]
    exact lineTube_mem hp
  · intro hp
    rw [spaceChart_of_mem_rightNhd hp]
    exact lineTubeR_mem hp

/-- The chart of the drawing carries the tube of the cap into the middle part of the pants,
near the first axis. -/
theorem spaceChart_mem_of_mem_capNhd {p : ℝ × ℝ × ℝ} (hp : p ∈ capNhd) :
    1 < ((spaceChart p).1 + 2) ^ 2 + (spaceChart p).2.1 ^ 2 + (spaceChart p).2.2 ^ 2 ∧
      1 < ((spaceChart p).1 - 2) ^ 2 + (spaceChart p).2.1 ^ 2 + (spaceChart p).2.2 ^ 2 ∧
      |(spaceChart p).1| < 3 / 2 ∧ |(spaceChart p).2.1| < 1 ∧ |(spaceChart p).2.2| < 1 := by
  rw [spaceChart_of_mem_capNhd hp]
  obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hp
  rw [capChart_capMap_cubeTube hu]
  obtain ⟨h1, h2, h3, h4⟩ := segTube_mem hu
  exact ⟨h1, h2, h3, abs_segTube_snd_fst_lt hu, h4⟩

/-- The chart of the drawing carries the box around the coupon into a box above the first
axis. -/
theorem spaceChart_mem_of_mem_couponNhd {p : ℝ × ℝ × ℝ} (hp : p ∈ couponNhd) :
    -(3 / 2) < (spaceChart p).1 ∧ (spaceChart p).1 < 3 / 2 ∧ -(1 / 4) < (spaceChart p).2.1 ∧
      (spaceChart p).2.1 < 1 / 4 ∧ 7 / 4 < (spaceChart p).2.2 ∧ (spaceChart p).2.2 < 13 / 4 := by
  rw [spaceChart_of_mem_couponNhd hp]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [couponChart] <;> linarith

/-- The chart of the drawing takes its values in the interior of the region of the pants. -/
theorem spaceChart_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ nhd) :
    (spaceChart p).1 ^ 2 + (spaceChart p).2.1 ^ 2 + (spaceChart p).2.2 ^ 2 < 4 ^ 2 ∧
      1 < ((spaceChart p).1 + 2) ^ 2 + (spaceChart p).2.1 ^ 2 + (spaceChart p).2.2 ^ 2 ∧
      1 < ((spaceChart p).1 - 2) ^ 2 + (spaceChart p).2.1 ^ 2 + (spaceChart p).2.2 ^ 2 := by
  rcases hp with ((hp | hp) | hp) | hp
  · obtain ⟨h1, h2, h3⟩ := spaceChart_mem_of_mem_leftNhd_or_rightNhd.1 hp
    refine ⟨h1, h2, ?_⟩
    nlinarith [sq_nonneg (spaceChart p).2.1, sq_nonneg (spaceChart p).2.2]
  · obtain ⟨h1, h2, h3, h4, h5⟩ := spaceChart_mem_of_mem_capNhd hp
    obtain ⟨h3a, h3b⟩ := abs_lt.1 h3
    obtain ⟨h4a, h4b⟩ := abs_lt.1 h4
    obtain ⟨h5a, h5b⟩ := abs_lt.1 h5
    refine ⟨?_, h1, h2⟩
    nlinarith
  · obtain ⟨h1, h2, h3⟩ := spaceChart_mem_of_mem_leftNhd_or_rightNhd.2 hp
    refine ⟨h1, ?_, h2⟩
    nlinarith [sq_nonneg (spaceChart p).2.1, sq_nonneg (spaceChart p).2.2]
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := spaceChart_mem_of_mem_couponNhd hp
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg ((spaceChart p).1 + 2),
      sq_nonneg ((spaceChart p).1 - 2), sq_nonneg (spaceChart p).2.1]

/-- The chart of the drawing is injective. -/
theorem injOn_spaceChart : InjOn spaceChart nhd := by
  have hL : ∀ {x : ℝ × ℝ × ℝ}, x ∈ leftNhd → (spaceChart x).1 < -2 := fun hx =>
    (spaceChart_mem_of_mem_leftNhd_or_rightNhd.1 hx).2.2
  have hR : ∀ {x : ℝ × ℝ × ℝ}, x ∈ rightNhd → 2 < (spaceChart x).1 := fun hx =>
    (spaceChart_mem_of_mem_leftNhd_or_rightNhd.2 hx).2.2
  have hC : ∀ {x : ℝ × ℝ × ℝ}, x ∈ capNhd →
      -(3 / 2) < (spaceChart x).1 ∧ (spaceChart x).1 < 3 / 2 ∧ (spaceChart x).2.2 < 1 :=
    fun hx => by
      obtain ⟨-, -, h3, -, h5⟩ := spaceChart_mem_of_mem_capNhd hx
      exact ⟨(abs_lt.1 h3).1, (abs_lt.1 h3).2, (abs_lt.1 h5).2⟩
  have hK : ∀ {x : ℝ × ℝ × ℝ}, x ∈ couponNhd →
      -(3 / 2) < (spaceChart x).1 ∧ (spaceChart x).1 < 3 / 2 ∧ 7 / 4 < (spaceChart x).2.2 :=
    fun hx => by
      obtain ⟨h1, h2, -, -, h5, -⟩ := spaceChart_mem_of_mem_couponNhd hx
      exact ⟨h1, h2, h5⟩
  intro p hp q hq h
  rcases hp with ((hp | hp) | hp) | hp <;> rcases hq with ((hq | hq) | hq) | hq
  · rw [spaceChart_of_mem_leftNhd hp, spaceChart_of_mem_leftNhd hq] at h
    obtain ⟨e1, e2⟩ := Prod.mk.inj (injOn_lineTube hp hq h)
    obtain ⟨e2, e3⟩ := Prod.mk.inj e2
    exact Prod.ext (by linarith) (Prod.ext (by linarith) e3)
  · have a := hL hp
    rw [h] at a
    linarith [(hC hq).1]
  · have a := hL hp
    rw [h] at a
    linarith [hR hq]
  · have a := hL hp
    rw [h] at a
    linarith [(hK hq).1]
  · have a := hL hq
    rw [← h] at a
    linarith [(hC hp).1]
  · rw [spaceChart_of_mem_capNhd hp, spaceChart_of_mem_capNhd hq] at h
    exact injOn_capChart hp hq h
  · have a := hR hq
    rw [← h] at a
    linarith [(hC hp).2.1]
  · have a := (hK hq).2.2
    rw [← h] at a
    linarith [(hC hp).2.2]
  · have a := hL hq
    rw [← h] at a
    linarith [hR hp]
  · have a := hR hp
    rw [h] at a
    linarith [(hC hq).2.1]
  · rw [spaceChart_of_mem_rightNhd hp, spaceChart_of_mem_rightNhd hq] at h
    obtain ⟨e1, e2⟩ := Prod.mk.inj (injOn_lineTubeR hp hq h)
    obtain ⟨e2, e3⟩ := Prod.mk.inj e2
    exact Prod.ext (by linarith) (Prod.ext (by linarith) e3)
  · have a := hR hp
    rw [h] at a
    linarith [(hK hq).2.1]
  · have a := hL hq
    rw [← h] at a
    linarith [(hK hp).1]
  · have a := (hK hp).2.2
    rw [h] at a
    linarith [(hC hq).2.2]
  · have a := hR hq
    rw [← h] at a
    linarith [(hK hp).2.1]
  · rw [spaceChart_of_mem_couponNhd hp, spaceChart_of_mem_couponNhd hq] at h
    obtain ⟨e1, e2⟩ := Prod.mk.inj h
    obtain ⟨e2, e3⟩ := Prod.mk.inj e2
    exact Prod.ext (by linarith) (Prod.ext (by linarith) (by linarith))

/-- At a point of the tube around the first strand, the derivative of the chart of the drawing
is the derivative of the left straight tube at the translated point. -/
theorem fderiv_spaceChart_of_mem_leftNhd {p : ℝ × ℝ × ℝ} (hp : p ∈ leftNhd) :
    fderiv ℝ spaceChart p = fderiv ℝ lineTube (p.1 - 1 / 8, p.2.1 - 1 / 2, p.2.2) := by
  have h : spaceChart =ᶠ[𝓝 p] fun x => lineTube (x - ((1 / 8, 1 / 2, 0) : ℝ × ℝ × ℝ)) := by
    filter_upwards [isOpen_pieces.1.mem_nhds hp] with x hx
    rw [spaceChart_of_mem_leftNhd hx]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  rw [h.fderiv_eq, fderiv_comp_sub]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

/-- At a point of the tube around the third strand, the derivative of the chart of the drawing
is the derivative of the right straight tube at the translated point. -/
theorem fderiv_spaceChart_of_mem_rightNhd {p : ℝ × ℝ × ℝ} (hp : p ∈ rightNhd) :
    fderiv ℝ spaceChart p = fderiv ℝ lineTubeR (p.1 - 7 / 8, p.2.1 - 1 / 2, p.2.2) := by
  have h : spaceChart =ᶠ[𝓝 p] fun x => lineTubeR (x - ((7 / 8, 1 / 2, 0) : ℝ × ℝ × ℝ)) := by
    filter_upwards [isOpen_pieces.2.1.mem_nhds hp] with x hx
    rw [spaceChart_of_mem_rightNhd hx]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  rw [h.fderiv_eq, fderiv_comp_sub]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

/-- The derivative of the affine chart of the coupon is the diagonal map with the entries
`8`, `1` and `4`. -/
theorem fderiv_couponChart (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ couponChart p v = (8 * v.1, v.2.1, 4 * v.2.2) := by
  have h1 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  have h3 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_snd.comp p hasFDerivAt_snd
  have h : HasFDerivAt couponChart
      (((8 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          ((4 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
    (((h1.sub_const (3 / 8)).const_mul 8).const_add (-1)).prodMk
      ((h2.sub_const (1 / 2)).prodMk (((h3.sub_const (5 / 8)).const_mul 4).const_add 2))
  rw [h.fderiv]
  simp

/-- The chart of the drawing preserves the orientation of space. -/
theorem preservesAt_spaceChart {p : ℝ × ℝ × ℝ} (hp : p ∈ nhd) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) spaceChart p := by
  rcases hp with ((hp | hp) | hp) | hp
  · apply preservesAt_of_det3_fderiv_pos
    rw [fderiv_spaceChart_of_mem_leftNhd hp]
    exact det3_fderiv_lineTube_pos hp
  · refine (preservesAt_capChart hp).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_capNhd.mem_nhds hp] with x hx
    exact (spaceChart_of_mem_capNhd hx).symm
  · apply preservesAt_of_det3_fderiv_pos
    rw [fderiv_spaceChart_of_mem_rightNhd hp]
    exact det3_fderiv_lineTubeR_pos hp
  · have he : spaceChart =ᶠ[𝓝 p] couponChart := by
      filter_upwards [isOpen_couponNhd.mem_nhds hp] with x hx
      exact spaceChart_of_mem_couponNhd hx
    apply preservesAt_of_det3_fderiv_pos
    rw [he.fderiv_eq, fderiv_couponChart, fderiv_couponChart, fderiv_couponChart]
    norm_num [det3]

/-! ### The chart along the drawing -/

variable {r : ℕ} [NeZero r]

/-- The points of the first strand between its ends lie in the tube around the first strand. -/
theorem strand_zero_mem_leftNhd {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ((1 / 8, 1 / 2, s) : ℝ × ℝ × ℝ) ∈ leftNhd := by
  show ((1 / 8 - 1 / 8, 1 / 2 - 1 / 2, s) : ℝ × ℝ × ℝ) ∈ lineDomain
  refine ⟨?_, hs.1, hs.2⟩
  norm_num

/-- The points of the third strand between its ends lie in the tube around the third strand. -/
theorem strand_two_mem_rightNhd {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ((7 / 8, 1 / 2, s) : ℝ × ℝ × ℝ) ∈ rightNhd := by
  show ((7 / 8 - 7 / 8, 1 / 2 - 1 / 2, s) : ℝ × ℝ × ℝ) ∈ lineDomain
  refine ⟨?_, hs.1, hs.2⟩
  norm_num

/-- The square of the coupon lies in the box around the coupon. -/
theorem plaque_mem_couponNhd {q : ℝ × ℝ} (hq : q ∈ unitSquare) : plaque q ∈ couponNhd := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [plaque] <;> linarith

/-- The part of the drawing in the open cube lies in the neighbourhood. -/
theorem support_diagram_subset : (diagram r).support ∩ openCube ⊆ nhd := by
  rw [support_diagram_inter_openCube]
  rintro p (((⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨q, hq, rfl⟩)
  · exact Or.inl (Or.inl (Or.inl (strand_zero_mem_leftNhd hs)))
  · exact Or.inl (Or.inl (Or.inr (capArc_mem_capNhd hs)))
  · exact Or.inl (Or.inr (strand_two_mem_rightNhd hs))
  · exact Or.inr (plaque_mem_couponNhd hq)

/-- The chart carries the first strand onto the segment from `(-3, 0, 0)` to `(-4, 0, 0)`. -/
theorem spaceChart_strand_zero {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    spaceChart (1 / 8, 1 / 2, s) = (-3 - s, 0, 0) := by
  rw [spaceChart_of_mem_leftNhd (strand_zero_mem_leftNhd hs), ← lineTube_axis s]
  norm_num

/-- The chart carries the cap onto the segment from `(1, 0, 0)` to `(-1, 0, 0)`. -/
theorem spaceChart_capArc {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    spaceChart (capArc s) = (1 - 2 * s, 0, 0) := by
  rw [spaceChart_of_mem_capNhd (capArc_mem_capNhd hs), capArc, UnitBall.arc,
    capChart_capMap_cubeTube (axis_mem_tubeDomain hs), segTube_axis]

/-- The chart carries the third strand onto the segment from `(3, 0, 0)` to `(4, 0, 0)`. -/
theorem spaceChart_strand_two {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    spaceChart (7 / 8, 1 / 2, s) = (3 + s, 0, 0) := by
  rw [spaceChart_of_mem_rightNhd (strand_two_mem_rightNhd hs), ← lineTubeR_axis s]
  norm_num

/-- The chart carries the square of the coupon onto the square `[-1, 1] × {0} × [2, 3]`. -/
theorem spaceChart_plaque {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    spaceChart (plaque q) = (-1 + 2 * q.1, 0, 2 + q.2) := by
  rw [spaceChart_of_mem_couponNhd (plaque_mem_couponNhd hq)]
  simp only [couponChart, plaque, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

/-- At a point of the tube of the cap, the derivative of the chart of the drawing is the
derivative of the chart of the cap. -/
theorem fderiv_spaceChart_of_mem_capNhd {p : ℝ × ℝ × ℝ} (hp : p ∈ capNhd) :
    fderiv ℝ spaceChart p = fderiv ℝ capChart p := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [isOpen_pieces.2.2.1.mem_nhds hp] with x hx
  exact spaceChart_of_mem_capNhd hx

/-- The derivative of the chart along the first strand: the upward vector goes to `(-1, 0, 0)`
and the framing vector to a positive multiple of itself. -/
theorem fderiv_spaceChart_strand_zero {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    fderiv ℝ spaceChart (1 / 8, 1 / 2, s) (0, 0, 1) = (-1, 0, 0) ∧
      fderiv ℝ spaceChart (1 / 8, 1 / 2, s) (0, -1, 0) =
        (1 + s + 2 * lineStep s) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) := by
  have e : ((((1 / 8, 1 / 2, s) : ℝ × ℝ × ℝ).1 - 1 / 8,
      ((1 / 8, 1 / 2, s) : ℝ × ℝ × ℝ).2.1 - 1 / 2, ((1 / 8, 1 / 2, s) : ℝ × ℝ × ℝ).2.2) :
      ℝ × ℝ × ℝ) = (0, 0, s) := by
    norm_num
  have h1 : ((0, -1, 0) : ℝ × ℝ × ℝ) = (-1 : ℝ) • ((0, 1, 0) : ℝ × ℝ × ℝ) := by simp
  rw [fderiv_spaceChart_of_mem_leftNhd (strand_zero_mem_leftNhd hs), e]
  refine ⟨fderiv_lineTube_axis_three s, ?_⟩
  rw [h1, map_smul, fderiv_lineTube_axis_two]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

/-- The derivative of the chart along the cap: the velocity of the cap goes to `(-2, 0, 0)`
and the framing vector to a positive multiple of itself. -/
theorem fderiv_spaceChart_capArc {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    fderiv ℝ spaceChart (capArc s) (deriv capArc s) = (-2, 0, 0) ∧
      fderiv ℝ spaceChart (capArc s) (0, -1, 0) =
        (2 - ballScale (1 - 2 * s)) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) := by
  have hp := axis_mem_tubeDomain hs
  have ht : |1 - 2 * s| < 1 := hp.1
  have h3 : ((-2, 0, 0) : ℝ × ℝ × ℝ) = (-2 : ℝ) • ((1, 0, 0) : ℝ × ℝ × ℝ) := by simp
  have h4 : ((0, -2, 0) : ℝ × ℝ × ℝ) = (-2 : ℝ) • ((0, 1, 0) : ℝ × ℝ × ℝ) := by simp
  rw [fderiv_spaceChart_of_mem_capNhd (capArc_mem_capNhd hs)]
  constructor
  · have hD : fderiv ℝ cubeTube (1 - 2 * s, 0, 0) (-2, 0, 0) = deriv UnitBall.arc s := by
      rw [deriv_arc, h3, map_smul]
    have h := fderiv_capChart_comp hp (-2, 0, 0)
    rw [hD, ← deriv_capArc] at h
    change fderiv ℝ capChart (capMap (cubeTube (1 - 2 * s, 0, 0))) (deriv capArc s) = _
    rw [h, h3, map_smul, fderiv_segTube_axis_one ht]
  · have hD : fderiv ℝ cubeTube (1 - 2 * s, 0, 0) (0, -2, 0) = (0, -2, 0) := by
      rw [h4, map_smul, fderiv_cubeTube_two]
    have h := fderiv_capChart_comp hp (0, -2, 0)
    have e : ((-((0, -2, 0) : ℝ × ℝ × ℝ).1 / 2, ((0, -2, 0) : ℝ × ℝ × ℝ).2.1 / 2,
        -((0, -2, 0) : ℝ × ℝ × ℝ).2.2 / 2) : ℝ × ℝ × ℝ) = (0, -1, 0) := by
      norm_num
    rw [hD, e] at h
    change fderiv ℝ capChart (capMap (cubeTube (1 - 2 * s, 0, 0))) (0, -1, 0) = _
    rw [h, h4, map_smul, fderiv_segTube_axis_two ht]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
    ring

/-- The derivative of the chart along the third strand: the upward vector goes to `(1, 0, 0)`
and the framing vector to a positive multiple of itself. -/
theorem fderiv_spaceChart_strand_two {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    fderiv ℝ spaceChart (7 / 8, 1 / 2, s) (0, 0, 1) = (1, 0, 0) ∧
      fderiv ℝ spaceChart (7 / 8, 1 / 2, s) (0, -1, 0) =
        (1 + s + 2 * lineStep s) • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) := by
  have e : ((((7 / 8, 1 / 2, s) : ℝ × ℝ × ℝ).1 - 7 / 8,
      ((7 / 8, 1 / 2, s) : ℝ × ℝ × ℝ).2.1 - 1 / 2, ((7 / 8, 1 / 2, s) : ℝ × ℝ × ℝ).2.2) :
      ℝ × ℝ × ℝ) = (0, 0, s) := by
    norm_num
  have h1 : ((0, -1, 0) : ℝ × ℝ × ℝ) = (-1 : ℝ) • ((0, 1, 0) : ℝ × ℝ × ℝ) := by simp
  rw [fderiv_spaceChart_of_mem_rightNhd (strand_two_mem_rightNhd hs), e]
  refine ⟨fderiv_lineTubeR_axis_three s, ?_⟩
  rw [h1, map_smul, fderiv_lineTubeR_axis_two]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp

/-- The part across the first axis of the image of a point of the flat disc across the first
strand. -/
theorem spaceChart_meridianDisc_zero {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1) :
    ((1 / 8, 1 / 2, 1 / 2) : ℝ × ℝ × ℝ) + a • ((-1 / 32, 0, 0) : ℝ × ℝ × ℝ) +
        b • ((0, -1 / 32, 0) : ℝ × ℝ × ℝ) ∈ nhd ∧
      (spaceChart (((1 / 8, 1 / 2, 1 / 2) : ℝ × ℝ × ℝ) + a • ((-1 / 32, 0, 0) : ℝ × ℝ × ℝ) +
        b • ((0, -1 / 32, 0) : ℝ × ℝ × ℝ))).2 =
        (-((3 / 2 + 2 * lineStep (1 / 2)) / 32) * b,
          -((3 / 2 + 2 * lineStep (1 / 2)) / 32) * a) := by
  have e : ((1 / 8, 1 / 2, 1 / 2) : ℝ × ℝ × ℝ) + a • ((-1 / 32, 0, 0) : ℝ × ℝ × ℝ) +
      b • ((0, -1 / 32, 0) : ℝ × ℝ × ℝ) = (1 / 8 - a / 32, 1 / 2 - b / 32, 1 / 2) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  have hm : ((1 / 8 - a / 32, 1 / 2 - b / 32, 1 / 2) : ℝ × ℝ × ℝ) ∈ leftNhd := by
    refine ⟨?_, by norm_num, by norm_num⟩
    show (1 / 8 - a / 32 - 1 / 8) ^ 2 + (1 / 2 - b / 32 - 1 / 2) ^ 2 < (1 / 16) ^ 2
    nlinarith
  rw [e]
  refine ⟨Or.inl (Or.inl (Or.inl hm)), ?_⟩
  rw [spaceChart_of_mem_leftNhd hm]
  refine Prod.ext ?_ ?_ <;> simp only [lineTube] <;> ring

/-- The part across the first axis of the image of a point of the flat disc across the cap. -/
theorem spaceChart_meridianDisc_one {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1) :
    ((5 / 8, 1 / 2, 7 / 64) : ℝ × ℝ × ℝ) + a • ((-1 / 32, 0, 0) : ℝ × ℝ × ℝ) +
        b • ((0, -1 / 32, 0) : ℝ × ℝ × ℝ) ∈ nhd ∧
      (spaceChart (((5 / 8, 1 / 2, 7 / 64) : ℝ × ℝ × ℝ) + a • ((-1 / 32, 0, 0) : ℝ × ℝ × ℝ) +
        b • ((0, -1 / 32, 0) : ℝ × ℝ × ℝ))).2 = (-(5 / 128) * b, -(5 / 128) * a) := by
  have hd := meridianDisc_mem_tubeDomain h
  have e : ((5 / 8, 1 / 2, 7 / 64) : ℝ × ℝ × ℝ) + a • ((-1 / 32, 0, 0) : ℝ × ℝ × ℝ) +
      b • ((0, -1 / 32, 0) : ℝ × ℝ × ℝ) = capMap (cubeTube (3 / 4, -b / 16, -a / 16)) := by
    rw [cubeTube, bendSide_of_ge (by norm_num), bendCap_of_le_abs (by norm_num [abs_of_pos])]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [capMap] <;> ring
  have hm : capMap (cubeTube (3 / 4, -b / 16, -a / 16)) ∈ capNhd := ⟨_, ⟨_, hd, rfl⟩, rfl⟩
  rw [e]
  refine ⟨Or.inl (Or.inl (Or.inr hm)), ?_⟩
  rw [spaceChart_of_mem_capNhd hm, capChart_capMap_cubeTube hd, segTube_of_ge (by norm_num)]
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

/-- The part across the first axis of the image of a point of the flat disc across the third
strand. -/
theorem spaceChart_meridianDisc_two {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 1) :
    ((7 / 8, 1 / 2, 1 / 2) : ℝ × ℝ × ℝ) + a • ((1 / 32, 0, 0) : ℝ × ℝ × ℝ) +
        b • ((0, -1 / 32, 0) : ℝ × ℝ × ℝ) ∈ nhd ∧
      (spaceChart (((7 / 8, 1 / 2, 1 / 2) : ℝ × ℝ × ℝ) + a • ((1 / 32, 0, 0) : ℝ × ℝ × ℝ) +
        b • ((0, -1 / 32, 0) : ℝ × ℝ × ℝ))).2 =
        (-((3 / 2 + 2 * lineStep (1 / 2)) / 32) * b,
          -((3 / 2 + 2 * lineStep (1 / 2)) / 32) * a) := by
  have e : ((7 / 8, 1 / 2, 1 / 2) : ℝ × ℝ × ℝ) + a • ((1 / 32, 0, 0) : ℝ × ℝ × ℝ) +
      b • ((0, -1 / 32, 0) : ℝ × ℝ × ℝ) = (7 / 8 + a / 32, 1 / 2 - b / 32, 1 / 2) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  have hm : ((7 / 8 + a / 32, 1 / 2 - b / 32, 1 / 2) : ℝ × ℝ × ℝ) ∈ rightNhd := by
    refine ⟨?_, by norm_num, by norm_num⟩
    show (7 / 8 + a / 32 - 7 / 8) ^ 2 + (1 / 2 - b / 32 - 1 / 2) ^ 2 < (1 / 16) ^ 2
    nlinarith
  rw [e]
  refine ⟨Or.inl (Or.inr hm), ?_⟩
  rw [spaceChart_of_mem_rightNhd hm]
  refine Prod.ext ?_ ?_ <;> simp only [lineTubeR, lineTube] <;> ring

end CGP.Pants
