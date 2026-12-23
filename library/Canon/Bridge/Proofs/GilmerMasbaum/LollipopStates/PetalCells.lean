/-
The cells of a row of petals in the planar region and coordinates in them.
-/
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PlanarRegion
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalStrands
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The cells of a row of petals

Cut along the level `-101 / 100`, just below the holes, the part of the planar region where a row
of petals lives consists of one rectangle below and, over each hole, of a cell round it.  The cell
is a box less the hole and less what is below the hole; it has coordinates in which it is a convex
set, linear along the cut, so straight motions in the coordinates stay in it and agree on the cut
with straight motions in the rectangle.

## Main definitions

* `Canon.BHMVPlanar.lowBox`, `Canon.BHMVPlanar.petalCell`: the rectangle and the cells;
* `Canon.BHMVPlanar.cellPoint`, `Canon.BHMVPlanar.cellCoord`: the coordinates;
* `Canon.BHMVPlanar.cellMotion`: straight motion in the coordinates.

## Main results

* `Canon.BHMVPlanar.lowBox_subset`, `Canon.BHMVPlanar.petalCell_subset`
* `Canon.BHMVPlanar.cellMotion_mem`, `Canon.BHMVPlanar.cellMotion_of_cut`
-/

noncomputable section

open Set Real

namespace Canon.BHMVPlanar

/-- The rectangle below the cut. -/
def lowBox (g : ℕ) : Set (ℝ × ℝ) :=
  Icc (0 : ℝ) (3 * g + 3 / 2) ×ˢ Icc (-(19 / 10)) (-(101 / 100))

/-- The cell over the hole at `c`. -/
def petalCell (c : ℝ) : Set (ℝ × ℝ) :=
  {q | |q.1 - c| ≤ 5 / 4 ∧ q.2 ∈ Icc (-(101 / 100) : ℝ) (8 / 5) ∧
    1 < (q.1 - c) ^ 2 + max q.2 0 ^ 2}

/-- The radius of the box of a cell in a direction. -/
def boxRadius (θ : ℝ) : ℝ := (max (|cos θ| / (5 / 4)) (|sin θ| / (8 / 5)))⁻¹

/-- The point of a cell with given coordinates. -/
def cellPoint (c : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (c - (1 + (boxRadius (max 0 (min z.2 π)) - 1) * z.1) * cos (max 0 (min z.2 π)),
    (1 + (boxRadius (max 0 (min z.2 π)) - 1) * z.1) * sin (max 0 (min z.2 π)) + min z.2 0 +
      min (π - z.2) 0)

/-- The distance from the middle of a hole, with levels below the axis left out. -/
def cellRadius (c : ℝ) (q : ℝ × ℝ) : ℝ := √((q.1 - c) ^ 2 + max q.2 0 ^ 2)

/-- The coordinates of a point of a cell. -/
def cellCoord (c : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  ((cellRadius c q - 1) / (cellRadius c q / max (|q.1 - c| / (5 / 4)) (max q.2 0 / (8 / 5)) - 1),
    arccos (-(q.1 - c) / cellRadius c q) + min q.2 0 * (-(q.1 - c) / cellRadius c q))

/-- The coordinates that occur in a cell. -/
def cellDomain : Set (ℝ × ℝ) := Ioc 0 1 ×ˢ Icc (-(101 / 100)) (π + 101 / 100)

/-- Straight motion from `q` to `q'` in the coordinates of a cell. -/
def cellMotion (c t : ℝ) (q q' : ℝ × ℝ) : ℝ × ℝ :=
  cellPoint c ((1 - t) • cellCoord c q + t • cellCoord c q')

theorem convex_lowBox (g : ℕ) : Convex ℝ (lowBox g) :=
  (convex_Icc _ _).prod (convex_Icc _ _)

theorem convex_cellDomain : Convex ℝ cellDomain := (convex_Ioc _ _).prod (convex_Icc _ _)

theorem boxRadius_denom_pos (θ : ℝ) : 0 < max (|cos θ| / (5 / 4)) (|sin θ| / (8 / 5)) := by
  by_contra h
  obtain ⟨h₁, h₂⟩ := max_le_iff.1 (not_lt.1 h)
  have hc : cos θ = 0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
  have hs : sin θ = 0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
  have := sin_sq_add_cos_sq θ
  rw [hc, hs] at this
  norm_num at this

theorem continuous_boxRadius : Continuous boxRadius :=
  Continuous.inv₀ (by fun_prop) fun θ => (boxRadius_denom_pos θ).ne'

/-- The box holds the unit disc with room to spare. -/
theorem one_lt_boxRadius (θ : ℝ) : 1 < boxRadius θ := by
  refine one_lt_inv₀ (boxRadius_denom_pos θ) |>.2 (max_lt ?_ ?_)
  · linarith [abs_cos_le_one θ]
  · linarith [abs_sin_le_one θ]

theorem boxRadius_mul_abs_cos (θ : ℝ) : boxRadius θ * |cos θ| ≤ 5 / 4 := by
  rw [boxRadius, inv_mul_le_iff₀ (boxRadius_denom_pos θ), ← div_le_iff₀ (by norm_num)]
  exact le_max_left _ _

theorem boxRadius_mul_abs_sin (θ : ℝ) : boxRadius θ * |sin θ| ≤ 8 / 5 := by
  rw [boxRadius, inv_mul_le_iff₀ (boxRadius_denom_pos θ), ← div_le_iff₀ (by norm_num)]
  exact le_max_right _ _

theorem continuous_cellPoint (c : ℝ) : Continuous (cellPoint c) := by
  have := continuous_boxRadius
  unfold cellPoint
  fun_prop

/-- The coordinates of the domain give points of the cell. -/
theorem cellPoint_mem (c : ℝ) {z : ℝ × ℝ} (hz : z ∈ cellDomain) :
    cellPoint c z ∈ petalCell c := by
  obtain ⟨⟨h0, h1⟩, hp0, hp1⟩ := hz
  set θ := max 0 (min z.2 π) with hθ
  set r := 1 + (boxRadius θ - 1) * z.1 with hr
  have hθm : θ ∈ Icc 0 π := ⟨le_max_left _ _, max_le pi_pos.le (min_le_right _ _)⟩
  have hR := one_lt_boxRadius θ
  have hr1 : 1 < r ∧ r ≤ boxRadius θ := ⟨by nlinarith, by nlinarith⟩
  have hs : 0 ≤ sin θ := sin_nonneg_of_mem_Icc hθm
  have hrs : 0 ≤ r * sin θ ∧ r * sin θ ≤ 8 / 5 := ⟨by positivity, by
    have := boxRadius_mul_abs_sin θ
    rw [abs_of_nonneg hs] at this
    nlinarith⟩
  have hX : |c - r * cos θ - c| ≤ 5 / 4 := by
    rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul, abs_of_pos (by linarith : (0:ℝ) < r)]
    nlinarith [boxRadius_mul_abs_cos θ, abs_nonneg (cos θ)]
  -- below the axis the angle is that of an end
  have hlow : min z.2 0 + min (π - z.2) 0 ∈ Icc (-(101 / 100) : ℝ) 0 ∧
      (min z.2 0 + min (π - z.2) 0 < 0 → sin θ = 0) := by
    rcases le_or_gt z.2 0 with h | h
    · rw [min_eq_left h, min_eq_right (by linarith [pi_pos]), add_zero]
      refine ⟨⟨hp0, h⟩, fun _ => ?_⟩
      rw [hθ, max_eq_left (le_trans (min_le_left _ _) h), sin_zero]
    · rw [min_eq_right h.le, zero_add]
      refine ⟨⟨le_min (by linarith) (by norm_num), min_le_right _ _⟩, fun h' => ?_⟩
      have hπ : π < z.2 := by
        by_contra hc
        rw [min_eq_right (by linarith : (0 : ℝ) ≤ π - z.2)] at h'
        exact lt_irrefl _ h'
      rw [hθ, min_eq_right hπ.le, max_eq_right pi_pos.le, sin_pi]
  refine ⟨hX, ?_, ?_⟩
  · show r * sin θ + min z.2 0 + min (π - z.2) 0 ∈ Icc _ _
    exact ⟨by linarith [hlow.1.1], by linarith [hlow.1.2]⟩
  · show 1 < (c - r * cos θ - c) ^ 2 + max (r * sin θ + min z.2 0 + min (π - z.2) 0) 0 ^ 2
    have hmax : max (r * sin θ + min z.2 0 + min (π - z.2) 0) 0 = r * sin θ := by
      rcases hlow.1.2.eq_or_lt with h | h
      · rw [add_assoc, h, add_zero, max_eq_left hrs.1]
      · rw [hlow.2 h, mul_zero, zero_add, max_eq_right hlow.1.2]
    rw [hmax, show (c - r * cos θ - c) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 * (sin θ ^ 2 + cos θ ^ 2) by
      ring, sin_sq_add_cos_sq]
    nlinarith

/-- In a cell the distance from the middle is more than one. -/
theorem one_lt_cellRadius {c : ℝ} {q : ℝ × ℝ} (hq : q ∈ petalCell c) : 1 < cellRadius c q :=
  lt_sqrt_of_sq_lt (by rw [one_pow]; exact hq.2.2)

theorem cellBox_pos {c : ℝ} {q : ℝ × ℝ} (hq : q ∈ petalCell c) :
    0 < max (|q.1 - c| / (5 / 4)) (max q.2 0 / (8 / 5)) := by
  by_contra h
  obtain ⟨h₁, h₂⟩ := max_le_iff.1 (not_lt.1 h)
  have hu : q.1 - c = 0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
  have hy : max q.2 0 = 0 := le_antisymm (by linarith) (le_max_right _ _)
  have := hq.2.2
  rw [hu, hy] at this
  norm_num at this

theorem one_lt_cellRadius_div {c : ℝ} {q : ℝ × ℝ} (hq : q ∈ petalCell c) :
    1 < cellRadius c q / max (|q.1 - c| / (5 / 4)) (max q.2 0 / (8 / 5)) := by
  have hr := one_lt_cellRadius hq
  rw [one_lt_div (cellBox_pos hq)]
  have hm : max q.2 0 ≤ 8 / 5 := max_le hq.2.1.2 (by norm_num)
  refine lt_of_le_of_lt (max_le ?_ ?_) hr
  · rw [div_le_one (by norm_num)]
    exact hq.1
  · rw [div_le_one (by norm_num)]
    exact hm

theorem continuousOn_cellCoord (c : ℝ) : ContinuousOn (cellCoord c) (petalCell c) := by
  have hr : Continuous (cellRadius c) := by unfold cellRadius; fun_prop
  have hr0 : ∀ q ∈ petalCell c, cellRadius c q ≠ 0 := fun q hq => by
    have := one_lt_cellRadius hq
    linarith
  have hu : ContinuousOn (fun q => -(q.1 - c) / cellRadius c q) (petalCell c) :=
    ContinuousOn.div (by fun_prop) hr.continuousOn hr0
  refine ContinuousOn.prodMk ?_ ((continuous_arccos.comp_continuousOn hu).add
    ((by fun_prop : Continuous fun q : ℝ × ℝ => min q.2 0).continuousOn.mul hu))
  refine ContinuousOn.div (by fun_prop) ((hr.continuousOn.div (by fun_prop)
    fun q hq => (cellBox_pos hq).ne').sub continuousOn_const) fun q hq => ?_
  exact sub_ne_zero.2 (one_lt_cellRadius_div hq).ne'

/-- The coordinates of a point of a cell and its point again. -/
theorem cellCoord_spec {c : ℝ} {q : ℝ × ℝ} (hq : q ∈ petalCell c) :
    cellCoord c q ∈ cellDomain ∧ cellPoint c (cellCoord c q) = q := by
  obtain ⟨hX, ⟨hy0, hy1⟩, hout⟩ := hq
  have hq' : q ∈ petalCell c := ⟨hX, ⟨hy0, hy1⟩, hout⟩
  set u := q.1 - c
  set r := cellRadius c q with hr
  have hr1 : 1 < r := one_lt_cellRadius hq'
  have hbox := cellBox_pos hq'
  have hdiv := one_lt_cellRadius_div hq'
  have hr2 : r ^ 2 = u ^ 2 + max q.2 0 ^ 2 := sq_sqrt (by positivity)
  have habs : |u| ≤ r := abs_le_of_sq_le_sq (by rw [hr2]; nlinarith) (by linarith)
  obtain ⟨hw0, hw1⟩ : -1 ≤ -u / r ∧ -u / r ≤ 1 := by
    obtain ⟨h1, h2⟩ := abs_le.1 habs
    constructor
    · rw [le_div_iff₀ (by linarith)]; linarith
    · rw [div_le_one (by linarith)]; linarith
  -- the angle clamped to the upper half
  have key : max 0 (min (cellCoord c q).2 π) = arccos (-u / r) ∧
      min (cellCoord c q).2 0 + min (π - (cellCoord c q).2) 0 = min q.2 0 ∧
      (cellCoord c q).2 ∈ Icc (-(101 / 100)) (π + 101 / 100) := by
    show max 0 (min (arccos (-u / r) + min q.2 0 * (-u / r)) π) = _ ∧
      min (arccos (-u / r) + min q.2 0 * (-u / r)) 0 +
        min (π - (arccos (-u / r) + min q.2 0 * (-u / r))) 0 = _ ∧
      arccos (-u / r) + min q.2 0 * (-u / r) ∈ _
    rcases le_or_gt 0 q.2 with h | h
    · rw [min_eq_right h, zero_mul, add_zero, min_eq_left (arccos_le_pi _),
        max_eq_right (arccos_nonneg _), min_eq_right (arccos_nonneg _),
        min_eq_right (by linarith [arccos_le_pi (-u / r)]), add_zero]
      exact ⟨rfl, rfl, by linarith [arccos_nonneg (-u / r)], by
        linarith [arccos_le_pi (-u / r)]⟩
    · have hru : r = |u| := by
        rw [hr, cellRadius, max_eq_right h.le]
        simp [sqrt_sq_eq_abs, u]
      rw [min_eq_left h.le]
      rcases le_or_gt 0 u with hu | hu
      · have hw : -u / r = -1 := by
          rw [hru, abs_of_nonneg hu, neg_div,
            div_self (by rintro e; rw [hru, e] at hr1; norm_num at hr1)]
        rw [hw, arccos_neg_one]
        refine ⟨?_, ?_, by linarith [pi_pos], by linarith⟩
        · rw [min_eq_right (by linarith), max_eq_right pi_pos.le]
        · rw [min_eq_right (by linarith [pi_pos]), min_eq_left (by linarith)]
          ring
      · have hw : -u / r = 1 := by
          rw [hru, abs_of_neg hu, div_self (by linarith)]
        rw [hw, arccos_one]
        refine ⟨?_, ?_, by linarith, by linarith [pi_pos]⟩
        · rw [min_eq_left (by linarith [pi_pos]), max_eq_left (by linarith)]
        · rw [min_eq_left (by linarith), min_eq_right (by linarith [pi_pos])]
          ring
  obtain ⟨hθ, hlev, hmem⟩ := key
  have hcos : cos (arccos (-u / r)) = -u / r := cos_arccos hw0 hw1
  have hsin : sin (arccos (-u / r)) = max q.2 0 / r := by
    rw [sin_arccos, show 1 - (-u / r) ^ 2 = (max q.2 0 / r) ^ 2 by
      field_simp
      linarith, sqrt_sq (by positivity)]
  have hR : boxRadius (arccos (-u / r)) =
      r / max (|u| / (5 / 4)) (max q.2 0 / (8 / 5)) := by
    have hr0 : 0 ≤ r⁻¹ := by positivity
    rw [boxRadius, hcos, hsin, abs_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ max q.2 0 / r),
      abs_of_pos (by linarith : 0 < r), div_right_comm, div_right_comm (max q.2 0),
      div_eq_mul_inv _ r, div_eq_mul_inv _ r, ← max_mul_of_nonneg _ _ hr0, mul_inv, inv_inv,
      mul_comm, ← div_eq_mul_inv]
  refine ⟨⟨⟨div_pos (by linarith) (by linarith), ?_⟩, hmem⟩, ?_⟩
  · show (r - 1) / _ ≤ 1
    rw [div_le_one (by linarith)]
    have hle : max (|u| / (5 / 4)) (max q.2 0 / (8 / 5)) ≤ 1 := by
      refine max_le ?_ ?_ <;> rw [div_le_one (by norm_num)]
      exacts [hX, max_le hy1 (by norm_num)]
    have := le_div_self (by linarith : (0 : ℝ) ≤ r) hbox hle
    linarith
  · have hrad : 1 + (boxRadius (arccos (-u / r)) - 1) * (cellCoord c q).1 = r := by
      rw [hR]
      show 1 + _ * ((r - 1) / (r / max (|u| / (5 / 4)) (max q.2 0 / (8 / 5)) - 1)) = r
      rw [mul_div_cancel₀ _ (by linarith)]
      ring
    refine Prod.ext ?_ ?_ <;> simp only [cellPoint, hθ, hrad, hcos, hsin]
    · field_simp
      simp only [u]
      ring
    · rw [add_assoc, hlev, mul_div_cancel₀ _ (by linarith), max_add_min, add_zero]

theorem cellMotion_zero {c : ℝ} {q q' : ℝ × ℝ} (hq : q ∈ petalCell c) :
    cellMotion c 0 q q' = q := by
  simp [cellMotion, (cellCoord_spec hq).2]

theorem cellMotion_one {c : ℝ} {q q' : ℝ × ℝ} (hq' : q' ∈ petalCell c) :
    cellMotion c 1 q q' = q' := by
  simp [cellMotion, (cellCoord_spec hq').2]

/-- Straight motions in the coordinates stay in the cell. -/
theorem cellMotion_mem {c t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {q q' : ℝ × ℝ} (hq : q ∈ petalCell c)
    (hq' : q' ∈ petalCell c) : cellMotion c t q q' ∈ petalCell c :=
  cellPoint_mem c (convex_cellDomain (cellCoord_spec hq).1 (cellCoord_spec hq').1
    (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t))

/-- On one side of the hole at the cut the motion is straight in the plane. -/
theorem cellMotion_of_cut {c t : ℝ} {x x' : ℝ} (hx : (x, -(101 / 100)) ∈ petalCell c)
    (hx' : (x', -(101 / 100)) ∈ petalCell c) (hside : c < x ↔ c < x') :
    cellMotion c t (x, -(101 / 100)) (x', -(101 / 100)) =
      (1 - t) • (x, -(101 / 100)) + t • (x', -(101 / 100)) := by
  have hco : ∀ w : ℝ, (w, -(101 / 100)) ∈ petalCell c → 1 < |w - c| ∧
      cellCoord c (w, -(101 / 100)) =
        ((|w - c| - 1) / (5 / 4 - 1), if c < w then π + 101 / 100 else -(101 / 100)) := by
    intro w hw
    have h := hw.2.2
    norm_num at h
    have h1 : 1 < |w - c| := h
    refine ⟨h1, ?_⟩
    have hpos : (0 : ℝ) < |w - c| := by linarith
    simp only [cellCoord, cellRadius, max_eq_right (show -(101 / 100 : ℝ) ≤ 0 by norm_num),
      zero_div, max_eq_left (show (0 : ℝ) ≤ |w - c| / (5 / 4) by positivity),
      min_eq_left (show -(101 / 100 : ℝ) ≤ 0 by norm_num), ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, sqrt_sq_eq_abs]
    refine Prod.ext ?_ ?_
    · simp only
      congr 1
      rw [div_div_eq_mul_div, mul_div_assoc, mul_comm, div_mul_cancel₀ _ hpos.ne']
    · simp only
      split_ifs with hs
      · rw [abs_of_pos (sub_pos.2 hs), neg_div, div_self (sub_pos.2 hs).ne', arccos_neg_one]
        ring
      · have hlt : w - c < 0 := (abs_pos.1 hpos).lt_of_le (by linarith [not_lt.1 hs])
        rw [abs_of_neg hlt, div_self (neg_pos.2 hlt).ne', arccos_one]
        ring
  obtain ⟨hx1, ex⟩ := hco x hx
  obtain ⟨hx1', ex'⟩ := hco x' hx'
  rw [cellMotion, ex, ex']
  by_cases hs : c < x
  · have hs' := hside.1 hs
    rw [if_pos hs, if_pos hs', abs_of_pos (sub_pos.2 hs), abs_of_pos (sub_pos.2 hs')]
    simp only [cellPoint, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      show (1 - t) * (π + 101 / 100) + t * (π + 101 / 100) = π + 101 / 100 by ring,
      min_eq_right (show π ≤ π + 101 / 100 by norm_num), max_eq_right pi_pos.le, cos_pi, sin_pi]
    refine Prod.ext ?_ ?_
    · simp only [boxRadius, cos_pi, sin_pi]
      norm_num
      ring
    · rw [min_eq_right (by linarith [pi_pos])]
      norm_num
      ring
  · have hs' : ¬ c < x' := fun h => hs (hside.2 h)
    rw [if_neg hs, if_neg hs', abs_of_nonpos (sub_nonpos.2 (not_lt.1 hs)),
      abs_of_nonpos (sub_nonpos.2 (not_lt.1 hs'))]
    simp only [cellPoint, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      show (1 - t) * (-(101 / 100)) + t * (-(101 / 100)) = -(101 / 100 : ℝ) by ring,
      min_eq_left (show -(101 / 100 : ℝ) ≤ π by linarith [pi_pos]),
      max_eq_left (show -(101 / 100 : ℝ) ≤ 0 by norm_num), cos_zero, sin_zero]
    refine Prod.ext ?_ ?_
    · simp only [boxRadius, cos_zero, sin_zero]
      norm_num
      ring
    · rw [min_eq_left (by norm_num : -(101 / 100 : ℝ) ≤ 0), min_eq_right (by linarith [pi_pos])]
      ring

variable {g : ℕ}

/-- The rectangle lies in the region. -/
theorem lowBox_subset (hg : 1 ≤ g) : lowBox g ⊆ (planarRegion g : Set (ℝ × ℝ)) := by
  rintro q ⟨⟨h1, h2⟩, h3, h4⟩
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  exact mem_planarRegion.2 ⟨by nlinarith, fun i => by nlinarith⟩

/-- The cells lie in the region. -/
theorem petalCell_subset (j : Fin g) :
    petalCell (petalCentre j) ⊆ (planarRegion g : Set (ℝ × ℝ)) := by
  rintro q ⟨hX, ⟨hy0, hy1⟩, hout⟩
  obtain ⟨h1, h2⟩ := abs_le.1 hX
  have hj : (j : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
  have hc : 3 ≤ petalCentre j ∧ petalCentre j ≤ 3 * g := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    simp only [petalCentre]
    constructor <;> linarith
  refine mem_planarRegion.2 ⟨by nlinarith, fun i => ?_⟩
  show 1 < (q.1 - petalCentre i) ^ 2 + q.2 ^ 2
  rcases lt_trichotomy i j with e | rfl | e
  · have := petalCentre_add_three_le e
    nlinarith
  · rcases le_total q.2 0 with h | h
    · rw [max_eq_right h] at hout
      nlinarith
    · rwa [max_eq_left h] at hout
  · have := petalCentre_add_three_le e
    nlinarith

end Canon.BHMVPlanar

end
