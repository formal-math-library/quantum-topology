/-
The ring of an open Hopf link straightened around a strand that winds around its first column.
-/
import Canon.Lemmas.CGP.HopfRingMove

/-!
# Straightening the crossings with the ring

The first move of an open Hopf link pushes the excursion of the upward column of the ring out,
carrying the strand with it: afterwards the two columns differ from two vertical lines only by
their own crossing, and the strand meets the plane of the ring once inside, at the height
`29 / 32`, and outside only beyond the ring.

## Main results

* `RibbonDiagramB.HopfRing.isMove_straighten`: the move.
-/

open Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace RibbonDiagramB.HopfRing

/-! ### Profiles in their regimes -/

/-- The profile along which the strand goes through the plane of the ring. -/
def pierce (t : ℝ) : ℝ :=
  (smoothStep (1 / 9) (2 / 9) (32 * t - 28) - smoothStep (7 / 9) (8 / 9) (32 * t - 29)) *
    (29 - 32 * t) / 4

/-- The offset of the strand from the place of the upward column, which leaves out the crossing of
the two columns. -/
def relOffset (t : ℝ) : ℝ :=
  -1 / 8 - outerSlide t / 4 + innerSlide t / 8 + exchange t / 2

/-- The horizontal place of the strand after the straightening. -/
def piercedY (t : ℝ) : ℝ :=
  5 / 8 + relOffset t * (1 - innerSlide t / 2)

/-- The upward column after the straightening. -/
def crossedUpX (t : ℝ) : ℝ :=
  1 / 2 + bump (256 * t - 250)

/-- The upward column after the straightening, second coordinate. -/
def crossedUpY (t : ℝ) : ℝ :=
  5 / 8 + swap (256 * t - 250) / 4

/-- The downward column after the straightening, second coordinate. -/
def crossedDownY (t : ℝ) : ℝ :=
  7 / 8 - swap (256 * t - 250) / 4

theorem bump_mem (u : ℝ) : bump u ∈ Icc (0 : ℝ) (1 / 4) := by
  have h1 := smoothStep_le_one (1 / 9) (2 / 9) u
  have h2 := smoothStep_nonneg (7 / 9) (8 / 9) u
  refine ⟨?_, by rw [bump]; linarith⟩
  rcases le_total u (7 / 9) with h | h
  · have := smoothStep_nonneg (1 / 9) (2 / 9) u
    rw [bump, smoothStep_of_le (a := 7 / 9) (by norm_num) h]
    linarith
  · have := smoothStep_le_one (7 / 9) (8 / 9) u
    rw [bump, smoothStep_of_ge (b := 2 / 9) (by norm_num) (by linarith)]
    linarith

theorem bump_eq_zero {u : ℝ} (h : u ≤ 1 / 9 ∨ 8 / 9 ≤ u) : bump u = 0 := by
  rcases h with h | h
  · rw [bump, smoothStep_of_le (by norm_num) h, smoothStep_of_le (by norm_num) (by linarith)]
    norm_num
  · rw [bump, smoothStep_of_ge (by norm_num) (by linarith), smoothStep_of_ge (by norm_num) h]
    norm_num

theorem bump_eq_max {u : ℝ} (h : u ∈ Icc (2 / 9 : ℝ) (7 / 9)) : bump u = 1 / 4 := by
  rw [bump, smoothStep_of_ge (by norm_num) h.1, smoothStep_of_le (by norm_num) h.2]
  norm_num

theorem swap_mem (u : ℝ) : swap u ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩

theorem swap_eq_zero {u : ℝ} (h : u ≤ 4 / 9) : swap u = 0 :=
  smoothStep_of_le (by norm_num) h

theorem swap_eq_one {u : ℝ} (h : 5 / 9 ≤ u) : swap u = 1 :=
  smoothStep_of_ge (by norm_num) h

theorem innerSlide_mem (t : ℝ) : innerSlide t ∈ Icc (0 : ℝ) 1 := by
  have h1 := smoothStep_le_one (1 / 3) (2 / 3) (8 * t - 6)
  have h2 := smoothStep_nonneg (1 / 3) (2 / 3) (32 * t - 30)
  refine ⟨?_, by rw [innerSlide]; linarith⟩
  rcases le_total (32 * t - 30) (1 / 3) with h | h
  · have := smoothStep_nonneg (1 / 3) (2 / 3) (8 * t - 6)
    rw [innerSlide, smoothStep_of_le (t := 32 * t - 30) (by norm_num) h]
    linarith
  · have := smoothStep_le_one (1 / 3) (2 / 3) (32 * t - 30)
    rw [innerSlide, smoothStep_of_ge (t := 8 * t - 6) (by norm_num) (by linarith)]
    linarith

theorem outerSlide_mem (t : ℝ) : outerSlide t ∈ Icc (0 : ℝ) 1 := by
  have h1 := smoothStep_le_one (1 / 3) (2 / 3) (2 * t)
  have h2 := smoothStep_nonneg (1 / 3) (2 / 3) (64 * t - 63)
  refine ⟨?_, by rw [outerSlide]; linarith⟩
  rcases le_total (64 * t - 63) (1 / 3) with h | h
  · have := smoothStep_nonneg (1 / 3) (2 / 3) (2 * t)
    rw [outerSlide, smoothStep_of_le (t := 64 * t - 63) (by norm_num) h]
    linarith
  · have := smoothStep_le_one (1 / 3) (2 / 3) (64 * t - 63)
    rw [outerSlide, smoothStep_of_ge (t := 2 * t) (by norm_num) (by linarith)]
    linarith

/-- Where the exchange is not over the slides are done and the columns have not crossed. -/
theorem exchange_cases (t : ℝ) :
    exchange t = 0 ∨ (28 + 4 / 9) / 32 < t ∧ t < (29 + 5 / 9) / 32 ∧ innerSlide t = 1 ∧
      outerSlide t = 1 ∧ bump (256 * t - 250) = 0 ∧ swap (256 * t - 250) = 0 := by
  rcases le_or_gt t ((28 + 4 / 9) / 32) with h | h
  · exact Or.inl (by rw [exchange, swap_eq_zero (by linarith), swap_eq_zero (by linarith),
      sub_self])
  rcases le_or_gt ((29 + 5 / 9) / 32) t with h' | h'
  · exact Or.inl (by rw [exchange, swap_eq_one (by linarith), swap_eq_one (by linarith), sub_self])
  refine Or.inr ⟨h, h', ?_, ?_, bump_eq_zero (Or.inl (by linarith)), swap_eq_zero (by linarith)⟩
  · rw [innerSlide, smoothStep_of_ge (by norm_num) (by linarith),
      smoothStep_of_le (by norm_num) (by linarith), sub_zero]
  · rw [outerSlide, smoothStep_of_ge (by norm_num) (by linarith),
      smoothStep_of_le (by norm_num) (by linarith), sub_zero]

theorem exchange_mem (t : ℝ) : exchange t ∈ Icc (0 : ℝ) 1 := by
  have h1 := (swap_mem (32 * t - 28)).2
  have h2 := (swap_mem (32 * t - 29)).1
  refine ⟨?_, by rw [exchange]; linarith⟩
  have : swap (32 * t - 29) ≤ swap (32 * t - 28) :=
    monotone_smoothStep (by norm_num) (by linarith)
  rw [exchange]
  linarith

theorem linkOffset_mem (t : ℝ) : linkOffset t ∈ Icc (-1 / 4 : ℝ) (1 / 4) := by
  obtain ⟨h1, h2⟩ := bump_mem (32 * t - 28)
  obtain ⟨h3, h4⟩ := bump_mem (32 * t - 29)
  rw [linkOffset]
  constructor <;> linarith

theorem pierce_mem (t : ℝ) : pierce t ∈ Icc (-1 / 4 : ℝ) (1 / 4) := by
  rcases le_or_gt t (28 / 32) with h | h
  · rw [pierce, smoothStep_of_le (by norm_num) (by linarith),
      smoothStep_of_le (by norm_num) (by linarith)]
    norm_num
  rcases le_or_gt (30 / 32) t with h' | h'
  · rw [pierce, smoothStep_of_ge (by norm_num) (by linarith),
      smoothStep_of_ge (by norm_num) (by linarith)]
    norm_num
  have h1 := smoothStep_le_one (1 / 9) (2 / 9) (32 * t - 28)
  have h2 := smoothStep_nonneg (7 / 9) (8 / 9) (32 * t - 29)
  have h3 := smoothStep_nonneg (1 / 9) (2 / 9) (32 * t - 28)
  have h4 := smoothStep_le_one (7 / 9) (8 / 9) (32 * t - 29)
  rw [pierce]
  constructor <;> nlinarith

/-- Below the ring's crossings nothing has moved. -/
theorem profiles_low {t : ℝ} (h : t ≤ 3 / 4) : innerSlide t = 0 ∧ exchange t = 0 ∧
    linkOffset t = 0 ∧ pierce t = 0 ∧ bump (256 * t - 250) = 0 ∧ swap (256 * t - 250) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, bump_eq_zero (Or.inl (by linarith)), swap_eq_zero (by linarith)⟩
  · rw [innerSlide, smoothStep_of_le (by norm_num) (by linarith),
      smoothStep_of_le (by norm_num) (by linarith), sub_self]
  · rw [exchange, swap_eq_zero (by linarith), swap_eq_zero (by linarith), sub_self]
  · rw [linkOffset, bump_eq_zero (Or.inl (by linarith)), bump_eq_zero (Or.inl (by linarith)),
      sub_self]
  · rw [pierce, smoothStep_of_le (by norm_num) (by linarith),
      smoothStep_of_le (by norm_num) (by linarith)]
    norm_num

/-- Above them everything is back. -/
theorem profiles_high {t : ℝ} (h : (30 + 2 / 3) / 32 ≤ t) :
    innerSlide t = 0 ∧ exchange t = 0 ∧ linkOffset t = 0 ∧ pierce t = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [innerSlide, smoothStep_of_ge (by norm_num) (by linarith),
      smoothStep_of_ge (by norm_num) (by linarith), sub_self]
  · rw [exchange, swap_eq_one (by linarith), swap_eq_one (by linarith), sub_self]
  · rw [linkOffset, bump_eq_zero (Or.inr (by linarith)), bump_eq_zero (Or.inr (by linarith)),
      sub_self]
  · rw [pierce, smoothStep_of_ge (by norm_num) (by linarith),
      smoothStep_of_ge (by norm_num) (by linarith)]
    norm_num

theorem outerSlide_top {t : ℝ} (h : t ∈ Icc (1 / 2 : ℝ) (63 / 64 + 1 / 192)) :
    outerSlide t = 1 := by
  rw [outerSlide, smoothStep_of_ge (by norm_num) (by linarith [h.1]),
    smoothStep_of_le (by norm_num) (by linarith [h.2]), sub_zero]

theorem lowArc_box {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (lowArc s).1 = 1 / 2 ∧
    (lowArc s).2.1 ∈ Icc (5 / 8 : ℝ) (7 / 8) ∧ (lowArc s).2.2 ∈ Icc (5 / 8 : ℝ) (3 / 4) := by
  have h1 := arcHeight_nonneg hs
  have h2 := arcHeight_le_half s
  have h3 := smoothStep_nonneg (1 / 3) (2 / 3) s
  have h4 := smoothStep_le_one (1 / 3) (2 / 3) s
  refine ⟨rfl, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [lowArc] <;> linarith

theorem highArc_box {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (highArc s).1 = 1 / 2 ∧
    (highArc s).2.1 ∈ Icc (5 / 8 : ℝ) (7 / 8) ∧
      (highArc s).2.2 ∈ Icc (251 / 256 : ℝ) (503 / 512) := by
  have h1 := arcHeight_nonneg hs
  have h2 := arcHeight_le_half s
  have h3 := smoothStep_nonneg (1 / 3) (2 / 3) s
  have h4 := smoothStep_le_one (1 / 3) (2 / 3) s
  refine ⟨rfl, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [highArc] <;> linarith

/-! ### The move -/

/-- The strand while the crossings are straightened. -/
def straightenStrand (ε t τ : ℝ) : ℝ × ℝ :=
  ((1 - t) * strandX ε τ + t * (1 / 2 + ε * pierce τ), (1 - t) * strandY τ + t * piercedY τ)

/-- The distance of the two columns, their own crossing left out. -/
def columnGap (t : ℝ) : ℝ :=
  1 / 4 + innerSlide t / 8 + exchange t / 4

/-- Zero on the upward column, one on the downward one, affine in between. -/
def columnRatio (p : ℝ × ℝ × ℝ) : ℝ :=
  (p.2.1 - (5 / 8 - innerSlide p.2.2 / 4 - exchange p.2.2 / 4)) / columnGap p.2.2

/-- The ring while the crossings are straightened: horizontal, affine at every height. -/
def straightenRing (ε t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 + t * (ε * linkOffset p.2.2 * (1 - columnRatio p)),
    p.2.1 + t * ((innerSlide p.2.2 + exchange p.2.2) / 4 * (1 - columnRatio p) +
      innerSlide p.2.2 / 8 * columnRatio p), p.2.2)

/-- The framing while the crossings are straightened: the full turn of the upward column becomes
round. -/
def straightenField (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((1 - smoothStep (11 / 16) (13 / 16) p.2.1) *
        Real.cos (2 * Real.pi * swap (128 * p.2.2 - 124)) + smoothStep (11 / 16) (13 / 16) p.2.1,
    (1 - smoothStep (11 / 16) (13 / 16) p.2.1) *
        Real.sin (2 * Real.pi * swap (128 * p.2.2 - 124)) * ((1 - t) / 4 + t), 0)

theorem columnGap_pos (t : ℝ) : 0 < columnGap t := by
  have := (innerSlide_mem t).1
  have := (exchange_mem t).1
  rw [columnGap]
  linarith

/-- The affine maps of the heights are injective. -/
theorem straightenRing_injective (ε : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Function.Injective (straightenRing ε t) := by
  intro p q h
  simp only [straightenRing, Prod.mk.injEq] at h
  obtain ⟨hx, hy, hz⟩ := h
  have hg := columnGap_pos p.2.2
  have hi := (innerSlide_mem p.2.2).1
  have he := (exchange_mem p.2.2).1
  have hfac : 0 < columnGap p.2.2 - t * (innerSlide p.2.2 / 8 + exchange p.2.2 / 4) := by
    have : t * (innerSlide p.2.2 / 8 + exchange p.2.2 / 4) ≤
        innerSlide p.2.2 / 8 + exchange p.2.2 / 4 := mul_le_of_le_one_left (by linarith) ht.2
    rw [columnGap]
    linarith
  have hlam : columnRatio p - columnRatio q = (p.2.1 - q.2.1) / columnGap p.2.2 := by
    rw [columnRatio, columnRatio, ← hz]
    ring
  have hyy : p.2.1 = q.2.1 := by
    have e : (p.2.1 - q.2.1) / columnGap p.2.2 *
        (columnGap p.2.2 - t * (innerSlide p.2.2 / 8 + exchange p.2.2 / 4)) = 0 := by
      rw [← hlam]
      rw [← hz] at hy
      have := hlam
      rw [eq_div_iff hg.ne'] at this
      linear_combination hy + this
    rcases mul_eq_zero.1 e with e | e
    · rw [div_eq_zero_iff] at e
      rcases e with e | e <;> linarith
    · linarith
  have hr : columnRatio p = columnRatio q := by rw [columnRatio, columnRatio, hz, hyy]
  rw [hr, hz] at hx
  exact Prod.ext (by linarith) (Prod.ext hyy hz)

theorem contDiff_pierce : ContDiff ℝ ∞ pierce :=
  ((((contDiff_smoothStep _ _).comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub
    ((contDiff_smoothStep _ _).comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).mul
      (contDiff_const.sub (contDiff_const.mul contDiff_id))).div_const _

theorem contDiff_piercedY : ContDiff ℝ ∞ piercedY :=
  contDiff_const.add ((((contDiff_const.sub (contDiff_outerSlide.div_const _)).add
    (contDiff_innerSlide.div_const _)).add (contDiff_exchange.div_const _)).mul
      (contDiff_const.sub (contDiff_innerSlide.div_const _)))

theorem contDiff_crossedUpX : ContDiff ℝ ∞ crossedUpX :=
  contDiff_const.add (contDiff_bump.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

theorem contDiff_crossedUpY : ContDiff ℝ ∞ crossedUpY :=
  contDiff_const.add
    ((contDiff_swap.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).div_const _)

theorem contDiff_crossedDownY : ContDiff ℝ ∞ crossedDownY :=
  contDiff_const.sub
    ((contDiff_swap.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).div_const _)

theorem contDiff_straightenRing (ε : ℝ) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => straightenRing ε z.1 z.2 := by
  have hz : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.2 := by fun_prop
  have hi := contDiff_innerSlide.comp hz
  have he := contDiff_exchange.comp hz
  have hl := contDiff_linkOffset.comp hz
  have hr : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => columnRatio z.2 :=
    ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).sub
      ((contDiff_const.sub (hi.div_const _)).sub (he.div_const _))).div
      ((contDiff_const.add (hi.div_const _)).add (he.div_const _))
      fun z => (columnGap_pos z.2.2.2).ne'
  simp only [Function.comp_def] at hi he hl
  unfold straightenRing
  fun_prop

theorem contDiff_straightenField :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => straightenField z.1 z.2 := by
  have hw : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => swap (128 * z.2.2.2 - 124) :=
    contDiff_swap.comp (by fun_prop)
  have hh : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => smoothStep (11 / 16) (13 / 16) z.2.2.1 :=
    (contDiff_smoothStep _ _).comp (by fun_prop)
  unfold straightenField
  fun_prop

/-- The upward column during the straightening, first coordinate. -/
theorem straightenRing_up (ε t τ : ℝ) : straightenRing ε t (upX ε τ, upY τ, τ) =
    ((1 - t) * upX ε τ + t * crossedUpX τ, (1 - t) * upY τ + t * crossedUpY τ, τ) := by
  rcases le_or_gt τ (250 / 256) with h | h
  · have hr : columnRatio (upX ε τ, upY τ, τ) = 0 := by
      simp [columnRatio, upY, swap_eq_zero (by linarith : 256 * τ - 250 ≤ 4 / 9)]
    simp only [straightenRing, hr]
    simp only [upX, upY, crossedUpX, crossedUpY, Prod.mk.injEq, and_true]
    constructor <;> ring
  · obtain ⟨h1, h2, h3, -⟩ := profiles_high (t := τ) (by linarith)
    simp only [straightenRing, h1, h2, h3, upX, upY, crossedUpX, crossedUpY, Prod.mk.injEq,
      and_true]
    constructor <;> ring

/-- The downward column during the straightening. -/
theorem straightenRing_down (ε t τ : ℝ) : straightenRing ε t (downX τ, downY τ, τ) =
    (downX τ, (1 - t) * downY τ + t * crossedDownY τ, τ) := by
  rcases le_or_gt τ (250 / 256) with h | h
  · have hr : columnRatio (downX τ, downY τ, τ) = 1 := by
      rw [columnRatio, div_eq_one_iff_eq (columnGap_pos τ).ne']
      simp only [downY, columnGap, swap_eq_zero (by linarith : 256 * τ - 250 ≤ 4 / 9)]
      ring
    simp only [straightenRing, hr]
    simp only [downY, crossedDownY, Prod.mk.injEq, and_true]
    constructor <;> ring
  · obtain ⟨h1, h2, h3, -⟩ := profiles_high (t := τ) (by linarith)
    simp only [straightenRing, h1, h2, h3, downY, crossedDownY, Prod.mk.injEq, and_true]
    constructor <;> ring

theorem straightenRing_low (ε t : ℝ) {p : ℝ × ℝ × ℝ}
    (h : p.2.2 ≤ 3 / 4 ∨ (30 + 2 / 3) / 32 ≤ p.2.2) : straightenRing ε t p = p := by
  obtain ⟨h1, h2, h3⟩ : innerSlide p.2.2 = 0 ∧ exchange p.2.2 = 0 ∧ linkOffset p.2.2 = 0 := by
    rcases h with h | h
    · exact ⟨(profiles_low h).1, (profiles_low h).2.1, (profiles_low h).2.2.1⟩
    · exact ⟨(profiles_high h).1, (profiles_high h).2.1, (profiles_high h).2.2.1⟩
  simp [straightenRing, h1, h2, h3]

/-- The framing on the upward column. -/
theorem straightenField_up (ε t τ : ℝ) : straightenField t (upX ε τ, upY τ, τ) =
    (Real.cos (2 * Real.pi * swap (128 * τ - 124)),
      Real.sin (2 * Real.pi * swap (128 * τ - 124)) * ((1 - t) / 4 + t), 0) := by
  rcases le_or_gt τ ((124 + 4 / 9) / 128) with h | h
  · simp [straightenField, swap_eq_zero (by linarith : 128 * τ - 124 ≤ 4 / 9)]
  rcases le_or_gt ((124 + 5 / 9) / 128) τ with h' | h'
  · simp [straightenField, swap_eq_one (by linarith : 5 / 9 ≤ 128 * τ - 124)]
  obtain ⟨h1, h2, -, -⟩ := profiles_high (t := τ) (by linarith)
  have hy : upY τ = 5 / 8 := by
    simp [upY, h1, h2, swap_eq_zero (by linarith : 256 * τ - 250 ≤ 4 / 9)]
  simp [straightenField, hy, smoothStep_of_le (a := (11 / 16 : ℝ)) (b := 13 / 16) (t := 5 / 8)
    (by norm_num) (by norm_num)]

/-- The framing on the downward column. -/
theorem straightenField_down (t τ : ℝ) : straightenField t (downX τ, downY τ, τ) = (1, 0, 0) := by
  rcases le_or_gt τ ((124 + 4 / 9) / 128) with h | h
  · simp [straightenField, swap_eq_zero (by linarith : 128 * τ - 124 ≤ 4 / 9)]
  rcases le_or_gt ((124 + 5 / 9) / 128) τ with h' | h'
  · simp [straightenField, swap_eq_one (by linarith : 5 / 9 ≤ 128 * τ - 124)]
  obtain ⟨h1, -, -, -⟩ := profiles_high (t := τ) (by linarith)
  have hy : downY τ = 7 / 8 := by
    simp [downY, h1, swap_eq_zero (by linarith : 256 * τ - 250 ≤ 4 / 9)]
  simp [straightenField, hy, smoothStep_of_ge (a := (11 / 16 : ℝ)) (b := 13 / 16) (t := 7 / 8)
    (by norm_num) (by norm_num)]

theorem straightenField_flat (t : ℝ) {p : ℝ × ℝ × ℝ}
    (h : p.2.2 ≤ 3 / 4 ∨ 251 / 256 ≤ p.2.2) : straightenField t p = (1, 0, 0) := by
  rcases h with h | h
  · simp [straightenField, swap_eq_zero (by linarith : 128 * p.2.2 - 124 ≤ 4 / 9)]
  · simp [straightenField, swap_eq_one (by linarith : 5 / 9 ≤ 128 * p.2.2 - 124)]

/-- The points of the ring after the straightening. -/
def IsCrossedPoint : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → Prop :=
  IsRingPoint crossedUpX crossedUpY downX crossedDownY highArc

/-- A horizontal vector is nowhere tangent to a graph over the height. -/
theorem independent_horizontal {v : ℝ × ℝ × ℝ} {x y : ℝ} (hv : v.2.2 ≠ 0)
    (h : x ≠ 0 ∨ y ≠ 0) : LinearIndependent ℝ ![v, (x, y, (0 : ℝ))] := by
  rw [LinearIndependent.pair_iff]
  intro a b e
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_zero, add_zero, Prod.fst_zero, Prod.snd_zero] at e
  have ha : a = 0 := (mul_eq_zero.1 e.2.2).resolve_right hv
  rw [ha, zero_mul, zero_add, zero_mul, zero_add] at e
  refine ⟨ha, ?_⟩
  rcases h with h | h
  · exact (mul_eq_zero.1 e.1).resolve_right h
  · exact (mul_eq_zero.1 e.2.1).resolve_right h

theorem hasDerivAt_lowArc (s : ℝ) : HasDerivAt lowArc
    (0, deriv (smoothStep (1 / 3) (2 / 3)) s / 4, -deriv arcHeight s / 4) s :=
  (hasDerivAt_const s _).prodMk
    ((((contDiff_smoothStep _ _).differentiable (by simp) s).hasDerivAt.div_const 4
        |>.const_add _).prodMk
      ((((hasDerivAt_arcHeight s).differentiableAt.hasDerivAt.const_sub 1).div_const 4).const_add
        _))

theorem hasDerivAt_highArc (s : ℝ) : HasDerivAt highArc
    (0, deriv (smoothStep (1 / 3) (2 / 3)) s / 4, deriv arcHeight s / 256) s :=
  (hasDerivAt_const s _).prodMk
    ((((contDiff_smoothStep _ _).differentiable (by simp) s).hasDerivAt.div_const 4
        |>.const_add _).prodMk
      (((hasDerivAt_arcHeight s).differentiableAt.hasDerivAt.div_const 256).const_add _))

theorem deriv_arc_ne_zero (s : ℝ) :
    deriv (smoothStep (1 / 3) (2 / 3)) s ≠ 0 ∨ deriv arcHeight s ≠ 0 := by
  rcases lt_trichotomy s (1 / 2) with h | rfl | h
  · exact Or.inr (deriv_arcHeight_pos h).ne'
  · exact Or.inl (deriv_smoothStep_pos (by norm_num) (by norm_num)).ne'
  · exact Or.inr (deriv_arcHeight_neg h).ne

/-- The first coordinate direction is nowhere tangent to an arc of the ring. -/
theorem independent_arc {v : ℝ × ℝ × ℝ} (h1 : v.1 = 0) (h : v.2 ≠ 0) :
    LinearIndependent ℝ ![v, ((1 : ℝ), (0 : ℝ), (0 : ℝ))] := by
  rw [LinearIndependent.pair_iff]
  intro a b e
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    h1, mul_zero, mul_one, zero_add, add_zero, Prod.fst_zero, Prod.snd_zero] at e
  refine ⟨?_, e.1⟩
  by_contra ha
  exact h (Prod.ext ((mul_eq_zero.1 e.2.1).resolve_left ha) ((mul_eq_zero.1 e.2.2).resolve_left ha))

/-- Where the offset of the strand vanishes it is in front of or behind the upward column. -/
theorem link_cases {τ : ℝ} (h : relOffset τ = 0) :
    linkOffset τ = 1 / 4 ∧ 0 < pierce τ ∨ linkOffset τ = -(1 / 4) ∧ pierce τ < 0 := by
  rcases exchange_cases τ with he | ⟨hlo, hhi, hi, ho, -, -⟩
  · exfalso
    obtain ⟨h1, h2⟩ := outerSlide_mem τ
    obtain ⟨h3, h4⟩ := innerSlide_mem τ
    rw [relOffset, he] at h
    rcases le_or_gt τ (3 / 4) with hl | hl
    · linarith [(profiles_low hl).1]
    rcases le_or_gt ((30 + 2 / 3) / 32) τ with hh | hh
    · linarith [(profiles_high hh).1]
    linarith [outerSlide_top (t := τ) ⟨by linarith, by linarith⟩]
  rw [relOffset, ho, hi] at h
  have he : exchange τ = 1 / 2 := by linarith
  rcases le_or_gt τ ((28 + 5 / 9) / 32) with ha | ha
  · left
    constructor
    · rw [linkOffset, bump_eq_max ⟨by linarith, by linarith⟩,
        bump_eq_zero (Or.inl (by linarith)), sub_zero]
    · rw [pierce, smoothStep_of_ge (by norm_num) (by linarith),
        smoothStep_of_le (by norm_num) (by linarith)]
      linarith
  rcases le_or_gt ((29 + 4 / 9) / 32) τ with hb | hb
  · right
    constructor
    · rw [linkOffset, bump_eq_max (u := 32 * τ - 29) ⟨by linarith, by linarith⟩,
        bump_eq_zero (Or.inr (by linarith)), zero_sub]
    · rw [pierce, smoothStep_of_ge (by norm_num) (by linarith),
        smoothStep_of_le (by norm_num) (by linarith)]
      linarith
  · exfalso
    rw [exchange, swap_eq_one (by linarith), swap_eq_zero (by linarith)] at he
    norm_num at he

theorem straightenStrand_mem (ε : ℝ) (hε : ε = 1 ∨ ε = -1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (τ : ℝ) : straightenStrand ε t τ ∈ openSquare := by
  obtain ⟨a1, a2⟩ := outerSlide_mem τ
  obtain ⟨b1, b2⟩ := innerSlide_mem τ
  obtain ⟨c1, c2⟩ := exchange_mem τ
  obtain ⟨d1, d2⟩ := linkOffset_mem τ
  obtain ⟨e1, e2⟩ := pierce_mem τ
  have hy : 1 / 8 ≤ strandY τ ∧ strandY τ ≤ 3 / 4 := by
    rw [strandY]
    constructor <;> linarith
  have hy' : 1 / 8 ≤ piercedY τ ∧ piercedY τ ≤ 7 / 8 := by
    have hlo : -3 / 8 ≤ relOffset τ := by rw [relOffset]; linarith
    have hhi : relOffset τ ≤ 1 / 2 := by rw [relOffset]; linarith
    rcases exchange_cases τ with he | ⟨-, -, hi, ho, -, -⟩
    · have : relOffset τ ≤ 0 := by rw [relOffset, he]; linarith
      rw [piercedY]
      constructor <;> nlinarith
    · rw [piercedY, hi]
      constructor <;> nlinarith
  have hx : 1 / 4 ≤ strandX ε τ ∧ strandX ε τ ≤ 3 / 4 := by
    rcases hε with rfl | rfl <;> rw [strandX] <;> constructor <;> linarith
  have hx' : 1 / 4 ≤ 1 / 2 + ε * pierce τ ∧ 1 / 2 + ε * pierce τ ≤ 3 / 4 := by
    rcases hε with rfl | rfl <;> constructor <;> linarith
  have h0 : 0 ≤ 1 - t := by linarith [ht.2]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [straightenStrand] <;>
    nlinarith [mul_le_mul_of_nonneg_left hx.1 h0, mul_le_mul_of_nonneg_left hx.2 h0,
      mul_le_mul_of_nonneg_left hx'.1 ht.1, mul_le_mul_of_nonneg_left hx'.2 ht.1,
      mul_le_mul_of_nonneg_left hy.1 h0, mul_le_mul_of_nonneg_left hy.2 h0,
      mul_le_mul_of_nonneg_left hy'.1 ht.1, mul_le_mul_of_nonneg_left hy'.2 ht.1]

/-- **The crossings of the strand with the ring straightened.** -/
theorem isMove_straighten {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    IsMove (straightenStrand ε) (straightenRing ε) straightenField (IsRingElem ε)
      (Framed IsCrossedPoint (straightenField 1)) where
  contDiff_strand := by
    have h1 := (contDiff_strandX ε).comp (contDiff_snd : ContDiff ℝ ∞ fun z : ℝ × ℝ => z.2)
    have h2 := contDiff_strandY.comp (contDiff_snd : ContDiff ℝ ∞ fun z : ℝ × ℝ => z.2)
    have h3 := contDiff_pierce.comp (contDiff_snd : ContDiff ℝ ∞ fun z : ℝ × ℝ => z.2)
    have h4 := contDiff_piercedY.comp (contDiff_snd : ContDiff ℝ ∞ fun z : ℝ × ℝ => z.2)
    simp only [Function.comp_def] at h1 h2 h3 h4
    unfold straightenStrand
    fun_prop
  contDiff_ring := contDiff_straightenRing ε
  contDiff_field := contDiff_straightenField
  strand_rest t τ hτ := by
    obtain ⟨h1, h2, h3, h4, h5⟩ : innerSlide τ = 0 ∧ exchange τ = 0 ∧ linkOffset τ = 0 ∧
        pierce τ = 0 ∧ outerSlide τ = 0 := by
      rcases hτ with h | h
      · obtain ⟨a, b, c, d, -⟩ := profiles_low (t := τ) (by linarith)
        exact ⟨a, b, c, d, by rw [outerSlide, smoothStep_of_le (by norm_num) (by linarith),
          smoothStep_of_le (by norm_num) (by linarith), sub_self]⟩
      · obtain ⟨a, b, c, d⟩ := profiles_high (t := τ) (by linarith)
        exact ⟨a, b, c, d, by rw [outerSlide, smoothStep_of_ge (by norm_num) (by linarith),
          smoothStep_of_ge (by norm_num) (by linarith), sub_self]⟩
    simp only [straightenStrand, strandX, strandY, piercedY, relOffset, h1, h2, h3, h4, h5,
      Prod.mk.injEq]
    constructor <;> ring
  strand_mem t ht τ := straightenStrand_mem ε hε ht τ
  ring_zero p := by simp [straightenRing]
  field_zero p v n h := by
    refine (h.framed (F := straightenField 0) (fun τ _ => ?_)
      (fun τ _ => straightenField_down 0 τ)
      (fun s hs => straightenField_flat 0 (Or.inl (lowArc_box hs).2.2.2))
      fun s hs => straightenField_flat 0 (Or.inr (highArc_box hs).2.2.1)).2
    rw [straightenField_up, upFraming]
    simp [div_eq_mul_inv]
  ring_mem t ht p v n h := by
    rcases (h.framed (F := straightenField 0) (fun τ _ => by
        rw [straightenField_up, upFraming]; simp [div_eq_mul_inv])
      (fun τ _ => straightenField_down 0 τ)
      (fun s hs => straightenField_flat 0 (Or.inl (lowArc_box hs).2.2.2))
      fun s hs => straightenField_flat 0 (Or.inr (highArc_box hs).2.2.1)).1 with
      ⟨τ, hτ, a, -, rfl, -⟩ | ⟨τ, hτ, a, -, rfl, -⟩ | ⟨s, hs, a, -, rfl, -⟩ |
      ⟨s, hs, a, -, rfl, -⟩
    · obtain ⟨b1, b2⟩ := innerSlide_mem τ
      obtain ⟨c1, c2⟩ := exchange_mem τ
      obtain ⟨d1, d2⟩ := linkOffset_mem τ
      obtain ⟨f1, f2⟩ := bump_mem (256 * τ - 250)
      obtain ⟨g1, g2⟩ := swap_mem (256 * τ - 250)
      rw [straightenRing_up]
      have hsw : upX ε τ ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
        rcases le_or_gt τ (250 / 256) with hh | hh
        · rw [upX, bump_eq_zero (u := 256 * τ - 250) (Or.inl (by linarith))]
          rcases hε with rfl | rfl <;> constructor <;> linarith
        · rw [upX, (profiles_high (t := τ) (by linarith)).2.2.1]
          constructor <;> linarith
      have hy : 1 / 8 ≤ upY τ ∧ upY τ ≤ 7 / 8 := by
        rw [upY]
        constructor <;> linarith
      have h0 : 0 ≤ 1 - t := by linarith [ht.2]
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [crossedUpX, crossedUpY] <;>
        nlinarith [mul_le_mul_of_nonneg_left hsw.1 h0, mul_le_mul_of_nonneg_left hsw.2 h0,
          mul_le_mul_of_nonneg_left hy.1 h0, mul_le_mul_of_nonneg_left hy.2 h0, hτ.1, hτ.2, ht.1]
    · obtain ⟨b1, b2⟩ := innerSlide_mem τ
      obtain ⟨f1, f2⟩ := bump_mem (256 * τ - 250)
      obtain ⟨g1, g2⟩ := swap_mem (256 * τ - 250)
      rw [straightenRing_down]
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [downX, downY, crossedDownY] <;>
        nlinarith [hτ.1, hτ.2, ht.1, ht.2]
    · obtain ⟨e1, ⟨e2, e3⟩, e4, e5⟩ := lowArc_box hs
      rw [straightenRing_low _ _ (Or.inl e5)]
      exact ⟨⟨⟨by rw [e1]; norm_num, by rw [e1]; norm_num⟩, by linarith, by linarith⟩,
        by linarith, by linarith⟩
    · obtain ⟨e1, ⟨e2, e3⟩, e4, e5⟩ := highArc_box hs
      rw [straightenRing_low _ _ (Or.inr (by linarith))]
      exact ⟨⟨⟨by rw [e1]; norm_num, by rw [e1]; norm_num⟩, by linarith, by linarith⟩,
        by linarith, by linarith⟩
  ring_injective t ht p v n p' v' n' _ _ e := straightenRing_injective ε ht e
  ring_off_strand t ht p v n h := by
    rcases h with ⟨τ, hτ, a, -, b, -, e, h⟩ | ⟨τ, hτ, a, -, b, -, e, h⟩ |
      ⟨s, hs, a, -, b, -, e, h⟩ | ⟨s, hs, a, -, b, -, e, h⟩ <;>
      simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, -⟩ := h
    · rw [straightenRing_up]
      intro hc
      simp only [straightenStrand, Prod.mk.injEq] at hc
      obtain ⟨hx, hy⟩ := hc
      obtain ⟨g1, g2⟩ := swap_mem (256 * τ - 250)
      have hfac : 0 < 1 - t * (innerSlide τ / 2) := by
        nlinarith [innerSlide_mem τ |>.1, innerSlide_mem τ |>.2, ht.1, ht.2]
      have key : relOffset τ * (1 - t * (innerSlide τ / 2)) = swap (256 * τ - 250) / 4 := by
        simp only [strandY, piercedY, upY, crossedUpY, relOffset] at hy ⊢
        linear_combination hy
      have hf : relOffset τ = 0 := by
        rcases exchange_cases τ with he | ⟨-, -, -, -, -, hs0⟩
        · exfalso
          have : relOffset τ ≤ -1 / 8 + innerSlide τ / 8 - outerSlide τ / 4 := by
            rw [relOffset, he]; linarith
          have ho : outerSlide τ = 1 :=
            outerSlide_top ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
          have : relOffset τ < 0 := by linarith [(innerSlide_mem τ).2]
          nlinarith
        · rw [hs0, zero_div] at key
          exact (mul_eq_zero.1 key).resolve_right hfac.ne'
      obtain ⟨hlo, hhi, -, -, hb0, -⟩ : (28 + 4 / 9) / 32 < τ ∧ τ < (29 + 5 / 9) / 32 ∧
          innerSlide τ = 1 ∧ outerSlide τ = 1 ∧ bump (256 * τ - 250) = 0 ∧
            swap (256 * τ - 250) = 0 := by
        refine (exchange_cases τ).resolve_left fun he => ?_
        rw [relOffset, he] at hf
        linarith [(innerSlide_mem τ).2, outerSlide_top (t := τ) ⟨by linarith [hτ.1],
          by linarith [hτ.2]⟩]
      simp only [strandX, upX, crossedUpX, hb0] at hx
      have hεne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
      have hsum : 2 * (1 - t) * linkOffset τ + t * pierce τ = 0 :=
        mul_left_cancel₀ hεne (by linear_combination hx)
      rcases link_cases hf with ⟨hl, hp⟩ | ⟨hl, hp⟩ <;> rw [hl] at hsum
      · rcases ht.1.eq_or_lt with h0 | h0
        · rw [← h0] at hsum
          norm_num at hsum
        · nlinarith [mul_pos h0 hp, ht.2]
      · rcases ht.1.eq_or_lt with h0 | h0
        · rw [← h0] at hsum
          norm_num at hsum
        · nlinarith [mul_neg_of_pos_of_neg h0 hp, ht.2]
    · rw [straightenRing_down]
      intro hc
      simp only [straightenStrand, Prod.mk.injEq] at hc
      obtain ⟨-, hy⟩ := hc
      obtain ⟨g1, g2⟩ := swap_mem (256 * τ - 250)
      have ho : outerSlide τ = 1 := outerSlide_top ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      obtain ⟨b1, b2⟩ := innerSlide_mem τ
      obtain ⟨c1, c2⟩ := exchange_mem τ
      rcases exchange_cases τ with he | ⟨-, -, hi, -, -, hs0⟩
      · have hrel : relOffset τ ≤ -1 / 4 := by rw [relOffset, he, ho]; linarith
        have hprod : relOffset τ * (1 - innerSlide τ / 2) ≤ -1 / 8 := by
          nlinarith
        simp only [strandY, piercedY, downY, crossedDownY, he, ho] at hy
        rcases ht.1.eq_or_lt with h0 | h0
        · rw [← h0] at hy
          linarith
        · nlinarith [mul_le_mul_of_nonneg_left hprod h0.le, ht.2]
      · simp only [strandY, piercedY, relOffset, downY, crossedDownY, hi, ho, hs0] at hy
        rcases eq_or_lt_of_le c2 with h1 | h1
        · rw [h1] at hy
          nlinarith [ht.1, ht.2]
        · nlinarith [ht.1, ht.2]
    · obtain ⟨e1, ⟨e2, e3⟩, e4, e5⟩ := lowArc_box hs
      rw [straightenRing_low _ _ (Or.inl e5)]
      intro hc
      simp only [straightenStrand, Prod.mk.injEq] at hc
      obtain ⟨h1, h2, -⟩ := profiles_low e5
      simp only [strandY, piercedY, relOffset, h1, h2] at hc
      nlinarith [(outerSlide_mem (lowArc s).2.2).1, ht.1, ht.2]
    · obtain ⟨e1, ⟨e2, e3⟩, e4, e5⟩ := highArc_box hs
      rw [straightenRing_low _ _ (Or.inr (by linarith))]
      intro hc
      simp only [straightenStrand, Prod.mk.injEq] at hc
      obtain ⟨h1, h2, -⟩ := profiles_high (t := (highArc s).2.2) (by linarith)
      simp only [strandY, piercedY, relOffset, h1, h2] at hc
      nlinarith [(outerSlide_mem (highArc s).2.2).1, ht.1, ht.2]
  independent t ht p v n h := by
    have hpt := (h.framed (F := straightenField 0) (fun τ _ => by
        rw [straightenField_up, upFraming]; simp [div_eq_mul_inv])
      (fun τ _ => straightenField_down 0 τ)
      (fun s hs => straightenField_flat 0 (Or.inl (lowArc_box hs).2.2.2))
      fun s hs => straightenField_flat 0 (Or.inr (highArc_box hs).2.2.1)).1
    have hg : Differentiable ℝ (straightenRing ε t) :=
      ((contDiff_straightenRing ε).comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp)
    have hz : ∀ q w : ℝ × ℝ × ℝ, (fderiv ℝ (straightenRing ε t) q w).2.2 = w.2.2 := by
      intro q w
      have hd := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp q (hg q).hasFDerivAt
      have he : ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) :
          ℝ × ℝ × ℝ → ℝ) ∘ straightenRing ε t = fun q => q.2.2 := rfl
      rw [he] at hd
      have := congrArg (fun L : ℝ × ℝ × ℝ →L[ℝ] ℝ => L w)
        (hd.unique (hasFDerivAt_snd.snd))
      simpa using this
    rcases hpt with ⟨τ, -, a, ha, rfl, rfl⟩ | ⟨τ, -, a, ha, rfl, rfl⟩ | ⟨s, hs, a, ha, rfl, rfl⟩ |
      ⟨s, hs, a, ha, rfl, rfl⟩
    · rw [straightenField_up]
      refine independent_horizontal (by rw [hz]; simp [ha.ne']) ?_
      by_contra hne
      simp only [not_or, not_not] at hne
      have h0 : Real.sin (2 * Real.pi * swap (128 * τ - 124)) = 0 :=
        (mul_eq_zero.1 hne.2).resolve_right (by linarith [ht.1, ht.2] : (1 - t) / 4 + t ≠ 0)
      have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * swap (128 * τ - 124))
      rw [h0, hne.1] at h1
      norm_num at h1
    · rw [straightenField_down]
      exact independent_horizontal (by rw [hz]; simp [ha.ne']) (Or.inl one_ne_zero)
    · obtain ⟨-, -, e4, e5⟩ := lowArc_box hs
      rw [straightenField_flat _ (Or.inl e5), map_smul,
        fderiv_of_eqOn zero_lt_one (fun u => (hasDerivAt_lowArc u).differentiableAt)
          (fun u => (hasDerivAt_lowArc u).differentiableAt) hg
          (fun u hu => straightenRing_low ε t (Or.inl (lowArc_box hu).2.2.2)) hs]
      refine independent_arc (by simp [(hasDerivAt_lowArc s).deriv]) ?_
      simp only [(hasDerivAt_lowArc s).deriv, Prod.smul_mk, smul_eq_mul, ne_eq, Prod.mk_eq_zero,
        not_and_or]
      rcases deriv_arc_ne_zero s with h | h
      · exact Or.inl (mul_ne_zero (by linarith) (div_ne_zero h (by norm_num)))
      · exact Or.inr (mul_ne_zero (by linarith) (div_ne_zero (neg_ne_zero.2 h) (by norm_num)))
    · obtain ⟨-, -, e4, e5⟩ := highArc_box hs
      rw [straightenField_flat _ (Or.inr e4), map_smul,
        fderiv_of_eqOn zero_lt_one (fun u => (hasDerivAt_highArc u).differentiableAt)
          (fun u => (hasDerivAt_highArc u).differentiableAt) hg
          (fun u hu => straightenRing_low ε t (Or.inr (by linarith [(highArc_box hu).2.2.1]))) hs]
      refine independent_arc (by simp [(hasDerivAt_highArc s).deriv]) ?_
      simp only [(hasDerivAt_highArc s).deriv, Prod.smul_mk, smul_eq_mul, ne_eq, Prod.mk_eq_zero,
        not_and_or]
      rcases deriv_arc_ne_zero s with h | h
      · exact Or.inl (mul_ne_zero (by linarith) (div_ne_zero h (by norm_num)))
      · exact Or.inr (mul_ne_zero (by linarith) (div_ne_zero h (by norm_num)))
  arrive p v n h := by
    have hpt := (h.framed (F := straightenField 0) (fun τ _ => by
        rw [straightenField_up, upFraming]; simp [div_eq_mul_inv])
      (fun τ _ => straightenField_down 0 τ)
      (fun s hs => straightenField_flat 0 (Or.inl (lowArc_box hs).2.2.2))
      fun s hs => straightenField_flat 0 (Or.inr (highArc_box hs).2.2.1)).1
    have hg : Differentiable ℝ (straightenRing ε 1) :=
      ((contDiff_straightenRing ε).comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp)
    refine framed_self (hpt.map hg ((contDiff_upX ε).differentiable (by simp))
      (contDiff_upY.differentiable (by simp)) (contDiff_downX.differentiable (by simp))
      (contDiff_downY.differentiable (by simp)) (contDiff_crossedUpX.differentiable (by simp))
      (contDiff_crossedUpY.differentiable (by simp)) (contDiff_downX.differentiable (by simp))
      (contDiff_crossedDownY.differentiable (by simp))
      (fun u => (hasDerivAt_highArc u).differentiableAt)
      (fun u => (hasDerivAt_highArc u).differentiableAt)
      (fun u => (hasDerivAt_lowArc u).differentiableAt)
      (fun τ _ => by simp [straightenRing_up]) (fun τ _ => by simp [straightenRing_down])
      (fun u hu => straightenRing_low ε 1 (Or.inl (lowArc_box hu).2.2.2))
      fun u hu => straightenRing_low ε 1 (Or.inr (by linarith [(highArc_box hu).2.2.1]))) ?_
    -- the end field at the moved point is the field at the point
    rcases hpt with ⟨τ, -, a, -, rfl, -⟩ | ⟨τ, -, a, -, rfl, -⟩ | ⟨s, hs, a, -, rfl, -⟩ |
      ⟨s, hs, a, -, rfl, -⟩
    · rw [straightenRing_up]
      rcases le_or_gt τ ((124 + 4 / 9) / 128) with h | h
      · simp [straightenField, swap_eq_zero (by linarith : 128 * τ - 124 ≤ 4 / 9)]
      rcases le_or_gt ((124 + 5 / 9) / 128) τ with h' | h'
      · simp [straightenField, swap_eq_one (by linarith : 5 / 9 ≤ 128 * τ - 124)]
      obtain ⟨h1, h2, -, -⟩ := profiles_high (t := τ) (by linarith)
      simp [straightenField, upY, crossedUpY, h1, h2]
    · rw [straightenRing_down, straightenField_down]
      rcases le_or_gt τ ((124 + 4 / 9) / 128) with h | h
      · simp [straightenField, swap_eq_zero (by linarith : 128 * τ - 124 ≤ 4 / 9)]
      rcases le_or_gt ((124 + 5 / 9) / 128) τ with h' | h'
      · simp [straightenField, swap_eq_one (by linarith : 5 / 9 ≤ 128 * τ - 124)]
      simp [straightenField, crossedDownY, swap_eq_zero (by linarith : 256 * τ - 250 ≤ 4 / 9),
        smoothStep_of_ge (a := (11 / 16 : ℝ)) (b := 13 / 16) (t := 7 / 8) (by norm_num)
          (by norm_num)]
    · rw [straightenRing_low _ _ (Or.inl (lowArc_box hs).2.2.2)]
    · rw [straightenRing_low _ _ (Or.inr (by linarith [(highArc_box hs).2.2.1]))]

end RibbonDiagramB.HopfRing

end
