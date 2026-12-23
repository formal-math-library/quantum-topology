/-
The plane ring of an open Hopf link shrunk to a small horizontal circle.
-/
import Canon.Lemmas.CGP.HopfRingTurn
import Canon.Lemmas.RibbonDiagram.UnknotLoop.Regularity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Shrinking the ring

The last moves of an open Hopf link: the framing of the plane ring is unwound, the ring is shrunk
along the rays from the point where the strand goes through its plane to a small circle, the
circle is tilted to be horizontal, and the strand is pulled straight with the circle.

## Main results

* `RibbonDiagramB.HopfRing.isMove_unwind`, `RibbonDiagramB.HopfRing.isMove_shrink`,
  `RibbonDiagramB.HopfRing.isMove_tilt`, `RibbonDiagramB.HopfRing.isMove_centre`: the moves.
-/

open Set RibbonGraphB Filter Topology
open scoped ContDiff

noncomputable section

namespace RibbonDiagramB.HopfRing

/-! ### The plane ring -/

/-- The signed area swept by the velocity `v` about the point `(1 / 2, 3 / 4, 29 / 32)`. -/
def sweep (p v : ℝ × ℝ × ℝ) : ℝ :=
  (p.2.1 - 3 / 4) * v.2.2 - (p.2.2 - 29 / 32) * v.2.1

theorem mirroredArc_box {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (mirroredArc s).1 = 1 / 2 ∧
    (mirroredArc s).2.1 ∈ Icc (5 / 8 : ℝ) (7 / 8) ∧
      (mirroredArc s).2.2 ∈ Icc (251 / 256 : ℝ) (503 / 512) := by
  have h1 := arcHeight_nonneg hs
  have h2 := arcHeight_le_half s
  have h3 := smoothStep_nonneg (1 / 3) (2 / 3) s
  have h4 := smoothStep_le_one (1 / 3) (2 / 3) s
  refine ⟨rfl, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [mirroredArc] <;> linarith

theorem IsStadiumPoint.mem_box {p v : ℝ × ℝ × ℝ} (h : IsStadiumPoint p v) :
    p.1 = 1 / 2 ∧ p.2.1 ∈ Icc (5 / 8 : ℝ) (7 / 8) ∧ p.2.2 ∈ Icc (5 / 8 : ℝ) (503 / 512) ∧
      v.1 = 0 := by
  rcases h with ⟨τ, hτ, a, -, rfl, rfl⟩ | ⟨τ, hτ, a, -, rfl, rfl⟩ | ⟨s, hs, a, -, rfl, rfl⟩ |
    ⟨s, hs, a, -, rfl, rfl⟩
  · exact ⟨rfl, by norm_num, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, by simp⟩
  · exact ⟨rfl, by norm_num, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, by simp⟩
  · obtain ⟨e1, e2, e4, e5⟩ := lowArc_box hs
    exact ⟨e1, e2, ⟨e4, by linarith⟩, by simp [(hasDerivAt_lowArc s).deriv]⟩
  · obtain ⟨e1, e2, e4, e5⟩ := mirroredArc_box hs
    exact ⟨e1, e2, ⟨by linarith, e5⟩, by simp [(hasDerivAt_mirroredArc s).deriv]⟩

/-- The integrand of the swept area on an arc of depth `k` at the distance `c`. -/
theorem arc_sweep_pos {c k : ℝ} (hc : 0 < c) (hk : 0 < k) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < (1 - 2 * smoothStep (1 / 3) (2 / 3) s) * (k * deriv arcHeight s) +
      2 * (c + k * arcHeight s) * deriv (smoothStep (1 / 3) (2 / 3)) s := by
  have hH : 0 < c + k * arcHeight s := by nlinarith [arcHeight_nonneg hs]
  have hS := deriv_smoothStep_nonneg (show (1 : ℝ) / 3 < 2 / 3 by norm_num) s
  obtain ⟨h1, h2⟩ := UnknotLoop.width_mul_deriv_nonneg s
  rcases eq_or_ne s (1 / 2) with rfl | hne
  · rw [deriv_arcHeight_half]
    nlinarith [mul_pos hH UnknotLoop.smoothStep_third_half_deriv]
  · nlinarith [mul_pos hk (h2 hne), mul_nonneg hH.le hS]

/-- **The plane ring runs in one sense about the piercing point.** -/
theorem IsStadiumPoint.sweep_neg {p v : ℝ × ℝ × ℝ} (h : IsStadiumPoint p v) : sweep p v < 0 := by
  rcases h with ⟨τ, hτ, a, ha, rfl, rfl⟩ | ⟨τ, hτ, a, ha, rfl, rfl⟩ | ⟨s, hs, a, ha, rfl, rfl⟩ |
    ⟨s, hs, a, ha, rfl, rfl⟩
  · simp [sweep]
    linarith
  · simp [sweep]
    linarith
  · have := mul_pos ha (arc_sweep_pos (c := 5 / 32) (k := 1 / 4) (by norm_num) (by norm_num) hs)
    simp only [sweep, (hasDerivAt_lowArc s).deriv, Prod.smul_mk, smul_eq_mul, lowArc]
    nlinarith
  · have := mul_pos ha (arc_sweep_pos (c := 19 / 256) (k := 1 / 256) (by norm_num) (by norm_num) hs)
    simp only [sweep, (hasDerivAt_mirroredArc s).deriv, Prod.smul_mk, smul_eq_mul, mirroredArc]
    nlinarith

theorem IsStadiumPoint.ne_centre {p v : ℝ × ℝ × ℝ} (h : IsStadiumPoint p v) :
    p.2.1 ≠ 3 / 4 ∨ p.2.2 ≠ 29 / 32 := by
  by_contra hc
  simp only [not_or, not_not] at hc
  have := h.sweep_neg
  simp [sweep, hc.1, hc.2] at this

/-- The plane ring keeps away from the piercing point. -/
theorem IsStadiumPoint.le_dist_sq {p v : ℝ × ℝ × ℝ} (h : IsStadiumPoint p v) :
    1 / 256 ≤ (p.2.1 - 3 / 4) ^ 2 + (p.2.2 - 29 / 32) ^ 2 := by
  rcases h with ⟨τ, hτ, a, -, rfl, -⟩ | ⟨τ, hτ, a, -, rfl, -⟩ | ⟨s, hs, a, -, rfl, -⟩ |
    ⟨s, hs, a, -, rfl, -⟩
  · nlinarith [sq_nonneg (τ - 29 / 32)]
  · nlinarith [sq_nonneg (τ - 29 / 32)]
  · obtain ⟨-, -, -, e5⟩ := lowArc_box hs
    nlinarith [sq_nonneg ((lowArc s).2.1 - 3 / 4)]
  · obtain ⟨-, -, e4, -⟩ := mirroredArc_box hs
    nlinarith [sq_nonneg ((mirroredArc s).2.1 - 3 / 4)]

/-- A ray of a low or high arc is met by its parameter only. -/
theorem arc_ray_injective {c k : ℝ} (hc : 0 < c) (hk : 0 < k) {s s' μ : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (hu : 1 - 2 * smoothStep (1 / 3) (2 / 3) s' = μ * (1 - 2 * smoothStep (1 / 3) (2 / 3) s))
    (hw : c + k * arcHeight s' = μ * (c + k * arcHeight s)) : s = s' := by
  set φ := fun s => (1 - 2 * smoothStep (1 / 3) (2 / 3) s) / (c + k * arcHeight s) with hφ
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < c + k * arcHeight u := fun u hu' => by
    nlinarith [arcHeight_nonneg hu']
  have hd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt φ
      (((-(2 * deriv (smoothStep (1 / 3) (2 / 3)) u)) * (c + k * arcHeight u) -
        (1 - 2 * smoothStep (1 / 3) (2 / 3) u) * (k * deriv arcHeight u)) /
          (c + k * arcHeight u) ^ 2) u := fun u hu' =>
    (((((contDiff_smoothStep (1 / 3) (2 / 3)).differentiable (by simp) u).hasDerivAt.const_mul
      2).const_sub 1)).div
      (((hasDerivAt_arcHeight u).differentiableAt.hasDerivAt.const_mul k).const_add c)
      (hpos u hu').ne'
  have hanti : StrictAntiOn φ (Icc (0 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun u hu' => (hd u hu').continuousAt.continuousWithinAt) fun u hu' => ?_
    rw [interior_Icc] at hu'
    rw [(hd u (Ioo_subset_Icc_self hu')).deriv]
    refine div_neg_of_neg_of_pos ?_ (pow_pos (hpos u (Ioo_subset_Icc_self hu')) 2)
    linarith [arc_sweep_pos hc hk (Ioo_subset_Icc_self hu')]
  refine hanti.injOn hs hs' ?_
  simp only [hφ]
  rw [div_eq_div_iff (hpos s hs).ne' (hpos s' hs').ne']
  linear_combination (1 - 2 * smoothStep (1 / 3) (2 / 3) s) * hw -
    (c + k * arcHeight s) * hu

/-- The places of the plane ring: a column, the lower arc or the upper arc. -/
theorem IsStadiumPoint.place {p v : ℝ × ℝ × ℝ} (h : IsStadiumPoint p v) :
    (p.2.1 - 3 / 4) ^ 2 = (1 / 8) ^ 2 ∧
        p.2.2 - 29 / 32 ∈ Icc (-(5 / 32) : ℝ) (19 / 256) ∨
      (∃ s ∈ Icc (0 : ℝ) 1, p = lowArc s) ∨ ∃ s ∈ Icc (0 : ℝ) 1, p = mirroredArc s := by
  rcases h with ⟨τ, hτ, a, -, rfl, -⟩ | ⟨τ, hτ, a, -, rfl, -⟩ | ⟨s, hs, a, -, rfl, -⟩ |
    ⟨s, hs, a, -, rfl, -⟩
  · exact Or.inl ⟨by norm_num, by linarith [hτ.1], by linarith [hτ.2]⟩
  · exact Or.inl ⟨by norm_num, by linarith [hτ.1], by linarith [hτ.2]⟩
  · exact Or.inr (Or.inl ⟨s, hs, rfl⟩)
  · exact Or.inr (Or.inr ⟨s, hs, rfl⟩)

/-- A point of the ring is at most `1 / 8` across from the centre. -/
theorem IsStadiumPoint.sq_le {p v : ℝ × ℝ × ℝ} (h : IsStadiumPoint p v) :
    (p.2.1 - 3 / 4) ^ 2 ≤ (1 / 8) ^ 2 := by
  obtain ⟨-, ⟨h1, h2⟩, -, -⟩ := h.mem_box
  nlinarith

/-- **Every ray from the piercing point meets the plane ring once.** -/
theorem IsStadiumPoint.ray {p v q w : ℝ × ℝ × ℝ} (hp : IsStadiumPoint p v)
    (hq : IsStadiumPoint q w) {μ : ℝ} (hμ : 0 < μ) (hy : q.2.1 - 3 / 4 = μ * (p.2.1 - 3 / 4))
    (hz : q.2.2 - 29 / 32 = μ * (p.2.2 - 29 / 32)) : p = q := by
  suffices μ = 1 by
    subst this
    exact Prod.ext (hp.mem_box.1.trans hq.mem_box.1.symm)
      (Prod.ext (by linarith) (by linarith))
  wlog hle : μ ≤ 1 generalizing p v q w μ
  · have := this hq hp (inv_pos.2 hμ) (by rw [hy]; field_simp) (by rw [hz]; field_simp)
      (inv_le_one_of_one_le₀ (le_of_not_ge hle))
    simpa using this
  by_contra hne
  have hlt : μ < 1 := lt_of_le_of_ne hle hne
  have hsq : (q.2.1 - 3 / 4) ^ 2 = μ ^ 2 * (p.2.1 - 3 / 4) ^ 2 := by rw [hy]; ring
  have hμ2 : μ ^ 2 < 1 := by nlinarith
  rcases hq.place with ⟨e, -, -⟩ | ⟨s', hs', rfl⟩ | ⟨s', hs', rfl⟩
  · rw [e] at hsq
    nlinarith [hp.sq_le, sq_nonneg (p.2.1 - 3 / 4)]
  · -- the lower arc
    have hb := (lowArc_box hs').2.2.2
    rcases hp.place with ⟨-, e1, e2⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · nlinarith
    · have := arc_ray_injective (c := 5 / 32) (k := 1 / 4) (by norm_num) (by norm_num) hs hs'
        (μ := μ) (by simp only [lowArc] at hy; linarith) (by simp only [lowArc] at hz; linarith)
      subst this
      exact hne (mul_right_cancel₀ (sub_neg.2 (show (lowArc s).2.2 < 29 / 32 by linarith)).ne
        (by linarith))
    · have := (mirroredArc_box hs).2.2.1
      nlinarith
  · -- the upper arc
    have hb := (mirroredArc_box hs').2.2.1
    rcases hp.place with ⟨-, e1, e2⟩ | ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · nlinarith
    · have := (lowArc_box hs).2.2.2
      nlinarith
    · have := arc_ray_injective (c := 19 / 256) (k := 1 / 256) (by norm_num) (by norm_num) hs hs'
        (μ := μ) (by simp only [mirroredArc] at hy; linarith)
        (by simp only [mirroredArc] at hz; linarith)
      subst this
      exact hne (mul_right_cancel₀
        (sub_pos.2 (show 29 / 32 < (mirroredArc s).2.2 by linarith)).ne' (by linarith))

/-- The strand meets the plane of the ring on its side `y ≥ 5 / 8` at one point only. -/
theorem strand_disc {τ : ℝ} (hx : pierce τ = 0) (hy : 5 / 8 ≤ piercedY τ) :
    τ = 29 / 32 ∧ piercedY τ = 3 / 4 := by
  obtain ⟨hi0, hi1⟩ := innerSlide_mem τ
  have hrel : 0 ≤ relOffset τ := by
    by_contra hneg
    rw [piercedY] at hy
    nlinarith [mul_neg_of_neg_of_pos (not_le.1 hneg)
      (show 0 < 1 - innerSlide τ / 2 by linarith)]
  rcases exchange_cases τ with he | ⟨hlo, hhi, hi, ho, -, -⟩
  · exfalso
    rw [relOffset, he] at hrel
    obtain ⟨h1, -⟩ := outerSlide_mem τ
    rcases le_or_gt τ (3 / 4) with hl | hl
    · linarith [(profiles_low hl).1]
    rcases le_or_gt ((30 + 2 / 3) / 32) τ with hh | hh
    · linarith [(profiles_high hh).1]
    linarith [outerSlide_top (t := τ) ⟨by linarith, by linarith⟩]
  rw [pierce, smoothStep_of_ge (by norm_num) (by linarith),
    smoothStep_of_le (by norm_num) (by linarith)] at hx
  have hτ : τ = 29 / 32 := by linarith
  subst hτ
  rw [piercedY, relOffset, hi, ho, exchange, swap_eq_one (by norm_num), swap_eq_zero (by norm_num)]
  norm_num

theorem ne_strand {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {p : ℝ × ℝ × ℝ} (hx : p.1 = 1 / 2)
    (hy : 5 / 8 ≤ p.2.1) (hne : p.2.1 ≠ 3 / 4 ∨ p.2.2 ≠ 29 / 32) :
    straightenStrand ε 1 p.2.2 ≠ (p.1, p.2.1) := by
  rw [straightenStrand_one]
  intro h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hεne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨e1, e2⟩ := strand_disc (mul_left_cancel₀ hεne (by linarith : ε * pierce p.2.2 = ε * 0))
    (by linarith)
  rcases hne with hne | hne
  · exact hne (by linarith)
  · exact hne e1

theorem strand_moveless {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ => straightenStrand ε 1 z.2) ∧
      (∀ τ, τ ≤ 0 ∨ 1 ≤ τ → straightenStrand ε 1 τ = (1 / 2, 1 / 2)) ∧
        ∀ τ, straightenStrand ε 1 τ ∈ openSquare :=
  ⟨(isMove_turn hε).contDiff_strand, fun τ h => (isMove_straighten hε).strand_rest 1 τ h,
    fun τ => straightenStrand_mem ε hε (by simp) τ⟩

/-! ### Unwinding the framing -/

/-- The angle of the framing of the plane ring in its normal plane. -/
def normalAngle (p : ℝ × ℝ × ℝ) : ℝ :=
  -turnAngle p.2.2 + (1 - smoothStep (11 / 16) (13 / 16) p.2.1) *
    (2 * turnAngle p.2.2 - 2 * Real.pi * swap (128 * p.2.2 - 124))

/-- The framing of the plane ring on its way to the constant `(-ε, 0, 0)`. -/
def unwindField (ε t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos ((1 - t) * normalAngle p + t * (Real.pi * (1 + ε) / 2)),
    8 * Real.sin ((1 - t) * normalAngle p + t * (Real.pi * (1 + ε) / 2)) * (p.2.1 - 3 / 4),
    8 * Real.sin ((1 - t) * normalAngle p + t * (Real.pi * (1 + ε) / 2)) * (p.2.2 - 29 / 32))

theorem contDiff_unwindField (ε : ℝ) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => unwindField ε z.1 z.2 := by
  have h1 := contDiff_turnAngle.comp
    (show ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.2 by fun_prop)
  have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => swap (128 * z.2.2.2 - 124) :=
    contDiff_swap.comp (by fun_prop)
  have h3 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => smoothStep (11 / 16) (13 / 16) z.2.2.1 :=
    (contDiff_smoothStep _ _).comp (by fun_prop)
  simp only [Function.comp_def] at h1
  unfold unwindField normalAngle
  fun_prop

/-- On the plane ring the turned framing is the rotated first direction, up to the velocity. -/
theorem turnField_eq_unwindField (ε : ℝ) {p v : ℝ × ℝ × ℝ} (h : IsStadiumPoint p v) :
    ∃ c : ℝ, turnField 1 p = unwindField ε 0 p + c • v := by
  rcases h with ⟨τ, -, a, ha, rfl, rfl⟩ | ⟨τ, -, a, ha, rfl, rfl⟩ |
    ⟨s, hs, a, ha, rfl, rfl⟩ | ⟨s, hs, a, ha, rfl, rfl⟩
  · refine ⟨-(8 * Real.sin (turnAngle τ - 2 * Real.pi * swap (128 * τ - 124)) *
      (τ - 29 / 32)) / a, ?_⟩
    have hh : smoothStep (11 / 16 : ℝ) (13 / 16) (5 / 8) = 0 :=
      smoothStep_of_le (by norm_num) (by norm_num)
    simp only [turnField, straightenField, unwindField, normalAngle, hh, turnPhase_one,
      deriv_const, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq, one_mul, sub_zero,
      zero_mul, add_zero, sub_self, zero_div, mul_one, zero_add]
    rw [show -turnAngle τ + (2 * turnAngle τ - 2 * Real.pi * swap (128 * τ - 124)) =
      turnAngle τ - 2 * Real.pi * swap (128 * τ - 124) by ring, Real.cos_sub, Real.sin_sub]
    refine ⟨by ring, by ring, ?_⟩
    field_simp
    ring
  · refine ⟨8 * Real.sin (-turnAngle τ) * (τ - 29 / 32) / a, ?_⟩
    have hh : smoothStep (11 / 16 : ℝ) (13 / 16) (7 / 8) = 1 :=
      smoothStep_of_ge (by norm_num) (by norm_num)
    simp only [turnField, straightenField, unwindField, normalAngle, hh, turnPhase_one,
      deriv_const, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq, one_mul, sub_zero,
      zero_mul, add_zero, sub_self, zero_div, mul_one, zero_add, Real.cos_neg, Real.sin_neg,
      mul_zero]
    refine ⟨trivial, by ring, ?_⟩
    field_simp
    ring
  · obtain ⟨-, -, -, e5⟩ := lowArc_box hs
    refine ⟨0, ?_⟩
    have hs0 := swap_eq_zero (u := 128 * (lowArc s).2.2 - 124) (by linarith)
    have ha0 := (turn_low (z := (lowArc s).2.2) (by linarith) 1).2.2
    simp [turnField, straightenField, unwindField, normalAngle, hs0, ha0]
  · obtain ⟨-, -, e4, -⟩ := mirroredArc_box hs
    refine ⟨0, ?_⟩
    have hs1 := swap_eq_one (u := 128 * (mirroredArc s).2.2 - 124) (by linarith)
    have ha1 := (turn_high (z := (mirroredArc s).2.2) (by linarith) 1).2.2
    simp [turnField, straightenField, unwindField, normalAngle, hs1, ha1, turnPhase_one]

/-- A vector of the normal circle is nowhere tangent to the plane ring. -/
theorem independent_normal {p v : ℝ × ℝ × ℝ} (hv : v.1 = 0) (h : sweep p v ≠ 0) (A : ℝ) :
    LinearIndependent ℝ ![v, (Real.cos A, 8 * Real.sin A * (p.2.1 - 3 / 4),
      8 * Real.sin A * (p.2.2 - 29 / 32))] := by
  rw [LinearIndependent.pair_iff]
  intro a b e
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    hv, mul_zero, zero_add, Prod.fst_zero, Prod.snd_zero] at e
  obtain ⟨e1, e2, e3⟩ := e
  have hs : b * Real.sin A = 0 := by
    have : b * Real.sin A * (8 * sweep p v) = 0 := by
      rw [sweep]
      linear_combination v.2.2 * e2 - v.2.1 * e3
    exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero (by norm_num) h)
  have hb : b = 0 := by
    linear_combination Real.cos A * e1 + Real.sin A * hs - b * Real.sin_sq_add_cos_sq A
  refine ⟨?_, hb⟩
  by_contra ha
  rw [hb, zero_mul, add_zero] at e2 e3
  exact h (by simp [sweep, (mul_eq_zero.1 e2).resolve_left ha, (mul_eq_zero.1 e3).resolve_left ha])

/-- **The framing of the plane ring unwound.** -/
theorem isMove_unwind {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    IsMove (fun _ => straightenStrand ε 1) (fun _ p => p) (unwindField ε)
      (Framed IsStadiumPoint (turnField 1)) (Framed IsStadiumPoint fun _ => (-ε, 0, 0)) where
  contDiff_strand := (strand_moveless hε).1
  contDiff_ring := contDiff_snd
  contDiff_field := contDiff_unwindField ε
  strand_rest _ := (strand_moveless hε).2.1
  strand_mem _ _ := (strand_moveless hε).2.2
  ring_zero _ := rfl
  field_zero p v n h := by
    obtain ⟨hp, b, hb, e, rfl⟩ := h
    obtain ⟨c, hc⟩ := turnField_eq_unwindField ε hp
    exact ⟨b, hb, b * c + e, by rw [hc, smul_add, smul_smul, add_smul, add_assoc]⟩
  ring_mem _ _ p v n h := by
    obtain ⟨hx, ⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := h.1.mem_box
    exact ⟨⟨⟨by rw [hx]; norm_num, by rw [hx]; norm_num⟩, by linarith, by linarith⟩,
      by linarith, by linarith⟩
  ring_injective _ _ _ _ _ _ _ _ _ _ e := e
  ring_off_strand _ _ p v n h := ne_strand hε h.1.mem_box.1 h.1.mem_box.2.1.1 h.1.ne_centre
  independent t _ p v n h := by
    simp only [show fderiv ℝ (fun q : ℝ × ℝ × ℝ => q) p = ContinuousLinearMap.id ℝ _ from fderiv_id,
      ContinuousLinearMap.id_apply]
    exact independent_normal h.1.mem_box.2.2.2 h.1.sweep_neg.ne _
  arrive p v n h := by
    simp only [show fderiv ℝ (fun q : ℝ × ℝ × ℝ => q) p = ContinuousLinearMap.id ℝ _ from fderiv_id,
      ContinuousLinearMap.id_apply]
    refine framed_self h.1 ?_
    rcases hε with rfl | rfl <;> simp [unwindField, show (1 : ℝ) + 1 = 2 by norm_num]

/-! ### Shrinking -/

/-- The distance from the piercing point, kept away from zero. -/
def centreDist (p : ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt (UnknotLoop.guard (1 / 512) ((p.2.1 - 3 / 4) ^ 2 + (p.2.2 - 29 / 32) ^ 2))

/-- The factor by which the ray through a point shrinks. -/
def shrinkFactor (r t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  1 - t + t * (r / centreDist p)

/-- The ring while it shrinks along the rays to the radius `r`. -/
def shrinkRing (r t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, 3 / 4 + shrinkFactor r t p * (p.2.1 - 3 / 4),
    29 / 32 + shrinkFactor r t p * (p.2.2 - 29 / 32))

/-- The point `p` lies on the circle of radius `r` about the piercing point in the plane of the
ring and `v` is its direction there, from above to the side `y > 3 / 4`. -/
def IsUprightCircle (r : ℝ) (p v : ℝ × ℝ × ℝ) : Prop :=
  ∃ θ : ℝ, ∃ a > (0 : ℝ), p = (1 / 2, 3 / 4 + r * Real.sin θ, 29 / 32 + r * Real.cos θ) ∧
    v = a • ((0 : ℝ), Real.cos θ, -Real.sin θ)

theorem guard_dist_pos (p : ℝ × ℝ × ℝ) :
    0 < UnknotLoop.guard (1 / 512) ((p.2.1 - 3 / 4) ^ 2 + (p.2.2 - 29 / 32) ^ 2) :=
  UnknotLoop.guard_pos (by norm_num) (by positivity)

theorem contDiff_shrinkFactor (r : ℝ) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => shrinkFactor r z.1 z.2 := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => centreDist z.2 :=
    ((UnknotLoop.contDiff_guard _).comp (by fun_prop)).sqrt fun z => (guard_dist_pos z.2).ne'
  exact (contDiff_const.sub contDiff_fst).add
    (contDiff_fst.mul (contDiff_const.div h1 fun z => (Real.sqrt_pos.2 (guard_dist_pos z.2)).ne'))

theorem contDiff_shrinkRing (r : ℝ) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => shrinkRing r z.1 z.2 := by
  have := contDiff_shrinkFactor r
  unfold shrinkRing
  fun_prop

theorem IsStadiumPoint.centreDist_eq {p v : ℝ × ℝ × ℝ} (h : IsStadiumPoint p v) :
    centreDist p ^ 2 = (p.2.1 - 3 / 4) ^ 2 + (p.2.2 - 29 / 32) ^ 2 ∧ 1 / 16 ≤ centreDist p := by
  have hd := h.le_dist_sq
  rw [centreDist, UnknotLoop.guard_eq (by norm_num) (by linarith)]
  refine ⟨Real.sq_sqrt (by linarith), ?_⟩
  rw [show (1 / 16 : ℝ) = Real.sqrt ((1 / 16) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_le_sqrt (by linarith)

theorem shrinkFactor_mem {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1 / 256)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {p v : ℝ × ℝ × ℝ} (h : IsStadiumPoint p v) :
    0 < shrinkFactor r t p ∧ shrinkFactor r t p ≤ 1 := by
  obtain ⟨-, hρ⟩ := h.centreDist_eq
  have hd : 0 < r / centreDist p := div_pos hr.1 (by linarith)
  have hd1 : r / centreDist p ≤ 1 := (div_le_one (by linarith)).2 (by linarith [hr.2])
  rw [shrinkFactor]
  constructor
  · rcases ht.1.eq_or_lt with h0 | h0
    · simp [← h0]
    · nlinarith [mul_pos h0 hd, ht.2]
  · nlinarith [mul_le_mul_of_nonneg_left hd1 ht.1]

/-- The swept area scales by the square of the factor. -/
theorem sweep_shrinkRing (r t : ℝ) (p v : ℝ × ℝ × ℝ) :
    (fderiv ℝ (shrinkRing r t) p v).1 = v.1 ∧
      sweep (shrinkRing r t p) (fderiv ℝ (shrinkRing r t) p v) =
        shrinkFactor r t p ^ 2 * sweep p v := by
  have hl : DifferentiableAt ℝ (shrinkFactor r t) p :=
    ((contDiff_shrinkFactor r).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) p
  have hd : HasDerivAt (fun u : ℝ => shrinkFactor r t (p + u • v))
      (fderiv ℝ (shrinkFactor r t) p v) 0 := hl.hasFDerivAt.hasLineDerivAt v
  have hline : HasDerivAt (fun u : ℝ => shrinkRing r t (p + u • v))
      (v.1, fderiv ℝ (shrinkFactor r t) p v * (p.2.1 - 3 / 4) + shrinkFactor r t p * v.2.1,
        fderiv ℝ (shrinkFactor r t) p v * (p.2.2 - 29 / 32) + shrinkFactor r t p * v.2.2) 0 := by
    have hy : HasDerivAt (fun u : ℝ => (p + u • v).2.1 - 3 / 4) v.2.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add p.2.1 |>.sub_const (3 / 4)
    have hz : HasDerivAt (fun u : ℝ => (p + u • v).2.2 - 29 / 32) v.2.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.2).const_add p.2.2 |>.sub_const (29 / 32)
    have hx : HasDerivAt (fun u : ℝ => (p + u • v).1) v.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1
    have hy' := (hd.mul hy).const_add (3 / 4)
    have hz' := (hd.mul hz).const_add (29 / 32)
    simp only [zero_smul, add_zero] at hy' hz'
    exact hx.prodMk (hy'.prodMk hz')
  have hg : DifferentiableAt ℝ (shrinkRing r t) p :=
    ((contDiff_shrinkRing r).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p
  have e := (hg.hasFDerivAt.hasLineDerivAt v).unique hline
  rw [e]
  refine ⟨rfl, ?_⟩
  simp only [sweep, shrinkRing]
  ring

/-- At the end the ring moves along the circle of radius `r`. -/
theorem shrinkRing_one {r : ℝ} {p v : ℝ × ℝ × ℝ} (h : IsStadiumPoint p v) :
    ((shrinkRing r 1 p).2.1 - 3 / 4) ^ 2 + ((shrinkRing r 1 p).2.2 - 29 / 32) ^ 2 = r ^ 2 ∧
      ((shrinkRing r 1 p).2.1 - 3 / 4) * (fderiv ℝ (shrinkRing r 1) p v).2.1 +
        ((shrinkRing r 1 p).2.2 - 29 / 32) * (fderiv ℝ (shrinkRing r 1) p v).2.2 = 0 := by
  have key : ∀ q : ℝ × ℝ × ℝ,
      1 / 512 < (q.2.1 - 3 / 4) ^ 2 + (q.2.2 - 29 / 32) ^ 2 →
        ((shrinkRing r 1 q).2.1 - 3 / 4) ^ 2 + ((shrinkRing r 1 q).2.2 - 29 / 32) ^ 2 = r ^ 2 := by
    intro q hq
    have e : centreDist q ^ 2 = (q.2.1 - 3 / 4) ^ 2 + (q.2.2 - 29 / 32) ^ 2 := by
      rw [centreDist, UnknotLoop.guard_eq (by norm_num) hq.le, Real.sq_sqrt (by linarith)]
    have hne : centreDist q ≠ 0 := fun h0 => by
      rw [h0] at e
      norm_num at e
      linarith
    simp only [shrinkRing, shrinkFactor, sub_self, zero_add, one_mul, add_sub_cancel_left]
    field_simp
    linear_combination (-16384 * r ^ 2) * e
  have hd := h.le_dist_sq
  refine ⟨key p (by linarith), ?_⟩
  have hg : DifferentiableAt ℝ (shrinkRing r 1) p :=
    ((contDiff_shrinkRing r).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p
  have hline : HasDerivAt (fun u : ℝ => shrinkRing r 1 (p + u • v))
      (fderiv ℝ (shrinkRing r 1) p v) 0 := hg.hasFDerivAt.hasLineDerivAt v
  have h23 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have h2 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h23
  have h3 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h23
  have hsum := ((h2.sub_const (3 / 4)).fun_pow 2).fun_add ((h3.sub_const (29 / 32)).fun_pow 2)
  have hc : Continuous fun u : ℝ =>
      ((p + u • v).2.1 - 3 / 4) ^ 2 + ((p + u • v).2.2 - 29 / 32) ^ 2 := by fun_prop
  have hconst : HasDerivAt (fun u : ℝ => ((shrinkRing r 1 (p + u • v)).2.1 - 3 / 4) ^ 2 +
      ((shrinkRing r 1 (p + u • v)).2.2 - 29 / 32) ^ 2) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (r ^ 2)).congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.eventually_const_lt
      (show (1 / 512 : ℝ) < _ by simp only [zero_smul, add_zero]; linarith)] with u hu
    exact key _ hu
  have := hsum.unique hconst
  simp only [Function.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
    zero_smul, add_zero] at this
  linarith

/-- **The plane ring shrunk to a small circle about the piercing point.** -/
theorem isMove_shrink {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1 / 256)) :
    IsMove (fun _ => straightenStrand ε 1) (shrinkRing r) (fun _ _ => (-ε, 0, 0))
      (Framed IsStadiumPoint fun _ => (-ε, 0, 0))
      (Framed (IsUprightCircle r) fun _ => (-ε, 0, 0)) where
  contDiff_strand := (strand_moveless hε).1
  contDiff_ring := contDiff_shrinkRing r
  contDiff_field := contDiff_const
  strand_rest _ := (strand_moveless hε).2.1
  strand_mem _ _ := (strand_moveless hε).2.2
  ring_zero p := by simp [shrinkRing, shrinkFactor]
  field_zero p v n h := h.2
  ring_mem t ht p v n h := by
    obtain ⟨hx, ⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := h.1.mem_box
    obtain ⟨l0, l1⟩ := shrinkFactor_mem hr ht h.1
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [shrinkRing] <;> nlinarith
  ring_injective t ht p v n q w m hp hq e := by
    simp only [shrinkRing, Prod.mk.injEq, add_right_inj] at e
    obtain ⟨-, ey, ez⟩ := e
    obtain ⟨lp, -⟩ := shrinkFactor_mem hr ht hp.1
    obtain ⟨lq, -⟩ := shrinkFactor_mem hr ht hq.1
    refine hp.1.ray hq.1 (μ := shrinkFactor r t p / shrinkFactor r t q) (div_pos lp lq) ?_ ?_
    · field_simp
      linarith
    · field_simp
      linarith
  ring_off_strand t ht p v n h := by
    obtain ⟨hx, ⟨h1, h2⟩, -, -⟩ := h.1.mem_box
    obtain ⟨l0, l1⟩ := shrinkFactor_mem hr ht h.1
    refine ne_strand hε hx ?_ ?_
    · simp only [shrinkRing]
      nlinarith
    · simp only [shrinkRing, ne_eq, add_eq_left, mul_eq_zero, l0.ne', false_or, sub_eq_zero]
      exact h.1.ne_centre
  independent t ht p v n h := by
    obtain ⟨e1, e2⟩ := sweep_shrinkRing r t p v
    have hne : sweep (shrinkRing r t p) (fderiv ℝ (shrinkRing r t) p v) ≠ 0 := by
      rw [e2]
      exact mul_ne_zero (pow_ne_zero 2 (shrinkFactor_mem hr ht h.1).1.ne') h.1.sweep_neg.ne
    have := independent_normal (e1.trans h.1.mem_box.2.2.2) hne (Real.pi * (1 + ε) / 2)
    rcases hε with rfl | rfl <;> simpa [show (1 : ℝ) + 1 = 2 by norm_num] using this
  arrive p v n h := by
    refine framed_self ?_ rfl
    obtain ⟨hsq, horth⟩ := shrinkRing_one (r := r) h.1
    obtain ⟨e1, e2⟩ := sweep_shrinkRing r 1 p v
    set q := shrinkRing r 1 p with hq
    set u := fderiv ℝ (shrinkRing r 1) p v with hu
    set θ := Complex.arg ⟨q.2.2 - 29 / 32, q.2.1 - 3 / 4⟩ with hθ
    have hnorm : ‖(⟨q.2.2 - 29 / 32, q.2.1 - 3 / 4⟩ : ℂ)‖ = r := by
      rw [Complex.norm_def, Complex.normSq_mk,
        show (q.2.2 - 29 / 32) * (q.2.2 - 29 / 32) + (q.2.1 - 3 / 4) * (q.2.1 - 3 / 4) = r ^ 2 by
          linarith, Real.sqrt_sq hr.1.le]
    have hc : r * Real.cos θ = q.2.2 - 29 / 32 := by
      have := Complex.norm_mul_cos_arg ⟨q.2.2 - 29 / 32, q.2.1 - 3 / 4⟩
      rwa [hnorm] at this
    have hs : r * Real.sin θ = q.2.1 - 3 / 4 := by
      have := Complex.norm_mul_sin_arg ⟨q.2.2 - 29 / 32, q.2.1 - 3 / 4⟩
      rwa [hnorm] at this
    have hneg : sweep q u < 0 := by
      rw [e2]
      exact mul_neg_of_pos_of_neg (pow_pos (shrinkFactor_mem hr (by simp) h.1).1 2) h.1.sweep_neg
    refine ⟨θ, Real.cos θ * u.2.1 - Real.sin θ * u.2.2, ?_, ?_, ?_⟩
    · have : r * (Real.cos θ * u.2.1 - Real.sin θ * u.2.2) = -sweep q u := by
        rw [sweep, ← hs, ← hc]
        ring
      nlinarith [hr.1]
    · rw [hs, hc]
      exact Prod.ext h.1.mem_box.1 (Prod.ext (by ring) (by ring))
    · have k : Real.sin θ * u.2.1 + Real.cos θ * u.2.2 = 0 :=
        mul_left_cancel₀ hr.1.ne' (by
          rw [← hs, ← hc] at horth
          linarith)
      have key := Real.sin_sq_add_cos_sq θ
      refine Prod.ext (by simp [e1, h.1.mem_box.2.2.2]) (Prod.ext ?_ ?_) <;>
        simp only [Prod.smul_mk, smul_eq_mul]
      · linear_combination Real.sin θ * k - u.2.1 * key
      · linear_combination Real.cos θ * k - u.2.2 * key

/-! ### Tilting and centring -/

/-- The circle while it is tilted about its horizontal axis. -/
def tiltRing (ε t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 + ε * t * (p.2.2 - 29 / 32), p.2.1, 29 / 32 + (1 - t) * (p.2.2 - 29 / 32))

/-- The point `p` lies on the horizontal circle of radius `r` about the piercing point, `v` is
its direction there. -/
def IsFlatCircle (ε r : ℝ) (p v : ℝ × ℝ × ℝ) : Prop :=
  ∃ θ : ℝ, ∃ a > (0 : ℝ), p = (1 / 2 + ε * r * Real.cos θ, 3 / 4 + r * Real.sin θ, 29 / 32) ∧
    v = a • (-(ε * Real.sin θ), Real.cos θ, (0 : ℝ))

theorem fderiv_tiltRing (ε t : ℝ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (tiltRing ε t) p v = (v.1 + ε * t * v.2.2, v.2.1, (1 - t) * v.2.2) := by
  have hg : DifferentiableAt ℝ (tiltRing ε t) p := by unfold tiltRing; fun_prop
  refine (hg.hasFDerivAt.hasLineDerivAt v).unique ?_
  show HasDerivAt (fun u : ℝ => tiltRing ε t (p + u • v)) _ 0
  have hx : HasDerivAt (fun u : ℝ => (p + u • v).1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1
  have hy : HasDerivAt (fun u : ℝ => (p + u • v).2.1) v.2.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add p.2.1
  have hz : HasDerivAt (fun u : ℝ => (p + u • v).2.2 - 29 / 32) v.2.2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.2).const_add p.2.2 |>.sub_const (29 / 32)
  exact (hx.add (hz.const_mul (ε * t))).prodMk (hy.prodMk ((hz.const_mul (1 - t)).const_add _))

/-- The strand is a straight segment through the piercing point near it. -/
theorem strand_near {τ : ℝ} (h : |τ - 29 / 32| ≤ 1 / 256) :
    pierce τ = -(8 * (τ - 29 / 32)) ∧ piercedY τ = 3 / 4 := by
  rw [abs_le] at h
  constructor
  · rw [pierce, smoothStep_of_ge (by norm_num) (by linarith),
      smoothStep_of_le (by norm_num) (by linarith)]
    ring
  · rw [piercedY, relOffset, innerSlide, outerSlide, exchange, swap_eq_one (by linarith),
      swap_eq_zero (by linarith), smoothStep_of_ge (t := 8 * τ - 6) (by norm_num) (by linarith),
      smoothStep_of_le (t := 32 * τ - 30) (by norm_num) (by linarith),
      smoothStep_of_ge (t := 2 * τ) (by norm_num) (by linarith),
      smoothStep_of_le (t := 64 * τ - 63) (by norm_num) (by linarith)]
    norm_num

theorem abs_mul_trig_le {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    |r * Real.sin θ| ≤ r ∧ |r * Real.cos θ| ≤ r := by
  rw [abs_mul, abs_mul, abs_of_nonneg hr]
  exact ⟨mul_le_of_le_one_right hr (Real.abs_sin_le_one θ),
    mul_le_of_le_one_right hr (Real.abs_cos_le_one θ)⟩

/-- **The circle tilted to be horizontal.** -/
theorem isMove_tilt {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1 / 256)) :
    IsMove (fun _ => straightenStrand ε 1) (tiltRing ε)
      (fun t _ => (-(ε * (1 - t)), 0, t)) (Framed (IsUprightCircle r) fun _ => (-ε, 0, 0))
      (Framed (IsFlatCircle ε r) fun _ => (0, 0, 1)) where
  contDiff_strand := (strand_moveless hε).1
  contDiff_ring := by unfold tiltRing; fun_prop
  contDiff_field := by fun_prop
  strand_rest _ := (strand_moveless hε).2.1
  strand_mem _ _ := (strand_moveless hε).2.2
  ring_zero p := by simp [tiltRing]
  field_zero p v n h := by simpa using h.2
  ring_mem t ht p v n h := by
    obtain ⟨θ, a, -, rfl, -⟩ := h.1
    obtain ⟨hs, hc⟩ := abs_mul_trig_le hr.1.le θ
    rw [abs_le] at hs hc
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [tiltRing] <;>
      rcases hε with rfl | rfl <;> nlinarith [hr.2, ht.1, ht.2]
  ring_injective t ht p v n q w m hp hq e := by
    obtain ⟨θ, a, -, rfl, -⟩ := hp.1
    obtain ⟨φ, b, -, rfl, -⟩ := hq.1
    simp only [tiltRing, Prod.mk.injEq, add_right_inj, add_sub_cancel_left] at e
    obtain ⟨e1, e2, e3⟩ := e
    refine Prod.ext rfl (Prod.ext (by simp only; linarith) ?_)
    simp only [add_right_inj]
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0, sub_zero, one_mul, one_mul] at e3
      exact e3
    · refine mul_left_cancel₀ (mul_ne_zero ?_ h0.ne') e1
      rcases hε with rfl | rfl <;> norm_num
  ring_off_strand t ht p v n h := by
    obtain ⟨θ, a, -, rfl, -⟩ := h.1
    obtain ⟨-, hc⟩ := abs_mul_trig_le hr.1.le θ
    have hw : |(1 - t) * (r * Real.cos θ)| ≤ 1 / 256 := by
      rw [abs_mul, abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t)]
      calc (1 - t) * |r * Real.cos θ| ≤ 1 * |r * Real.cos θ| :=
            mul_le_mul_of_nonneg_right (by linarith [ht.1]) (abs_nonneg _)
        _ ≤ 1 / 256 := by linarith [hr.2]
    obtain ⟨hp1, hp2⟩ :=
      strand_near (τ := 29 / 32 + (1 - t) * (r * Real.cos θ)) (by simpa using hw)
    intro e
    simp only [straightenStrand_one, tiltRing, add_sub_cancel_left, Prod.mk.injEq, hp1, hp2] at e
    obtain ⟨e1, e2⟩ := e
    have hεne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have hw0 : r * Real.cos θ * (8 - 7 * t) = 0 :=
      mul_left_cancel₀ hεne (by linear_combination (-1 : ℝ) * e1)
    have hc0 : r * Real.cos θ = 0 :=
      (mul_eq_zero.1 hw0).resolve_right (by linarith [ht.2])
    have hs0 : r * Real.sin θ = 0 := by linarith
    have := Real.sin_sq_add_cos_sq θ
    rw [(mul_eq_zero.1 hc0).resolve_left hr.1.ne', (mul_eq_zero.1 hs0).resolve_left hr.1.ne']
      at this
    norm_num at this
  independent t ht p v n h := by
    obtain ⟨θ, a, ha, rfl, rfl⟩ := h.1
    rw [fderiv_tiltRing, LinearIndependent.pair_iff]
    intro x y e
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero, mul_zero, zero_add,
      add_zero] at e
    obtain ⟨e1, e2, e3⟩ := e
    have hεne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have hX : t * (x * a * Real.sin θ) + (1 - t) * y = 0 :=
      mul_left_cancel₀ hεne (by linear_combination (-1 : ℝ) * e1)
    have hN : 0 < t ^ 2 + (1 - t) ^ 2 := by nlinarith
    have hs : x * a * Real.sin θ = 0 :=
      mul_left_cancel₀ hN.ne' (by linear_combination t * hX - (1 - t) * e3)
    have hy : y = 0 :=
      mul_left_cancel₀ hN.ne' (by linear_combination (1 - t) * hX + t * e3)
    refine ⟨?_, hy⟩
    by_contra hx
    have h1 : Real.sin θ = 0 := (mul_eq_zero.1 hs).resolve_left (mul_ne_zero hx ha.ne')
    have h2 : Real.cos θ = 0 := by simpa [hx, ha.ne'] using e2
    have := Real.sin_sq_add_cos_sq θ
    rw [h1, h2] at this
    norm_num at this
  arrive p v n h := by
    obtain ⟨θ, a, ha, rfl, rfl⟩ := h.1
    refine framed_self ⟨θ, a, ha, ?_, ?_⟩ (by simp)
    · simp only [tiltRing, Prod.mk.injEq]
      exact ⟨by ring, trivial, by ring⟩
    · rw [fderiv_tiltRing]
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
      exact ⟨by ring, trivial, by ring⟩

/-- The strand while it is pulled straight. -/
def centreStrand (ε t τ : ℝ) : ℝ × ℝ :=
  ((1 - t) * (straightenStrand ε 1 τ).1 + t * (1 / 2),
    (1 - t) * (straightenStrand ε 1 τ).2 + t * (1 / 2))

/-- The circle while it follows the strand. -/
def centreRing (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1 - t / 4, p.2.2)

theorem fderiv_centreRing (t : ℝ) (p v : ℝ × ℝ × ℝ) : fderiv ℝ (centreRing t) p v = v := by
  have h : HasFDerivAt (centreRing t) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) p := by
    have he : centreRing t = fun q => q + ((0 : ℝ), -(t / 4), (0 : ℝ)) := by
      funext q
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [centreRing, sub_eq_add_neg]
    rw [he]
    exact (hasFDerivAt_id p).add_const _
  rw [h.fderiv]
  rfl

/-- **The strand pulled straight with its circle.** -/
theorem isMove_centre {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (1 / 256)) :
    IsMove (centreStrand ε) centreRing (fun _ _ => (0, 0, 1))
      (Framed (IsFlatCircle ε r) fun _ => (0, 0, 1)) (IsCircleElem ε r) where
  contDiff_strand := by
    have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => straightenStrand ε 1 z.2 := (strand_moveless hε).1
    have h1a := h1.fst
    have h1b := h1.snd
    unfold centreStrand
    fun_prop
  contDiff_ring := by unfold centreRing; fun_prop
  contDiff_field := contDiff_const
  strand_rest t τ h := by
    rw [centreStrand, (strand_moveless hε).2.1 τ h]
    simp only [Prod.mk.injEq]
    constructor <;> ring
  strand_mem t ht τ := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (strand_moveless hε).2.2 τ
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [centreStrand] <;>
      rcases ht.1.eq_or_lt with h0 | h0 <;>
        first | (rw [← h0]; linarith) | nlinarith [ht.2]
  ring_zero p := by simp [centreRing]
  field_zero p v n h := h.2
  ring_mem t ht p v n h := by
    obtain ⟨θ, a, -, rfl, -⟩ := h.1
    obtain ⟨hs, hc⟩ := abs_mul_trig_le hr.1.le θ
    rw [abs_le] at hs hc
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [centreRing] <;>
      rcases hε with rfl | rfl <;> nlinarith [hr.2, ht.1, ht.2]
  ring_injective t _ p v n q w m _ _ e := by
    simp only [centreRing, Prod.mk.injEq] at e
    exact Prod.ext e.1 (Prod.ext (by linarith [e.2.1]) e.2.2)
  ring_off_strand t ht p v n h := by
    obtain ⟨θ, a, -, rfl, -⟩ := h.1
    obtain ⟨hp1, hp2⟩ := strand_near (τ := 29 / 32) (by norm_num)
    intro e
    simp only [centreStrand, centreRing, straightenStrand_one, hp1, hp2, Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    have hεne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have hc0 : ε * r * Real.cos θ = 0 := by linarith
    have hs0 : r * Real.sin θ = 0 := by linarith
    have := Real.sin_sq_add_cos_sq θ
    rw [(mul_eq_zero.1 hc0).resolve_left (mul_ne_zero hεne hr.1.ne'),
      (mul_eq_zero.1 hs0).resolve_left hr.1.ne'] at this
    norm_num at this
  independent t _ p v n h := by
    obtain ⟨θ, a, ha, rfl, rfl⟩ := h.1
    rw [fderiv_centreRing, LinearIndependent.pair_iff]
    intro x y e
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero, mul_zero, zero_add,
      add_zero, mul_one] at e
    obtain ⟨e1, e2, e3⟩ := e
    refine ⟨?_, e3⟩
    by_contra hx
    have hεne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have h1 : Real.sin θ = 0 := by simpa [hx, ha.ne', hεne] using e1
    have h2 : Real.cos θ = 0 := by simpa [hx, ha.ne'] using e2
    have := Real.sin_sq_add_cos_sq θ
    rw [h1, h2] at this
    norm_num at this
  arrive p v n h := by
    obtain ⟨θ, a, ha, rfl, rfl⟩ := h.1
    rw [fderiv_centreRing]
    rcases hε with rfl | rfl
    · refine ⟨θ, a, ha, 1, one_pos, 0, ?_, ?_, by simp⟩
      · simp only [centreRing, Prod.mk.injEq, one_mul, and_true, true_and]
        ring
      · simp
    · refine ⟨θ + Real.pi, a, ha, 1, one_pos, 0, ?_, ?_, by simp⟩
      · simp only [centreRing, Prod.mk.injEq, Real.cos_add_pi, Real.sin_add_pi, and_true]
        constructor <;> ring
      · simp [Real.cos_add_pi, Real.sin_add_pi]

theorem centreStrand_zero (ε : ℝ) : centreStrand ε 0 = straightenStrand ε 1 := by
  funext τ
  simp [centreStrand]

theorem centreStrand_one (ε τ : ℝ) : centreStrand ε 1 τ = (1 / 2, 1 / 2) := by
  simp [centreStrand]

theorem straightenStrand_zero (ε τ : ℝ) :
    straightenStrand ε 0 τ = (strandX ε τ, strandY τ) := by
  simp [straightenStrand]

/-- **An open Hopf link is moved to a straight strand with a small horizontal circle around it.**
States are a strand and the elements of a ring; a step is one move. -/
theorem exists_reflTransGen_moves {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ r₀ > (0 : ℝ), ∀ r ∈ Ioc 0 r₀, Relation.ReflTransGen
      (fun S S' : (ℝ → ℝ × ℝ) × (ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → Prop) =>
        ∃ Q g f, IsMove Q g f S.2 S'.2 ∧ Q 0 = S.1 ∧ Q 1 = S'.1)
      (fun t => (strandX ε t, strandY t), IsRingElem ε)
      (fun _ => (1 / 2, 1 / 2), IsCircleElem ε r) :=
  ⟨1 / 256, by norm_num, fun r hr => by
    refine .head (b := (straightenStrand ε 1, Framed IsCrossedPoint (straightenField 1)))
      ⟨_, _, _, isMove_straighten hε, funext (straightenStrand_zero ε), rfl⟩ ?_
    refine .head (b := (straightenStrand ε 1, Framed IsStadiumPoint (turnField 1)))
      ⟨_, _, _, isMove_turn hε, rfl, rfl⟩ ?_
    refine .head (b := (straightenStrand ε 1, Framed IsStadiumPoint fun _ => (-ε, 0, 0)))
      ⟨_, _, _, isMove_unwind hε, rfl, rfl⟩ ?_
    refine .head (b := (straightenStrand ε 1, Framed (IsUprightCircle r) fun _ => (-ε, 0, 0)))
      ⟨_, _, _, isMove_shrink hε hr, rfl, rfl⟩ ?_
    refine .head (b := (straightenStrand ε 1, Framed (IsFlatCircle ε r) fun _ => (0, 0, 1)))
      ⟨_, _, _, isMove_tilt hε hr, rfl, rfl⟩ ?_
    exact .single
      ⟨_, _, _, isMove_centre hε hr, centreStrand_zero ε, funext (centreStrand_one ε)⟩⟩

end RibbonDiagramB.HopfRing

end
