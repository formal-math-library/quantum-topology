/-
Whitney triangles read off Whitney disks that stand still on half of the strip.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.CPT.DiscOfStrip

/-!
# Disks as triangles

A disk that is constant on one half `±t ≥ 0` of the strip is constant on a half disk, so it is also
a triangle with that value at two of the three corners, the third set being any that contains it.

## Main results

* `FloerAnalysis.isWhitneyTriangle_of_static_top`,
  `FloerAnalysis.isWhitneyTriangle_of_static_bottom`,
  `FloerAnalysis.isWhitneyTriangle_comp_turn`: the triangles at the three corners.
-/

open Complex Set Metric
open scoped Real unitInterval
open HeegaardFloer (IsWhitneyDisk stripMap)

noncomputable section

namespace FloerAnalysis

variable {X : Type*} [TopologicalSpace X] {Tα Tβ Tγ : Set X} {x x' : X}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- The height of a point of the strip has the sign of its time. -/
theorem im_stripPoint_nonneg_iff (p : ℝ × I) :
    (0 ≤ (StripPath.stripPoint p : ℂ).im ↔ 0 ≤ p.1) ∧
      ((StripPath.stripPoint p : ℂ).im ≤ 0 ↔ p.1 ≤ 0) := by
  set E := Complex.exp (π * Complex.I * StripPath.stripPair p) with hE
  have hne : E + Complex.I ≠ 0 := HeegaardFloer.exp_pi_I_mul_add_I_ne_zero
    (StripPath.re_stripPair_mem p).1 (StripPath.re_stripPair_mem p).2
  have hN : 0 < normSq (E + Complex.I) := normSq_pos.2 hne
  have him : (StripPath.stripPoint p : ℂ).im = (1 - normSq E) / normSq (E + Complex.I) := by
    rw [StripPath.coe_stripPoint, show stripMap (StripPath.stripPair p) =
      -Complex.I * (E - Complex.I) / (E + Complex.I) from rfl, div_im, ← sub_div]
    congr 1
    simp [normSq_apply]
    ring
  have hsq : normSq E = Real.exp (-(2 * π * p.1)) := by
    rw [normSq_eq_norm_sq, hE, norm_exp, ← Real.exp_nat_mul]
    congr 1
    simp [StripPath.im_stripPair]
    ring
  rw [him, hsq]
  constructor
  · rw [le_div_iff₀ hN, zero_mul, sub_nonneg, Real.exp_le_one_iff, neg_nonpos]
    exact ⟨fun h => by nlinarith [Real.pi_pos], fun h => by positivity⟩
  · rw [div_le_iff₀ hN, zero_mul, sub_nonpos, Real.one_le_exp_iff, neg_nonneg]
    exact ⟨fun h => by nlinarith [Real.pi_pos],
      fun h => mul_nonpos_of_nonneg_of_nonpos (by positivity) h⟩

/-- A map of the disc that stands at `x` at the nonnegative times and at the top is `x` on the
upper half disc. -/
theorem eq_of_im_nonneg (hi : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = Complex.I → u z = x)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t → stripForm u (s, t) = x)
    {z : closedBall (0 : ℂ) 1} (hz : 0 ≤ (z : ℂ).im) : u z = x := by
  rcases StripPath.eq_or_mem_range z with rfl | rfl | ⟨p, rfl⟩
  · norm_num [StripPath.bottomPoint] at hz
  · exact hi _ rfl
  · rw [← StripPath.stripArc_apply, StripPath.stripArc_eq_stripForm]
    exact hs _ p.2.2 _ ((im_stripPoint_nonneg_iff p).1.1 hz)

/-- A map of the disc that stands at `x` at the nonpositive times and at the bottom is `x` on the
lower half disc. -/
theorem eq_of_im_nonpos (hi : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -Complex.I → u z = x)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, t ≤ 0 → stripForm u (s, t) = x)
    {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ).im ≤ 0) : u z = x := by
  rcases StripPath.eq_or_mem_range z with rfl | rfl | ⟨p, rfl⟩
  · exact hi _ rfl
  · norm_num [StripPath.topPoint] at hz
  · rw [← StripPath.stripArc_apply, StripPath.stripArc_eq_stripForm]
    exact hs _ p.2.2 _ ((im_stripPoint_nonneg_iff p).2.1 hz)

/-- A disk that stands still at the nonnegative times is a triangle at the first corner. -/
theorem isWhitneyTriangle_of_static_top (h : IsWhitneyDisk Tα Tβ x' x u) (hx : x ∈ Tγ)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t → stripForm u (s, t) = x) :
    IsWhitneyTriangle Tα Tβ Tγ x' x x u := by
  refine ⟨h.1, fun z hz => eq_of_im_nonneg h.2.1 hs (by simp [hz]), h.2.1, h.2.2.1,
    fun z hn hr _ => h.2.2.2 z hn hr, fun z _ _ hi => ?_⟩
  rwa [eq_of_im_nonneg h.2.1 hs hi]

/-- A disk that stands still at the nonpositive times is a triangle at the last corner. -/
theorem isWhitneyTriangle_of_static_bottom (h : IsWhitneyDisk Tα Tγ x x' u) (hx : x ∈ Tβ)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, t ≤ 0 → stripForm u (s, t) = x) :
    IsWhitneyTriangle Tα Tβ Tγ x x x' u := by
  refine ⟨h.1, fun z hz => eq_of_im_nonpos h.1 hs (by simp [hz]), h.2.1, h.2.2.1,
    fun z _ _ hi => ?_, fun z hn hr _ => h.2.2.2 z hn hr⟩
  rwa [eq_of_im_nonpos h.1 hs hi]

/-- The closed disc turned by `i`. -/
def turnI : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
  ⟨fun z => ⟨Complex.I * z, mem_closedBall_zero_iff.2 (by
    rw [norm_mul, norm_I, one_mul]
    exact mem_closedBall_zero_iff.1 z.2)⟩, by fun_prop⟩

/-- A disk that stands still at the nonnegative times is, turned by `i`, a triangle at the middle
corner. -/
theorem isWhitneyTriangle_comp_turn (h : IsWhitneyDisk Tβ Tγ x' x u) (hx : x ∈ Tα)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 ≤ t → stripForm u (s, t) = x) :
    IsWhitneyTriangle Tα Tβ Tγ x x' x (u.comp turnI) := by
  have hn : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ‖(turnI z : ℂ)‖ = 1 := fun z hz => by
    simp [turnI, hz]
  refine ⟨fun z hz => eq_of_im_nonneg h.2.1 hs (by simp [turnI, hz]),
    fun z hz => h.1 _ (by simp [turnI, hz]),
    fun z hz => eq_of_im_nonneg h.2.1 hs (by simp [turnI, hz]), fun z _ hr => ?_,
    fun z hz _ hi => h.2.2.1 _ (hn z hz) (by simpa [turnI] using hi),
    fun z hz _ hi => h.2.2.2 _ (hn z hz) (by simpa [turnI] using hi)⟩
  rw [ContinuousMap.comp_apply, eq_of_im_nonneg h.2.1 hs (by simpa [turnI] using hr)]
  exact hx

end FloerAnalysis

end
