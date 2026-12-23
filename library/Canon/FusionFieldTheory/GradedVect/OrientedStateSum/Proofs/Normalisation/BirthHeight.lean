/-
A height on space with the birth of a sphere cancelled by the next critical level.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The height of the birth of a sphere

The square of the distance from `-u`, for a unit vector `u`, is bent by a bump round `u` to one
more than the square of the distance from `u`.  Below `17/16` this has two wells, the spheres
round `-u` and round `u`, and the second is born at level `1`.  The interpolation to the
unbent height leaves it as it is near every level outside `[1, 25/4]`.

## Main definitions

* `FusionFieldTheory.Normalisation.birthHeight`: the interpolated height.

## Main results

* `FusionFieldTheory.Normalisation.birthHeight_eventuallyEq`: the unbent height off `[1, 25/4]`.
* `FusionFieldTheory.Normalisation.birthHeight_one_cases`: the two wells below `17/16`.
* `FusionFieldTheory.Normalisation.fderiv_birthHeight_ne_zero`: regular levels off `[1, 25/4]`.
* `FusionFieldTheory.Normalisation.fderiv_birthHeight_one_ne_zero`: regular levels in `(1, 17/16)`.
-/

open Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FusionFieldTheory.Normalisation

/-- The unit vector along the direction two. -/
def birthCentre : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 1

/-- The bump round the centre of the second well. -/
def birthBump : ContDiffBump birthCentre :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- **The height of the birth**: at `s = 0` the square of the distance from `-u`, at `s = 1` bent
by the bump to a second well round `u`. -/
def birthHeight (s : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖q + birthCentre‖ ^ 2 + s * birthBump q * (1 - 4 * q 0)

/-- The square of the distance from `-u` in the first coordinate. -/
theorem norm_add_centre_sq (q : EuclideanSpace ℝ (Fin 3)) :
    ‖q + birthCentre‖ ^ 2 = ‖q - birthCentre‖ ^ 2 + 4 * q 0 := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  simp [birthCentre, EuclideanSpace.inner_single_right]
  ring

/-- The height is smooth in both arguments. -/
theorem contDiff_birthHeight :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => birthHeight p.1 p.2 := by
  have h0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => ‖q + birthCentre‖ ^ 2 :=
    (contDiff_id.add contDiff_const).norm_sq ℝ
  have h2 : ContDiff ℝ ∞ (birthBump : EuclideanSpace ℝ (Fin 3) → ℝ) := birthBump.contDiff
  have h3 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => 1 - 4 * q 0 :=
    contDiff_const.sub (contDiff_const.mul h0)
  have hs : ContDiff ℝ ∞ (Prod.fst : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) := contDiff_fst
  have hq : ContDiff ℝ ∞ (Prod.snd : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :=
    contDiff_snd
  exact (h1.comp hq).add ((hs.mul (h2.comp hq)).mul (h3.comp hq))

/-- The height at one time is smooth. -/
theorem contDiff_birthHeight_apply (s : ℝ) : ContDiff ℝ ∞ (birthHeight s) := by
  have h : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => (s, q) :=
    contDiff_prodMk_right s
  exact ContDiff.comp (g := fun p : ℝ × EuclideanSpace ℝ (Fin 3) => birthHeight p.1 p.2)
    (f := fun q : EuclideanSpace ℝ (Fin 3) => (s, q)) contDiff_birthHeight h

/-- Round the centre the second coordinate system is near `u`. -/
theorem half_le_coord {q : EuclideanSpace ℝ (Fin 3)} (h : ‖q - birthCentre‖ ≤ 1 / 2) :
    1 / 2 ≤ q 0 := by
  have h' : |(q - birthCentre) 0| ≤ 1 / 2 := le_trans (PiLp.norm_apply_le (q - birthCentre) 0) h
  simp [birthCentre] at h'
  linarith [(abs_le.1 h').1]

/-- On the bump the height lies in `[1, 25/4]`. -/
theorem birthHeight_mem_Icc {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    {q : EuclideanSpace ℝ (Fin 3)} (h : ‖q - birthCentre‖ ≤ 1 / 2) :
    birthHeight s q ∈ Set.Icc (1 : ℝ) (25 / 4) := by
  have hx := half_le_coord h
  have hx' : q 0 ≤ 3 / 2 := by
    have h' : |(q - birthCentre) 0| ≤ 1 / 2 := le_trans (PiLp.norm_apply_le (q - birthCentre) 0) h
    simp [birthCentre] at h'
    linarith [(abs_le.1 h').2]
  have hn := norm_nonneg (q - birthCentre)
  have hsq : ‖q - birthCentre‖ ^ 2 ≤ 1 / 4 := by nlinarith
  have hc : 0 ≤ s * birthBump q := mul_nonneg hs.1 birthBump.nonneg
  have hc' : s * birthBump q ≤ 1 := mul_le_one₀ hs.2 birthBump.nonneg birthBump.le_one
  rw [birthHeight, norm_add_centre_sq]
  constructor <;> nlinarith

/-- **Off `[1, 25/4]` nothing is bent.** -/
theorem birthHeight_eventuallyEq {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    {q : EuclideanSpace ℝ (Fin 3)} (h : birthHeight s q < 1 ∨ 25 / 4 < birthHeight s q) :
    birthHeight s =ᶠ[𝓝 q] fun p => ‖p + birthCentre‖ ^ 2 := by
  have hq : 1 / 2 < ‖q - birthCentre‖ := by
    by_contra hq
    rcases h with h | h
    · exact h.not_ge (birthHeight_mem_Icc hs (not_lt.1 hq)).1
    · exact h.not_ge (birthHeight_mem_Icc hs (not_lt.1 hq)).2
  filter_upwards [(continuous_id.sub continuous_const).norm.continuousAt.eventually
    (lt_mem_nhds hq)] with p hp
  rw [birthHeight, birthBump.zero_of_le_dist (by rw [dist_eq_norm]; exact le_of_lt hp)]
  simp

/-- The derivative of the square of a distance at a point off its centre. -/
theorem fderiv_norm_sq_add_ne_zero (c : EuclideanSpace ℝ (Fin 3))
    {q : EuclideanSpace ℝ (Fin 3)} (h : q + c ≠ 0) (m : ℝ) :
    fderiv ℝ (fun p => ‖p + c‖ ^ 2 + m) q ≠ 0 := by
  intro h0
  have hd := ((((hasFDerivAt_id (𝕜 := ℝ) q).add_const c).norm_sq).add_const m).fderiv
  have := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (q + c)) (hd.symm.trans h0)
  simp [← mul_add] at this
  rw [← inner_add_left, inner_self_eq_zero] at this
  exact h this

/-- **Regular levels off `[1, 25/4]`.** -/
theorem fderiv_birthHeight_ne_zero {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    {q : EuclideanSpace ℝ (Fin 3)} (h0 : birthHeight s q ≠ 0)
    (h : birthHeight s q < 1 ∨ 25 / 4 < birthHeight s q) :
    fderiv ℝ (birthHeight s) q ≠ 0 := by
  have he := birthHeight_eventuallyEq hs h
  rw [he.fderiv_eq]
  refine fun h' => fderiv_norm_sq_add_ne_zero birthCentre (q := q) ?_ 0 (by simpa using h')
  intro hc
  exact h0 (he.eq_of_nhds.trans (by simp [hc]))

/-- **The two wells below `17/16`**: the unbent one left of `1/16`, and the ball of radius `1/4`
round the centre, where the height is one more than the square of the distance from it. -/
theorem birthHeight_one_cases {q : EuclideanSpace ℝ (Fin 3)} (h : birthHeight 1 q < 17 / 16) :
    (birthHeight 1 =ᶠ[𝓝 q] fun p => ‖p + birthCentre‖ ^ 2) ∧ q 0 ≤ 1 / 16 ∨
      (birthHeight 1 =ᶠ[𝓝 q] fun p => ‖p - birthCentre‖ ^ 2 + 1) ∧ 3 / 4 ≤ q 0 ∧
        ‖q - birthCentre‖ < 1 / 4 := by
  by_cases hq : ‖q - birthCentre‖ ≤ 1 / 2
  · right
    have hin : ‖q - birthCentre‖ < 1 / 4 := by
      by_contra hge
      have hx := half_le_coord hq
      have hsq : (1 / 4 : ℝ) ^ 2 ≤ ‖q - birthCentre‖ ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (not_lt.1 hge) 2
      rw [birthHeight, norm_add_centre_sq] at h
      nlinarith [birthBump.le_one (x := q), birthBump.nonneg (x := q)]
    refine ⟨?_, ?_, hin⟩
    · filter_upwards [(continuous_id.sub continuous_const).norm.continuousAt.eventually
        (gt_mem_nhds hin)] with p hp
      rw [birthHeight, birthBump.one_of_mem_closedBall
        (by rw [Metric.mem_closedBall, dist_eq_norm]; exact le_of_lt hp), norm_add_centre_sq]
      ring
    · have h' : |(q - birthCentre) 0| ≤ 1 / 4 :=
        le_trans (PiLp.norm_apply_le (q - birthCentre) 0) hin.le
      simp [birthCentre] at h'
      linarith [(abs_le.1 h').1]
  · left
    have he : birthHeight 1 =ᶠ[𝓝 q] fun p => ‖p + birthCentre‖ ^ 2 := by
      filter_upwards [(continuous_id.sub continuous_const).norm.continuousAt.eventually
        (lt_mem_nhds (not_le.1 hq))] with p hp
      rw [birthHeight, birthBump.zero_of_le_dist (by rw [dist_eq_norm]; exact le_of_lt hp)]
      simp
    refine ⟨he, ?_⟩
    rw [he.eq_of_nhds] at h
    have h' : |(q + birthCentre) 0| ≤ ‖q + birthCentre‖ := PiLp.norm_apply_le (q + birthCentre) 0
    simp [birthCentre] at h' h
    nlinarith [(abs_le.1 h').2, norm_nonneg (q + EuclideanSpace.single (0 : Fin 3) (1 : ℝ))]

/-- **Regular levels in `(1, 17/16)`.** -/
theorem fderiv_birthHeight_one_ne_zero {q : EuclideanSpace ℝ (Fin 3)} (h1 : 1 < birthHeight 1 q)
    (h : birthHeight 1 q < 17 / 16) : fderiv ℝ (birthHeight 1) q ≠ 0 := by
  rcases birthHeight_one_cases h with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he.eq_of_nhds] at h1 <;>
    rw [he.fderiv_eq]
  · refine fun h' => fderiv_norm_sq_add_ne_zero birthCentre (q := q) ?_ 0 (by simpa using h')
    intro hc
    simp [hc] at h1
    linarith
  · simp_rw [sub_eq_add_neg] at h1 ⊢
    refine fderiv_norm_sq_add_ne_zero (-birthCentre) ?_ 1
    intro hc
    simp [hc] at h1

/-- A bounded level lies in a ball. -/
theorem norm_le_of_birthHeight_le {s : ℝ} {q : EuclideanSpace ℝ (Fin 3)} (h : birthHeight s q ≤
    10) : ‖q‖ ≤ 5 := by
  have hu : ‖birthCentre‖ = 1 := by simp [birthCentre]
  by_cases hq : ‖q - birthCentre‖ ≤ 1 / 2
  · have := norm_sub_norm_le q birthCentre
    linarith
  · rw [birthHeight, birthBump.zero_of_le_dist (by rw [dist_eq_norm]; exact (not_le.1 hq).le)] at h
    have := norm_sub_le (q + birthCentre) birthCentre
    rw [add_sub_cancel_right, hu] at this
    nlinarith [norm_nonneg (q + birthCentre)]

end FusionFieldTheory.Normalisation
