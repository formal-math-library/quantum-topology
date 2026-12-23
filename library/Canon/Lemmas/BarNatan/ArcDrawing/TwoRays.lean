/-
Two opposite segments in an annulus, and the two halves of the annulus.
-/
import Canon.BarNatan.CylinderCobordism
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Two opposite segments in an annulus

The part of the imaginary axis in the annulus between the circles of radius `1 / 2` and `1` consists
of two segments. It cuts the annulus into a right and a left half. This is the picture of the radial
planar arc diagram with two strands.

## Main results

* `RefinedNotions.mem_connectedComponentIn_twoRays_iff`: the components of the two segments.
* `RefinedNotions.mem_connectedComponentIn_twoHalves_iff`: the components of the rest of the annulus.
-/

open Set Metric BarNatan CylinderCobordism

namespace RefinedNotions

/-- A continuous function without zeros tells the components of a set apart, if the set has one
component at most where it is positive, and one at most where it is negative. -/
theorem mem_connectedComponentIn_iff_of_sign {X : Set ℂ} {f : ℂ → ℝ} (hf : ContinuousOn f X)
    (h0 : ∀ z ∈ X, f z ≠ 0) (hp : IsPreconnected {z | z ∈ X ∧ 0 < f z})
    (hn : IsPreconnected {z | z ∈ X ∧ f z < 0}) {z w : ℂ} (hz : z ∈ X) (hw : w ∈ X) :
    w ∈ connectedComponentIn X z ↔ 0 < f z * f w := by
  constructor
  · intro h
    have h1 := (isPreconnected_connectedComponentIn (F := X) (x := z)).image f
      (hf.mono (connectedComponentIn_subset X z))
    by_contra hneg
    have h2 : (0 : ℝ) ∈ f '' connectedComponentIn X z := by
      have hz' := mem_image_of_mem f (mem_connectedComponentIn hz)
      have hw' := mem_image_of_mem f h
      rcases lt_or_gt_of_ne (h0 z hz) with h3 | h3
      · exact h1.ordConnected.out hz' hw' ⟨h3.le, by nlinarith⟩
      · exact h1.ordConnected.out hw' hz' ⟨by nlinarith, h3.le⟩
    obtain ⟨x, hx, hx0⟩ := h2
    exact h0 x (connectedComponentIn_subset X z hx) hx0
  · intro h
    rcases lt_or_gt_of_ne (h0 z hz) with h3 | h3
    · exact hn.subset_connectedComponentIn (x := z) ⟨hz, h3⟩ (fun x hx => hx.1)
        ⟨hw, by nlinarith⟩
    · exact hp.subset_connectedComponentIn (x := z) ⟨hz, h3⟩ (fun x hx => hx.1)
        ⟨hw, by nlinarith⟩

/-- The part of the imaginary axis between the circles of radius `1 / 2` and `1`. -/
def twoRays : Set ℂ :=
  {z | z.re = 0 ∧ 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}

/-- The rest of the annulus. -/
def twoHalves : Set ℂ :=
  {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 ∧ z.re ≠ 0}

/-- A point of the imaginary axis. -/
theorem eq_norm_mul_I_or {z : ℂ} (hz : z.re = 0) :
    z = ‖z‖ * Complex.I ∨ z = ‖z‖ * -Complex.I := by
  have h : ‖z‖ = |z.im| := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hz]
    simp [Real.sqrt_sq_eq_abs]
  rcases le_total 0 z.im with h1 | h1
  · left
    rw [h, abs_of_nonneg h1]
    exact Complex.ext (by simp [hz]) (by simp)
  · right
    rw [h, abs_of_nonpos h1]
    exact Complex.ext (by simp [hz]) (by simp)

/-- The segments are closed. -/
theorem isClosed_twoRays : IsClosed twoRays :=
  (isClosed_eq Complex.continuous_re continuous_const).inter
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))

/-- The segments do not contain zero. -/
theorem im_ne_zero_of_mem_twoRays {z : ℂ} (hz : z ∈ twoRays) : z.im ≠ 0 := fun h => by
  have h2 := hz.2.1
  rw [Complex.ext (w := 0) hz.1 h] at h2
  norm_num at h2

/-- The segments are smooth curves, transverse to the unit circle. -/
theorem isNeatCurve_twoRays : IsNeatCurve (twoRays \ closedBall 0 (1 / 2)) := by
  rintro z ⟨hz, hz'⟩
  rw [mem_closedBall_zero_iff, not_le] at hz'
  refine ⟨{q | 1 / 2 < ‖q‖ ∧ q.im ≠ 0}, Complex.re, ?_, ⟨hz', im_ne_zero_of_mem_twoRays hz⟩,
    Complex.reCLM.contDiff, fun q hq => ⟨Complex.I * q, fun _ => by simp; ring, ?_⟩, ?_⟩
  · exact (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_ne_fun Complex.continuous_im continuous_const)
  · have : fderiv ℝ Complex.re q = Complex.reCLM := Complex.reCLM.hasFDerivAt.fderiv
    rw [this]
    simpa using hq.2
  · ext q
    constructor
    · rintro ⟨⟨⟨h1, -, h3⟩, -⟩, h5⟩
      exact ⟨h5, mem_closedBall_zero_iff.2 h3, h1⟩
    · rintro ⟨h5, h3, h1⟩
      refine ⟨⟨⟨h1, h5.1.le, mem_closedBall_zero_iff.1 h3⟩, ?_⟩, h5⟩
      rw [mem_closedBall_zero_iff, not_le]
      exact h5.1

/-- The two segments are the components. -/
theorem mem_connectedComponentIn_twoRays_iff {z w : ℂ} (hz : z ∈ twoRays) (hw : w ∈ twoRays) :
    w ∈ connectedComponentIn twoRays z ↔ 0 < z.im * w.im := by
  have key : IsPreconnected {z | z ∈ twoRays ∧ 0 < z.im} := by
    have : {z | z ∈ twoRays ∧ 0 < z.im} = (fun t : ℝ => t * Complex.I) '' Icc (1 / 2) 1 := by
      ext z
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        refine ⟨‖z‖, ⟨h2, h3⟩, ?_⟩
        rcases eq_norm_mul_I_or h1 with h | h
        · exact h.symm
        · have h5 : z.im = -‖z‖ := by
            conv_lhs => rw [h]
            simp
          linarith
      · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
        have ht : 0 < t := by linarith
        simp [twoRays, abs_of_pos ht, ht, h2]
        simpa using h1
    rw [this]
    exact isPreconnected_Icc.image _ (by fun_prop)
  refine mem_connectedComponentIn_iff_of_sign (f := Complex.im) Complex.continuous_im.continuousOn
    (fun z => im_ne_zero_of_mem_twoRays) key ?_ hz hw
  convert key.image (-·) (by fun_prop) using 1
  ext z
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨-z, ⟨⟨by simpa using h1, by rwa [norm_neg], by rwa [norm_neg]⟩, by simpa using h4⟩,
      neg_neg z⟩
  · rintro ⟨w, ⟨⟨h1, h2, h3⟩, h4⟩, rfl⟩
    exact ⟨⟨by simpa using h1, by rwa [norm_neg], by rwa [norm_neg]⟩, by simpa using h4⟩

/-- The right half of the annulus is connected. -/
theorem isPreconnected_rightHalf : IsPreconnected {z | z ∈ twoHalves ∧ 0 < z.re} := by
  have h : {z | z ∈ twoHalves ∧ 0 < z.re} =
      (fun x : ℝ × ℝ => (x.1 * Complex.exp (x.2 * Complex.I) : ℂ)) ''
        (Icc (1 / 2) 1 ×ˢ Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
    ext z
    constructor
    · rintro ⟨⟨h1, h2, -⟩, h3⟩
      refine ⟨(‖z‖, z.arg), ⟨⟨h1, h2⟩, ?_⟩, Complex.norm_mul_exp_arg_mul_I z⟩
      exact abs_lt.1 ((Complex.abs_arg_lt_pi_div_two_iff).2 (Or.inl h3))
    · rintro ⟨⟨r, θ⟩, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      simp only at h1 h2 h3 ⊢
      have hr : 0 < r := by linarith
      have h4 : 0 < (r * Complex.exp (θ * Complex.I) : ℂ).re := by
        simpa [Complex.exp_ofReal_mul_I_re] using mul_pos hr (Real.cos_pos_of_mem_Ioo h3)
      have h5 : ‖(r * Complex.exp (θ * Complex.I) : ℂ)‖ = r := by
        simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]
      exact ⟨⟨by rw [h5]; exact h1, by rw [h5]; exact h2, h4.ne'⟩, h4⟩
  rw [h]
  exact (isPreconnected_Icc.prod isPreconnected_Ioo).image _ (by fun_prop)

/-- The right and the left half are the components of the rest of the annulus. -/
theorem mem_connectedComponentIn_twoHalves_iff {z w : ℂ} (hz : z ∈ twoHalves)
    (hw : w ∈ twoHalves) : w ∈ connectedComponentIn twoHalves z ↔ 0 < z.re * w.re := by
  refine mem_connectedComponentIn_iff_of_sign (f := Complex.re) Complex.continuous_re.continuousOn
    (fun z hz => hz.2.2) isPreconnected_rightHalf ?_ hz hw
  convert isPreconnected_rightHalf.image (-·) (by fun_prop) using 1
  ext z
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨-z, ⟨⟨by rwa [norm_neg], by rwa [norm_neg], by simpa using h3⟩, by simpa using h4⟩,
      neg_neg z⟩
  · rintro ⟨w, ⟨⟨h1, h2, h3⟩, h4⟩, rfl⟩
    exact ⟨⟨by rwa [norm_neg], by rwa [norm_neg], by simpa using h3⟩, by simpa using h4⟩

end RefinedNotions
