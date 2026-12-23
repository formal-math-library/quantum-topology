/-
Logarithms cut along the radii of a disc with holes.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Collar
import Canon.Lemmas.ContinuousLog.Basic

/-!
# Logarithms cut along radii

The difference with a point of a circle, normalised by the centre of the circle, has a logarithm
which is continuous off the radius at that point and jumps by `2 π i` across it.

## Main definitions and results

* `BarNatan.HoledDisc.cutLog`: the logarithm.
* `BarNatan.HoledDisc.eventually_sub_eq`: the jump.
-/

open Set Metric Filter Topology
open scoped Real

noncomputable section

namespace BarNatan.HoledDisc

variable {ι : Type} (H : HoledDisc ι)

/-- The sense in which the circles are run through: clockwise for the outer circle and
counterclockwise for the boundary of a hole. -/
def sense (c : Option ι) : ℝ := c.elim (-1) fun _ => 1

/-- The difference with the centre of a hole, or a constant for the outer circle. -/
def pole (c : Option ι) (v : Circle) (q : ℂ) : ℂ := c.elim (v : ℂ) fun i => H.centre i - q

/-- The logarithm cut along the radius at the point `v` of the circle `c`. -/
def cutLog (c : Option ι) (v : Circle) (q : ℂ) : ℂ :=
  Complex.log ((H.circleMap c v - q) / H.pole c v q)

variable {H} {c : Option ι} {v : Circle} {q : ℂ}

theorem pole_ne_zero (hq : ∀ i, q ≠ H.centre i) : H.pole c v q ≠ 0 := by
  cases c with
  | none => exact v.coe_ne_zero
  | some i => exact sub_ne_zero.2 (hq i).symm

theorem continuous_pole : Continuous (H.pole c v) := by
  cases c with
  | none => exact continuous_const
  | some i => exact continuous_const.sub continuous_id

theorem exp_cutLog (hq : ∀ i, q ≠ H.centre i) (hv : q ≠ H.circleMap c v) :
    Complex.exp (H.cutLog c v q) = (H.circleMap c v - q) / H.pole c v q :=
  Complex.exp_log (div_ne_zero (sub_ne_zero.2 hv.symm) (pole_ne_zero hq))

/-- The logarithm is continuous off the radius. -/
theorem continuousAt_cutLog (hq : ∀ i, q ≠ H.centre i) (hv : ∀ s, 0 ≤ s → q ≠ H.spoke c v s) :
    ContinuousAt (H.cutLog c v) q := by
  have hp := pole_ne_zero (c := c) (v := v) hq
  refine ContinuousAt.clog ((continuousAt_const.sub continuousAt_id).div
    continuous_pole.continuousAt hp) ?_
  by_contra hne
  rw [Complex.mem_slitPlane_iff_not_le_zero, not_not, Complex.le_def] at hne
  obtain ⟨hre, him⟩ := hne
  set a := -((H.circleMap c v - q) / H.pole c v q).re with ha
  have ha0 : 0 ≤ a := by simpa [ha] using hre
  have h1 : H.circleMap c v - q = -(a : ℂ) * H.pole c v q := by
    have : (H.circleMap c v - q) / H.pole c v q = -(a : ℂ) := Complex.ext (by simp [ha])
      (by simpa using him)
    rw [← this, div_mul_cancel₀ _ hp]
  have h2 : (1 + a : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1 + a : ℝ) ≠ 0)
  refine hv a ha0 ?_
  cases c with
  | none =>
    simp only [circleMap, pole, Option.elim_none, zero_add, Complex.ofReal_one, one_mul] at h1
    simp only [spoke, Option.elim_none, zero_add]
    push_cast
    linear_combination -h1
  | some i =>
    simp only [circleMap, pole, Option.elim_some] at h1
    simp only [spoke, Option.elim_some]
    push_cast
    field_simp
    linear_combination -h1

/-- The quotient whose logarithm is taken, in polar coordinates. -/
theorem div_pole_spoke {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    (H.circleMap c v - H.spoke c (v * Circle.exp (sense c * t)) s) /
      H.pole c v (H.spoke c (v * Circle.exp (sense c * t)) s) =
        1 - (1 + s) * Complex.exp (-t * Complex.I) := by
  have hv := v.coe_ne_zero
  have h2 : (1 + s : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1 + s : ℝ) ≠ 0)
  cases c with
  | none =>
    simp only [circleMap, spoke, pole, sense, Option.elim_none, zero_add, Circle.coe_mul,
      Circle.coe_exp]
    push_cast
    field_simp
  | some i =>
    have hr : (H.radius i : ℂ) ≠ 0 := by exact_mod_cast (H.radius_pos i).ne'
    simp only [circleMap, spoke, pole, sense, Option.elim_some, Circle.coe_mul,
      Circle.coe_exp]
    rw [neg_mul, Complex.exp_neg]
    push_cast
    have := Complex.exp_ne_zero (t * Complex.I)
    field_simp
    ring

/-- The opposite of a small positive number is small and not zero. -/
theorem tendsto_neg_nhdsNE : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with t ht using (neg_lt_zero.2 ht).ne

/-- The jump of the logarithm across the radius. -/
theorem tendsto_cutLog_sub :
    Tendsto (fun t : ℝ => H.cutLog c v (H.spoke c (v * Circle.exp (sense c * t)) (1 / 2)) -
      H.cutLog c v (H.spoke c (v * Circle.exp (sense c * -t)) (1 / 2))) (𝓝[>] 0)
      (𝓝 (2 * π * Complex.I)) := by
  have h1 : ∀ t : ℝ, H.cutLog c v (H.spoke c (v * Circle.exp (sense c * t)) (1 / 2)) =
      Complex.log (1 - (3 / 2) * Complex.exp (-t * Complex.I)) := fun t => by
    rw [cutLog, div_pole_spoke (by norm_num)]
    norm_num
  have him : ∀ t : ℝ, (1 - (3 / 2) * Complex.exp (-t * Complex.I)).im = 3 / 2 * Real.sin t := by
    intro t
    have h3 : -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h4 : (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by norm_num
    rw [h3, h4, Complex.sub_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    simp
  have hc : ∀ ε : ℝ, Tendsto (fun t : ℝ => 1 - (3 / 2) * Complex.exp (-(ε * t : ℝ) * Complex.I))
      (𝓝[>] 0) (𝓝 (-1 / 2)) := fun ε => by
    have h2 : Continuous fun t : ℝ => 1 - (3 / 2) * Complex.exp (-(ε * t : ℝ) * Complex.I) := by
      fun_prop
    have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    norm_num at h3 ⊢
    exact h3
  have hsin : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < Real.sin t := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
    exact Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
  have hp := (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero (z := -1 / 2)
    (by norm_num) (by norm_num)).comp (tendsto_nhdsWithin_iff.2 ⟨hc 1, by
      filter_upwards [hsin] with t ht
      rw [one_mul, him]
      positivity⟩)
  have hn := (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := -1 / 2)
    (by norm_num) (by norm_num)).comp (tendsto_nhdsWithin_iff.2 ⟨hc (-1), by
      filter_upwards [hsin] with t ht
      rw [neg_one_mul, him, Real.sin_neg]
      linarith⟩)
  have h5 := hp.sub hn
  rw [add_sub_sub_cancel, ← two_mul, ← mul_assoc] at h5
  refine h5.congr fun t => ?_
  rw [h1, h1]
  simp

/-- A function which differs from a multiple of the logarithm by a continuous function, and whose
exponential is constant along the neighbouring radii, has this jump on the circle. -/
theorem eventually_sub_eq {V : ℂ → ℂ} {z : ℤ} {e : ℂ}
    (hV : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) (1 / 2),
      ContinuousAt V (H.spoke c (v * Circle.exp (sense c * t)) s) ∧
        Complex.exp (V (H.spoke c (v * Circle.exp (sense c * t)) s)) = e)
    (hE : ContinuousAt (fun q => V q - z * H.cutLog c v q) (H.spoke c v (1 / 2))) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), V (H.circleMap c (v * Circle.exp (sense c * t))) -
      V (H.circleMap c (v * Circle.exp (sense c * -t))) = z * (2 * π * Complex.I) := by
  -- the function does not change along the radii
  have hV' : ∀ᶠ t in 𝓝[≠] (0 : ℝ), V (H.circleMap c (v * Circle.exp (sense c * t))) =
        V (H.spoke c (v * Circle.exp (sense c * t)) (1 / 2)) ∧
      Complex.exp (V (H.circleMap c (v * Circle.exp (sense c * t)))) = e := by
    filter_upwards [hV] with t ht
    set w := v * Circle.exp (sense c * t)
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by norm_num
    have h1 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by norm_num
    obtain ⟨n, hn⟩ := ContinuousLog.exists_int_of_exp_eq (s := H.spoke c w '' Icc 0 (1 / 2))
      (isPreconnected_Icc.image _ fun s hs =>
        (continuousAt_spoke continuousAt_const continuousAt_id hs.1).continuousWithinAt)
      (φ := V) (ψ := fun _ => V (H.spoke c w 0))
      (by rintro _ ⟨s, hs, rfl⟩; exact (ht s hs).1.continuousWithinAt) continuousOn_const
      (by rintro _ ⟨s, hs, rfl⟩; rw [(ht s hs).2, (ht 0 h0).2]) (mem_image_of_mem _ h0)
    rw [← H.spoke_zero c w]
    exact ⟨by rw [hn _ (mem_image_of_mem _ h0), hn _ (mem_image_of_mem _ h1)], (ht 0 h0).2⟩
  set E : ℂ → ℂ := fun q => V q - z * H.cutLog c v q with hEdef
  have hsp : ∀ ε : ℝ, Tendsto (fun t : ℝ => E (H.spoke c (v * Circle.exp (sense c * (ε * t)))
      (1 / 2))) (𝓝[>] 0) (𝓝 (E (H.spoke c v (1 / 2)))) := fun ε => by
    have h1 : Continuous fun t : ℝ => H.spoke c (v * Circle.exp (sense c * (ε * t))) (1 / 2) := by
      unfold spoke
      fun_prop
    refine hE.tendsto.comp ?_
    simpa using (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h1 := (tendsto_cutLog_sub (H := H) (c := c) (v := v)).const_mul (z : ℂ)
  have h2 := h1.add ((hsp 1).sub (hsp (-1)))
  rw [sub_self, add_zero] at h2
  have hpos := hV'.filter_mono (nhdsGT_le_nhdsNE 0)
  have hneg := tendsto_neg_nhdsNE.eventually hV'
  have h3 : Tendsto (fun t : ℝ => V (H.circleMap c (v * Circle.exp (sense c * t))) -
      V (H.circleMap c (v * Circle.exp (sense c * -t)))) (𝓝[>] 0)
      (𝓝 (z * (2 * π * Complex.I))) := by
    refine h2.congr' ?_
    filter_upwards [hpos, hneg] with t ht ht'
    rw [ht.1, ht'.1]
    simp only [hEdef, one_mul, neg_one_mul]
    ring
  have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h4 := h3.div_const (2 * π * Complex.I)
  rw [mul_div_cancel_right₀ _ hpi] at h4
  filter_upwards [hpos, hneg, Metric.tendsto_nhds.1 h4 1 one_pos] with t ht ht' h5
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (ht.2.trans ht'.2.symm)
  rw [hn, add_sub_cancel_left] at h5 ⊢
  rw [mul_div_cancel_right₀ _ hpi, dist_eq_norm, ← Int.cast_sub, Complex.norm_intCast] at h5
  have h6 : |n - z| < 1 := by exact_mod_cast h5
  rw [Int.abs_lt_one_iff, sub_eq_zero] at h6
  rw [h6]

end BarNatan.HoledDisc
