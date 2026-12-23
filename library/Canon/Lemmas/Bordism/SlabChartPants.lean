/-
Slab charts: the band chart of a raw pair of pants.
-/
import Canon.Lemmas.Bordism.SlabChartPieces
import Canon.Lemmas.Knot.ChartNormalChange

/-!
# Slab charts: the band chart of a raw pair of pants

A raw pair of pants `d` in a two-dimensional bordism `W` is a map of the standard pair of pants
of the complex plane, the closed unit disc without the open discs of radius `1 / 12` about
`-1 / 4` and `1 / 4`.  Suppose that a function `f` on `W` is low on the two inner circles and
high on the unit circle, or the other way around.  Composed with a plateau function, the height
`f ∘ d` is constant near the three boundary circles and extends to a smooth function on the
whole plane, constant on the two closed holes and outside the unit disc
(`BordismB.IsRawPants.exists_planeHeight`).  The plane punctured at the centre `-1 / 4` of the
first hole is the strip in the polar coordinates `BordismB.pantsPolar`, in which the closed first
hole is a half plane and the band `0 ≤ u ≤ 1` reaches beyond the unit disc.  Read in these
coordinates, the extended height and `d` form a band chart of the image of `d`.

* `BordismB.pantsPolar`: the polar coordinates, with their elementary properties: invariance
  under the deck translations, injectivity up to them, surjectivity, smoothness and the sign of
  the determinant of the differential.
* `BordismB.IsRawPants.exists_planeHeight`: the extended height is smooth.
* `BordismB.IsRawPants.isBandChart_pantsPolar`: the band chart of an extended height.
* `BordismB.IsRawPants.exists_isBandChart`, `BordismB.IsRawPants.exists_isBandChart_reverse`: the
  band chart of a raw pair of pants whose inner circles are low and whose outer circle is high,
  and of one whose outer circle is low and whose inner circles are high.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

/-! ### Polar coordinates about the centre of the first hole -/

/-- The polar coordinates of the plane punctured at the centre `-1 / 4` of the first hole of the
standard pair of pants: the point `(t, u)` of the strip goes to
`-1 / 4 + exp (σ + e (u log 15 + i t)) / 12`.  For `e = 1` and `σ = 0` the band `0 ≤ u ≤ 1`
becomes the annulus between the first inner circle and the circle of radius `5 / 4` about its
centre, which contains the unit disc; for `e = -1` and `σ = log 15` the band is turned
around. -/
def pantsPolar (e σ : ℝ) (p : ℝ × ℝ) : ℂ :=
  -1 / 4 + 1 / 12 * Complex.exp ((σ : ℂ) + e * (((p.2 * Real.log 15 : ℝ) : ℂ) + p.1 * Complex.I))

/-- The logarithm of `15` is positive. -/
theorem log_fifteen_pos : 0 < Real.log 15 := Real.log_pos (by norm_num)

/-- The distance of a point in polar coordinates from the centre of the first hole. -/
theorem norm_pantsPolar_add (e σ : ℝ) (p : ℝ × ℝ) :
    ‖pantsPolar e σ p + 1 / 4‖ = 1 / 12 * Real.exp (σ + e * (p.2 * Real.log 15)) := by
  have h : pantsPolar e σ p + 1 / 4 = 1 / 12 * Complex.exp
      ((σ : ℂ) + e * (((p.2 * Real.log 15 : ℝ) : ℂ) + p.1 * Complex.I)) := by
    unfold pantsPolar
    ring
  rw [h, norm_mul, Complex.norm_exp]
  have h12 : ‖(1 / 12 : ℂ)‖ = 1 / 12 := by norm_num
  rw [h12]
  congr 2
  generalize Real.log 15 = L
  simp

/-- The polar coordinates are invariant under the deck translations. -/
theorem pantsPolar_add_deck {e : ℝ} (he : e = 1 ∨ e = -1) (σ : ℝ) (p : ℝ × ℝ) (k : ℤ) :
    pantsPolar e σ (p + Knot.deck k) = pantsPolar e σ p := by
  unfold pantsPolar
  congr 2
  rw [Complex.exp_eq_exp_iff_exists_int]
  rcases he with rfl | rfl
  · refine ⟨k, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, Knot.deck_fst, Knot.deck_snd, add_zero]
    push_cast
    ring
  · refine ⟨-k, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, Knot.deck_fst, Knot.deck_snd, add_zero]
    push_cast
    ring

/-- The polar coordinates identify only deck translates. -/
theorem exists_eq_add_deck_of_pantsPolar_eq {e : ℝ} (he : e = 1 ∨ e = -1) {σ : ℝ}
    {p p' : ℝ × ℝ} (h : pantsPolar e σ p = pantsPolar e σ p') :
    ∃ k : ℤ, p = p' + Knot.deck k := by
  have h1 : Complex.exp ((σ : ℂ) + e * (((p.2 * Real.log 15 : ℝ) : ℂ) + p.1 * Complex.I)) =
      Complex.exp ((σ : ℂ) + e * (((p'.2 * Real.log 15 : ℝ) : ℂ) + p'.1 * Complex.I)) := by
    unfold pantsPolar at h
    have h2 := add_left_cancel h
    exact mul_left_cancel₀ (by norm_num) h2
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have hL := log_fifteen_pos
  generalize Real.log 15 = L at hn hL
  have hre := congrArg Complex.re hn
  have him := congrArg Complex.im hn
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
    Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul, mul_one, add_zero, zero_add,
    sub_zero] at hre him
  have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  have h2 : p.2 = p'.2 := by
    have h3 : e * (p.2 * L) = e * (p'.2 * L) := by linarith
    exact mul_right_cancel₀ hL.ne' (mul_left_cancel₀ he0 h3)
  rcases he with rfl | rfl
  · refine ⟨n, Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_add, Knot.deck_fst]
      linarith
    · simp only [Prod.snd_add, Knot.deck_snd, add_zero]
      exact h2
  · refine ⟨-n, Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_add, Knot.deck_fst]
      push_cast
      linarith
    · simp only [Prod.snd_add, Knot.deck_snd, add_zero]
      exact h2

/-- Every point of the plane other than the centre of the first hole has polar coordinates. -/
theorem exists_pantsPolar_eq {e : ℝ} (he : e = 1 ∨ e = -1) (σ : ℝ) {z : ℂ}
    (hz : z ≠ -1 / 4) : ∃ p : ℝ × ℝ, pantsPolar e σ p = z := by
  have hne : 12 * (z + 1 / 4) ≠ 0 := by
    refine mul_ne_zero (by norm_num) fun h => hz ?_
    linear_combination h
  have hL := log_fifteen_pos
  have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  set w := Complex.log (12 * (z + 1 / 4)) with hw
  refine ⟨(w.im / e, (w.re - σ) / (e * Real.log 15)), ?_⟩
  have h1 : (σ : ℂ) + e * ((((w.re - σ) / (e * Real.log 15) * Real.log 15 : ℝ) : ℂ) +
      ((w.im / e : ℝ) : ℂ) * Complex.I) = w := by
    generalize Real.log 15 = L at hL
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, sub_zero]
      field_simp
      ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_add]
      field_simp
  unfold pantsPolar
  rw [h1, hw, Complex.exp_log hne]
  ring

/-- The polar coordinates are smooth. -/
theorem contDiff_pantsPolar (e σ : ℝ) : ContDiff ℝ ∞ (pantsPolar e σ) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((p.2 * Real.log 15 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_snd.mul contDiff_const)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  exact contDiff_const.add (contDiff_const.mul (Complex.contDiff_exp.comp
    (contDiff_const.add (contDiff_const.mul (h1.add (h2.mul contDiff_const))))))

/-- The polar coordinates, read in the complex coordinate `u + i t` of the strip, are smooth. -/
theorem contDiff_pantsPolar_swap (e σ : ℝ) :
    ContDiff ℝ ∞ fun z : ℂ => pantsPolar e σ (z.im, z.re) :=
  (contDiff_pantsPolar e σ).comp (Complex.imCLM.contDiff.prodMk Complex.reCLM.contDiff)

/-- The polar coordinates, read in the complex coordinate `u + i t` of the strip, have a
differential of positive determinant: it is `log 15` times the square of the distance from the
centre of the first hole. -/
theorem det_fderiv_pantsPolar_pos {e : ℝ} (he : e = 1 ∨ e = -1) (σ : ℝ) (z : ℂ) :
    0 < (fderiv ℝ (fun z : ℂ => pantsPolar e σ (z.im, z.re)) z).det := by
  have hL := log_fifteen_pos
  unfold pantsPolar
  generalize Real.log 15 = L at hL ⊢
  -- the linear part of the exponent
  let Λ : ℂ →L[ℝ] ℂ :=
    (e * L) • Complex.reCLM.smulRight (1 : ℂ) + e • Complex.imCLM.smulRight Complex.I
  have hΛ : ∀ h : ℂ, Λ h = e * (((h.re * L : ℝ) : ℂ) + h.im * Complex.I) := by
    intro h
    simp only [Λ, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, Complex.real_smul]
    push_cast
    ring
  have h1 : HasFDerivAt (fun z : ℂ => (σ : ℂ) + Λ z) Λ z := Λ.hasFDerivAt.const_add _
  have h2 := ((h1.cexp).const_mul (1 / 12 : ℂ)).const_add (-1 / 4 : ℂ)
  have h3 : (fun z : ℂ => -1 / 4 + 1 / 12 * Complex.exp ((σ : ℂ) +
      e * (((z.re * L : ℝ) : ℂ) + z.im * Complex.I))) =
      fun z : ℂ => -1 / 4 + 1 / 12 * Complex.exp ((σ : ℂ) + Λ z) := by
    funext z
    rw [hΛ]
  rw [h3, h2.fderiv, Complex.det_continuousLinearMap]
  set c : ℂ := 1 / 12 * Complex.exp ((σ : ℂ) + Λ z) with hc
  have hc0 : c ≠ 0 := mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  have hB1 : ((1 / 12 : ℂ) • Complex.exp ((σ : ℂ) + Λ z) • Λ) 1 = c * ((e * L : ℝ) : ℂ) := by
    rw [smul_apply, smul_apply, hΛ 1, smul_eq_mul, smul_eq_mul]
    simp only [Complex.one_re, Complex.one_im, one_mul, Complex.ofReal_zero, zero_mul, add_zero]
    push_cast
    ring
  have hBI : ((1 / 12 : ℂ) • Complex.exp ((σ : ℂ) + Λ z) • Λ) Complex.I =
      c * ((e : ℂ) * Complex.I) := by
    rw [smul_apply, smul_apply, hΛ Complex.I, smul_eq_mul, smul_eq_mul]
    simp only [Complex.I_re, Complex.I_im, zero_mul, Complex.ofReal_zero, zero_add,
      Complex.ofReal_one, one_mul]
    ring
  rw [hB1, hBI]
  have hdet : (c * ((e * L : ℝ) : ℂ)).re * (c * ((e : ℂ) * Complex.I)).im -
      (c * ((e : ℂ) * Complex.I)).re * (c * ((e * L : ℝ) : ℂ)).im =
      e ^ 2 * L * Complex.normSq c := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.normSq_apply, mul_zero, mul_one, sub_zero, add_zero,
      zero_add, zero_sub]
    ring
  rw [hdet]
  have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  rw [he2, one_mul]
  exact mul_pos hL (Complex.normSq_pos.2 hc0)

/-- A point outside the open unit disc is far from the centre of the first hole. -/
theorem three_quarters_le_norm_add {z : ℂ} (hz : 1 ≤ ‖z‖) : 3 / 4 ≤ ‖z + 1 / 4‖ := by
  have h := norm_sub_norm_le z (-(1 / 4) : ℂ)
  rw [sub_neg_eq_add, norm_neg] at h
  have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  rw [h4] at h
  linarith

/-- A point outside the open unit disc is far from the centre of the second hole. -/
theorem three_quarters_le_norm_sub {z : ℂ} (hz : 1 ≤ ‖z‖) : 3 / 4 ≤ ‖z - 1 / 4‖ := by
  have h := norm_sub_norm_le z (1 / 4 : ℂ)
  have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  rw [h4] at h
  linarith

/-- **The height of a raw pair of pants, extended to the plane.**  Let `d` be a raw pair of
pants, `ν` a smooth function which is the constant `cin` on an open set that contains the
values of `f ∘ d` on the two inner circles, and the constant `cout` on an open set that contains
its values on the unit circle.  Then the function which is `cout` outside the open unit disc,
`ν ∘ f ∘ d` at the interior points of the pair of pants and `cin` on the two closed holes is
smooth on the plane. -/
theorem IsRawPants.exists_planeHeight {W : BordismB M N} {f : W.carrier → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) {d : ℂ → W.carrier} (hd : IsRawPants W d)
    {ν : ℝ → ℝ} (hν : ContDiff ℝ ∞ ν) {Sin Sout : Set ℝ} (hSin : IsOpen Sin)
    (hSout : IsOpen Sout) {cin cout : ℝ} (hνin : ∀ s ∈ Sin, ν s = cin)
    (hνout : ∀ s ∈ Sout, ν s = cout)
    (hin : ∀ z ∈ pantsDomain, ‖z + 1 / 4‖ = 1 / 12 ∨ ‖z - 1 / 4‖ = 1 / 12 → f (d z) ∈ Sin)
    (hout : ∀ z : ℂ, ‖z‖ = 1 → f (d z) ∈ Sout) :
    ∃ G : ℂ → ℝ, ContDiff ℝ ∞ G ∧ (∀ z, 1 ≤ ‖z‖ → G z = cout) ∧
      (∀ z, ‖z‖ < 1 → 1 / 12 < ‖z + 1 / 4‖ → 1 / 12 < ‖z - 1 / 4‖ → G z = ν (f (d z))) ∧
      ∀ z, ‖z‖ < 1 → ¬ (1 / 12 < ‖z + 1 / 4‖ ∧ 1 / 12 < ‖z - 1 / 4‖) → G z = cin := by
  classical
  let G : ℂ → ℝ := fun z => if 1 ≤ ‖z‖ then cout else
    if 1 / 12 < ‖z + 1 / 4‖ ∧ 1 / 12 < ‖z - 1 / 4‖ then ν (f (d z)) else cin
  have hG1 : ∀ z, 1 ≤ ‖z‖ → G z = cout := fun z hz => if_pos hz
  have hG2 : ∀ z, ‖z‖ < 1 → 1 / 12 < ‖z + 1 / 4‖ → 1 / 12 < ‖z - 1 / 4‖ →
      G z = ν (f (d z)) := fun z hz h1 h2 => by
    simp only [G]
    rw [if_neg (not_le.2 hz), if_pos ⟨h1, h2⟩]
  have hG3 : ∀ z, ‖z‖ < 1 → ¬ (1 / 12 < ‖z + 1 / 4‖ ∧ 1 / 12 < ‖z - 1 / 4‖) → G z = cin :=
    fun z hz h => by
      simp only [G]
      rw [if_neg (not_le.2 hz), if_neg h]
  refine ⟨G, ?_, hG1, hG2, hG3⟩
  rw [contDiff_iff_contDiffAt]
  intro z₀
  have hc0 : Continuous fun z : ℂ => ‖z‖ := continuous_norm
  have hcp : Continuous fun z : ℂ => ‖z + 1 / 4‖ := (continuous_id.add continuous_const).norm
  have hcm : Continuous fun z : ℂ => ‖z - 1 / 4‖ := (continuous_id.sub continuous_const).norm
  have hcf : Continuous f := hf.continuous
  rcases lt_trichotomy ‖z₀‖ 1 with h0 | h0 | h0
  · by_cases hint : 1 / 12 < ‖z₀ + 1 / 4‖ ∧ 1 / 12 < ‖z₀ - 1 / 4‖
    · -- an interior point: the height is `ν ∘ f ∘ d` nearby
      have hev : G =ᶠ[𝓝 z₀] fun z => ν (f (d z)) := by
        filter_upwards [hc0.continuousAt.eventually_lt continuousAt_const h0,
          continuousAt_const.eventually_lt hcp.continuousAt hint.1,
          continuousAt_const.eventually_lt hcm.continuousAt hint.2] with z hz0 hzp hzm
        exact hG2 z hz0 hzp hzm
      have hdz : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ d z₀ :=
        (hd.isPlaneDiffeoAt z₀ h0 hint.1 hint.2).1.contMDiffAt
      have hfd : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun z => f (d z)) z₀ :=
        hf.contMDiffAt.comp z₀ hdz
      have hfd' : ContDiffAt ℝ ∞ (fun z => f (d z)) z₀ := contMDiffAt_iff_contDiffAt.1 hfd
      exact (hν.contDiffAt.comp z₀ hfd').congr_of_eventuallyEq hev
    · by_cases hP : z₀ ∈ pantsDomain
      · -- a point of an inner circle: the height is `cin` nearby
        have hcirc : ‖z₀ + 1 / 4‖ = 1 / 12 ∨ ‖z₀ - 1 / 4‖ = 1 / 12 := by
          by_contra hcon
          rw [not_or] at hcon
          exact hint ⟨lt_of_le_of_ne hP.2.1 (Ne.symm hcon.1),
            lt_of_le_of_ne hP.2.2 (Ne.symm hcon.2)⟩
        have hcw : ContinuousWithinAt (fun z => f (d z)) pantsDomain z₀ :=
          hcf.continuousAt.comp_continuousWithinAt (hd.continuousOn z₀ hP)
        have hev1 : ∀ᶠ z in 𝓝[pantsDomain] z₀, f (d z) ∈ Sin :=
          hcw (hSin.mem_nhds (hin z₀ hP hcirc))
        rw [eventually_nhdsWithin_iff] at hev1
        have hev : G =ᶠ[𝓝 z₀] fun _ => cin := by
          filter_upwards [hev1, hc0.continuousAt.eventually_lt continuousAt_const h0]
            with z hz1 hz0
          by_cases hz : 1 / 12 < ‖z + 1 / 4‖ ∧ 1 / 12 < ‖z - 1 / 4‖
          · rw [hG2 z hz0 hz.1 hz.2]
            exact hνin _ (hz1 ⟨hz0.le, hz.1.le, hz.2.le⟩)
          · exact hG3 z hz0 hz
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · -- a point of an open hole: the height is `cin` nearby
        have hopen : ‖z₀ + 1 / 4‖ < 1 / 12 ∨ ‖z₀ - 1 / 4‖ < 1 / 12 := by
          by_contra hcon
          rw [not_or, not_lt, not_lt] at hcon
          exact hP ⟨h0.le, hcon.1, hcon.2⟩
        have hev : G =ᶠ[𝓝 z₀] fun _ => cin := by
          rcases hopen with h | h
          · filter_upwards [hc0.continuousAt.eventually_lt continuousAt_const h0,
              hcp.continuousAt.eventually_lt continuousAt_const h] with z hz0 hz
            exact hG3 z hz0 fun hh => lt_irrefl _ (hh.1.trans hz)
          · filter_upwards [hc0.continuousAt.eventually_lt continuousAt_const h0,
              hcm.continuousAt.eventually_lt continuousAt_const h] with z hz0 hz
            exact hG3 z hz0 fun hh => lt_irrefl _ (hh.2.trans hz)
        exact contDiffAt_const.congr_of_eventuallyEq hev
  · -- a point of the unit circle: the height is `cout` nearby
    have hp : (1 / 12 : ℝ) < ‖z₀ + 1 / 4‖ :=
      lt_of_lt_of_le (by norm_num) (three_quarters_le_norm_add h0.ge)
    have hm : (1 / 12 : ℝ) < ‖z₀ - 1 / 4‖ :=
      lt_of_lt_of_le (by norm_num) (three_quarters_le_norm_sub h0.ge)
    have hP : z₀ ∈ pantsDomain := ⟨h0.le, hp.le, hm.le⟩
    have hcw : ContinuousWithinAt (fun z => f (d z)) pantsDomain z₀ :=
      hcf.continuousAt.comp_continuousWithinAt (hd.continuousOn z₀ hP)
    have hev1 : ∀ᶠ z in 𝓝[pantsDomain] z₀, f (d z) ∈ Sout :=
      hcw (hSout.mem_nhds (hout z₀ h0))
    rw [eventually_nhdsWithin_iff] at hev1
    have hev : G =ᶠ[𝓝 z₀] fun _ => cout := by
      filter_upwards [hev1, continuousAt_const.eventually_lt hcp.continuousAt hp,
        continuousAt_const.eventually_lt hcm.continuousAt hm] with z hz1 hzp hzm
      by_cases hz : 1 ≤ ‖z‖
      · exact hG1 z hz
      · rw [hG2 z (not_le.1 hz) hzp hzm]
        exact hνout _ (hz1 ⟨(not_le.1 hz).le, hzp.le, hzm.le⟩)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · -- a point outside the closed unit disc: the height is `cout` nearby
    have hev : G =ᶠ[𝓝 z₀] fun _ => cout := by
      filter_upwards [continuousAt_const.eventually_lt hc0.continuousAt h0] with z hz
      exact hG1 z hz.le
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- A point of the closed first hole lies in the open unit disc. -/
theorem norm_lt_one_of_norm_add_le {z : ℂ} (hz : ‖z + 1 / 4‖ ≤ 1 / 12) : ‖z‖ < 1 := by
  have h := norm_sub_le (z + 1 / 4) (1 / 4 : ℂ)
  rw [add_sub_cancel_right] at h
  have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  rw [h4] at h
  linarith

/-- A point at distance at least `5 / 4` from the centre of the first hole lies outside the open
unit disc. -/
theorem one_le_norm_of_le_norm_add {z : ℂ} (hz : 5 / 4 ≤ ‖z + 1 / 4‖) : 1 ≤ ‖z‖ := by
  have h := norm_add_le z (1 / 4 : ℂ)
  have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  rw [h4] at h
  linarith

/-- **The plateau height of a raw pair of pants on the plane.**  Let `μ` be a smooth function
with values in `[c₀, c₁] ⊆ (0, 1)` which is the identity on `[a, b]`, takes a value in `(a, b)`
only at the points of `(a, b)`, and is the constant `cin` on an open set, disjoint from
`(a, b)`, that contains the values of `f ∘ d` on the two inner circles of the raw pair of pants
`d`, and the constant `cout` on such a set for the unit circle; the two constants do not lie
in `(a, b)`.  Then there is a smooth function `G` on the plane with values in `(0, 1)`, equal to
`cout` outside the open unit disc and to `cin` on the closed first hole, which takes a value in
`(a, b)` exactly at the interior points of the pair of pants where `f ∘ d` does, and agrees
with `f ∘ d` there. -/
theorem IsRawPants.exists_planeHeight_of_plateau {W : BordismB M N} {f : W.carrier → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) {d : ℂ → W.carrier} (hd : IsRawPants W d)
    {a b c₀ c₁ : ℝ} (h0 : 0 < c₀) (h1 : c₁ < 1) {μ : ℝ → ℝ} (hμ : ContDiff ℝ ∞ μ)
    (hμid : ∀ s ∈ Icc a b, μ s = s) (hμmem : ∀ s, μ s ∈ Icc c₀ c₁)
    (hμab : ∀ s, μ s ∈ Ioo a b → s ∈ Ioo a b) {Sin Sout : Set ℝ} (hSin : IsOpen Sin)
    (hSout : IsOpen Sout) {cin cout : ℝ} (hcin : cin ∈ Icc c₀ c₁) (hcin' : cin ∉ Ioo a b)
    (hcout : cout ∈ Icc c₀ c₁) (hcout' : cout ∉ Ioo a b) (hμin : ∀ s ∈ Sin, μ s = cin)
    (hμout : ∀ s ∈ Sout, μ s = cout) (hSin' : ∀ s ∈ Sin, s ∉ Ioo a b)
    (hSout' : ∀ s ∈ Sout, s ∉ Ioo a b)
    (hin : ∀ z ∈ pantsDomain, ‖z + 1 / 4‖ = 1 / 12 ∨ ‖z - 1 / 4‖ = 1 / 12 → f (d z) ∈ Sin)
    (hout : ∀ z : ℂ, ‖z‖ = 1 → f (d z) ∈ Sout) :
    ∃ G : ℂ → ℝ, ContDiff ℝ ∞ G ∧ (∀ z, 1 ≤ ‖z‖ → G z = cout) ∧
      (∀ z, ‖z + 1 / 4‖ ≤ 1 / 12 → G z = cin) ∧ (∀ z, G z ∈ Ioo (0 : ℝ) 1) ∧
      (∀ z, G z ∈ Ioo a b →
        (‖z‖ < 1 ∧ 1 / 12 < ‖z + 1 / 4‖ ∧ 1 / 12 < ‖z - 1 / 4‖) ∧ f (d z) = G z) ∧
      ∀ z ∈ pantsDomain, f (d z) ∈ Ioo a b → G z ∈ Ioo a b := by
  obtain ⟨G, hG, hG1, hG2, hG3⟩ :=
    hd.exists_planeHeight hf hμ hSin hSout hμin hμout hin hout
  have hcase : ∀ z, G z = cout ∨ G z = cin ∨
      ((‖z‖ < 1 ∧ 1 / 12 < ‖z + 1 / 4‖ ∧ 1 / 12 < ‖z - 1 / 4‖) ∧ G z = μ (f (d z))) := by
    intro z
    by_cases hz : 1 ≤ ‖z‖
    · exact Or.inl (hG1 z hz)
    · by_cases hint : 1 / 12 < ‖z + 1 / 4‖ ∧ 1 / 12 < ‖z - 1 / 4‖
      · exact Or.inr (Or.inr ⟨⟨not_le.1 hz, hint.1, hint.2⟩,
          hG2 z (not_le.1 hz) hint.1 hint.2⟩)
      · exact Or.inr (Or.inl (hG3 z (not_le.1 hz) hint))
  have hsub : ∀ c ∈ Icc c₀ c₁, c ∈ Ioo (0 : ℝ) 1 := fun c hc =>
    ⟨lt_of_lt_of_le h0 hc.1, lt_of_le_of_lt hc.2 h1⟩
  refine ⟨G, hG, hG1, fun z hz => hG3 z (norm_lt_one_of_norm_add_le hz)
    fun hh => absurd hh.1 (not_lt.2 hz), fun z => ?_, fun z hz => ?_, fun z hz hfz => ?_⟩
  · rcases hcase z with h | h | ⟨-, h⟩
    · rw [h]
      exact hsub _ hcout
    · rw [h]
      exact hsub _ hcin
    · rw [h]
      exact hsub _ (hμmem _)
  · rcases hcase z with h | h | ⟨hint, h⟩
    · rw [h] at hz
      exact absurd hz hcout'
    · rw [h] at hz
      exact absurd hz hcin'
    · refine ⟨hint, ?_⟩
      rw [h] at hz ⊢
      exact (hμid _ (Ioo_subset_Icc_self (hμab _ hz))).symm
  · have hz0 : ‖z‖ < 1 := lt_of_le_of_ne hz.1 fun h => hSout' _ (hout z h) hfz
    have hzp : 1 / 12 < ‖z + 1 / 4‖ :=
      lt_of_le_of_ne hz.2.1 fun h => hSin' _ (hin z hz (Or.inl h.symm)) hfz
    have hzm : 1 / 12 < ‖z - 1 / 4‖ :=
      lt_of_le_of_ne hz.2.2 fun h => hSin' _ (hin z hz (Or.inr h.symm)) hfz
    rw [hG2 z hz0 hzp hzm, hμid _ (Ioo_subset_Icc_self hfz)]
    exact hfz

/-- **The band chart of a plane height in polar coordinates.**  Let `d` be a raw pair of pants
and `G` a smooth function on the plane with values in `(0, 1)` which takes a value in `(a, b)`
exactly at the interior points of the pair of pants where `f ∘ d` does, and agrees with `f ∘ d`
there.  If `G` is `c₀` on the image of the half plane `u ≤ 0` under the polar coordinates about
the centre of the first hole and `c₁` on the image of the half plane `1 ≤ u`, then `G` and `d`,
read in these coordinates, form a band chart of the image of `d`. -/
theorem IsRawPants.isBandChart_pantsPolar {W : BordismB M N} {f : W.carrier → ℝ}
    {a b c₀ c₁ : ℝ} {d : ℂ → W.carrier} (hd : IsRawPants W d) {G : ℂ → ℝ}
    (hG : ContDiff ℝ ∞ G) (hG01 : ∀ z, G z ∈ Ioo (0 : ℝ) 1)
    (hGint : ∀ z, G z ∈ Ioo a b →
      (‖z‖ < 1 ∧ 1 / 12 < ‖z + 1 / 4‖ ∧ 1 / 12 < ‖z - 1 / 4‖) ∧ f (d z) = G z)
    (hGsurj : ∀ z ∈ pantsDomain, f (d z) ∈ Ioo a b → G z ∈ Ioo a b)
    {e : ℝ} (he : e = 1 ∨ e = -1) (σ : ℝ)
    (hlow : ∀ p : ℝ × ℝ, p.2 ≤ 0 → G (pantsPolar e σ p) = c₀)
    (hhigh : ∀ p : ℝ × ℝ, 1 ≤ p.2 → G (pantsPolar e σ p) = c₁) :
    IsBandChart W f a b c₀ c₁ (d '' pantsDomain) (fun p => G (pantsPolar e σ p))
      (fun p => d (pantsPolar e σ p)) where
  contDiff := hG.comp (contDiff_pantsPolar e σ)
  add_deck := fun p k => by
    show G (pantsPolar e σ (p + Knot.deck k)) = G (pantsPolar e σ p)
    rw [pantsPolar_add_deck he]
  eq_of_le := hlow
  eq_of_ge := hhigh
  mem_Ioo := fun p => hG01 _
  apply_add_deck := fun p k => by
    show d (pantsPolar e σ (p + Knot.deck k)) = d (pantsPolar e σ p)
    rw [pantsPolar_add_deck he]
  apply_eq := fun p hp => (hGint _ hp).2
  exists_eq_add_deck := fun p p' hp hp' h => by
    have h1 := (hGint _ hp).1
    have h2 := (hGint _ hp').1
    exact exists_eq_add_deck_of_pantsPolar_eq he
      (hd.injOn ⟨h1.1.le, h1.2.1.le, h1.2.2.le⟩ ⟨h2.1.le, h2.2.1.le, h2.2.2.le⟩ h)
  image_eq := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h1 := hGint _ hp
      refine ⟨⟨_, ⟨h1.1.1.le, h1.1.2.1.le, h1.1.2.2.le⟩, rfl⟩, ?_⟩
      show f (d (pantsPolar e σ p)) ∈ Ioo a b
      rw [h1.2]
      exact hp
    · rintro ⟨⟨z, hz, rfl⟩, hx⟩
      have hGz := hGsurj z hz hx
      have hzint := (hGint z hGz).1
      have hne : z ≠ -1 / 4 := by
        rintro rfl
        have h0 : ‖(-1 / 4 : ℂ) + 1 / 4‖ = 0 := by norm_num
        linarith [hzint.2.1]
      obtain ⟨p, rfl⟩ := exists_pantsPolar_eq he σ hne
      exact ⟨p, hGz, rfl⟩
  isStripDiffeoAt := fun p hp => by
    have h1 := (hGint _ hp).1
    have hz : (fun z : ℂ => pantsPolar e σ (z.im, z.re)) ((p.2 : ℂ) + p.1 * Complex.I) =
        pantsPolar e σ p := by
      simp
    have hdz : IsPlaneDiffeoAt W.orientation d
        ((fun z : ℂ => pantsPolar e σ (z.im, z.re)) ((p.2 : ℂ) + p.1 * Complex.I)) := by
      rw [hz]
      exact hd.isPlaneDiffeoAt _ h1.1 h1.2.1 h1.2.2
    exact IsPlaneDiffeoAt.comp hdz
      (Filter.Eventually.of_forall fun _ => (contDiff_pantsPolar_swap e σ).contDiffAt)
      (det_fderiv_pantsPolar_pos he σ _)

/-- The polar coordinates with `e = 1` and `σ = 0` send the half plane `u ≤ 0` into the closed
first hole. -/
theorem norm_pantsPolar_add_le {p : ℝ × ℝ} (hp : p.2 ≤ 0) :
    ‖pantsPolar 1 0 p + 1 / 4‖ ≤ 1 / 12 := by
  rw [norm_pantsPolar_add]
  have h1 : Real.exp (0 + 1 * (p.2 * Real.log 15)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h2 := mul_nonpos_of_nonpos_of_nonneg hp log_fifteen_pos.le
    linarith
  linarith

/-- The polar coordinates with `e = 1` and `σ = 0` send the half plane `1 ≤ u` to points at
distance at least `5 / 4` from the centre of the first hole. -/
theorem le_norm_pantsPolar_add {p : ℝ × ℝ} (hp : 1 ≤ p.2) :
    5 / 4 ≤ ‖pantsPolar 1 0 p + 1 / 4‖ := by
  rw [norm_pantsPolar_add]
  have h15 : Real.exp (Real.log 15) = 15 := Real.exp_log (by norm_num)
  have h1 : Real.exp (Real.log 15) ≤ Real.exp (0 + 1 * (p.2 * Real.log 15)) := by
    rw [Real.exp_le_exp]
    have h2 := mul_le_mul_of_nonneg_right hp log_fifteen_pos.le
    linarith
  linarith

/-- The polar coordinates with `e = -1` and `σ = log 15` send the half plane `u ≤ 0` to points
at distance at least `5 / 4` from the centre of the first hole. -/
theorem le_norm_pantsPolar_neg_add {p : ℝ × ℝ} (hp : p.2 ≤ 0) :
    5 / 4 ≤ ‖pantsPolar (-1) (Real.log 15) p + 1 / 4‖ := by
  rw [norm_pantsPolar_add]
  have h15 : Real.exp (Real.log 15) = 15 := Real.exp_log (by norm_num)
  have h1 : Real.exp (Real.log 15) ≤ Real.exp (Real.log 15 + -1 * (p.2 * Real.log 15)) := by
    rw [Real.exp_le_exp]
    have h2 := mul_nonpos_of_nonpos_of_nonneg hp log_fifteen_pos.le
    linarith
  linarith

/-- The polar coordinates with `e = -1` and `σ = log 15` send the half plane `1 ≤ u` into the
closed first hole. -/
theorem norm_pantsPolar_neg_add_le {p : ℝ × ℝ} (hp : 1 ≤ p.2) :
    ‖pantsPolar (-1) (Real.log 15) p + 1 / 4‖ ≤ 1 / 12 := by
  rw [norm_pantsPolar_add]
  have h1 : Real.exp (Real.log 15 + -1 * (p.2 * Real.log 15)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h2 := mul_le_mul_of_nonneg_right hp log_fifteen_pos.le
    linarith
  linarith

/-- **The band chart of a raw pair of pants whose two inner circles lie below the
level `a'` and whose outer circle lies above the level `b'`.**  (The strip is read as the plane
punctured at the centre `-1 / 4` of the first hole.) -/
theorem IsRawPants.exists_isBandChart {W : BordismB M N} {f : W.carrier → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) {a' a b b' c₀ c₁ : ℝ} (h0 : 0 < a') (h₀ : a' < c₀)
    (h₀' : c₀ < a) (hab : a < b) (h₁ : b < c₁) (h₁' : c₁ < b') (h1 : b' < 1)
    {d : ℂ → W.carrier} (hd : IsRawPants W d)
    (hin : ∀ z ∈ pantsDomain, ‖z + 1 / 4‖ = 1 / 12 ∨ ‖z - 1 / 4‖ = 1 / 12 → f (d z) ≤ a')
    (hout : ∀ z : ℂ, ‖z‖ = 1 → b' ≤ f (d z)) :
    ∃ (g : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → W.carrier),
      IsBandChart W f a b c₀ c₁ (d '' pantsDomain) g ψ := by
  obtain ⟨μ, δ, hδ, hμ, hμlo, hμhi, hμid, hμmem, hμab⟩ := exists_plateau h₀ h₀' hab h₁ h₁'
  have hc01 : c₀ ≤ c₁ := by linarith
  obtain ⟨G, hG, hGout, hGin, hG01, hGint, hGsurj⟩ :=
    hd.exists_planeHeight_of_plateau hf (by linarith : 0 < c₀) (by linarith : c₁ < 1) hμ hμid
      hμmem hμab (isOpen_Iio (a := a' + δ)) (isOpen_Ioi (a := b' - δ))
      (cin := c₀) (cout := c₁) ⟨le_refl _, hc01⟩ (fun h => absurd h.1 (not_lt.2 h₀'.le))
      ⟨hc01, le_refl _⟩ (fun h => absurd h.2 (not_lt.2 h₁.le))
      (fun s hs => hμlo s (le_of_lt hs)) (fun s hs => hμhi s (le_of_lt hs))
      (fun s hs h => by
        have h2 : s < a' + δ := hs
        have h3 := hμlo s h2.le
        have h4 := hμid s (Ioo_subset_Icc_self h)
        linarith [h.1])
      (fun s hs h => by
        have h2 : b' - δ < s := hs
        have h3 := hμhi s h2.le
        have h4 := hμid s (Ioo_subset_Icc_self h)
        linarith [h.2])
      (fun z hz hc => lt_of_le_of_lt (hin z hz hc) (by linarith))
      (fun z hz => lt_of_lt_of_le (by linarith) (hout z hz))
  exact ⟨_, _, hd.isBandChart_pantsPolar hG hG01 hGint hGsurj (Or.inl rfl) 0
    (fun p hp => hGin _ (norm_pantsPolar_add_le hp))
    (fun p hp => hGout _ (one_le_norm_of_le_norm_add (le_norm_pantsPolar_add hp)))⟩

/-- **The band chart of a raw pair of pants whose outer circle lies below the level
`a'` and whose two inner circles lie above the level `b'`.** -/
theorem IsRawPants.exists_isBandChart_reverse {W : BordismB M N} {f : W.carrier → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) {a' a b b' c₀ c₁ : ℝ} (h0 : 0 < a') (h₀ : a' < c₀)
    (h₀' : c₀ < a) (hab : a < b) (h₁ : b < c₁) (h₁' : c₁ < b') (h1 : b' < 1)
    {d : ℂ → W.carrier} (hd : IsRawPants W d)
    (hin : ∀ z ∈ pantsDomain, ‖z + 1 / 4‖ = 1 / 12 ∨ ‖z - 1 / 4‖ = 1 / 12 → b' ≤ f (d z))
    (hout : ∀ z : ℂ, ‖z‖ = 1 → f (d z) ≤ a') :
    ∃ (g : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → W.carrier),
      IsBandChart W f a b c₀ c₁ (d '' pantsDomain) g ψ := by
  obtain ⟨μ, δ, hδ, hμ, hμlo, hμhi, hμid, hμmem, hμab⟩ := exists_plateau h₀ h₀' hab h₁ h₁'
  have hc01 : c₀ ≤ c₁ := by linarith
  obtain ⟨G, hG, hGout, hGin, hG01, hGint, hGsurj⟩ :=
    hd.exists_planeHeight_of_plateau hf (by linarith : 0 < c₀) (by linarith : c₁ < 1) hμ hμid
      hμmem hμab (isOpen_Ioi (a := b' - δ)) (isOpen_Iio (a := a' + δ))
      (cin := c₁) (cout := c₀) ⟨hc01, le_refl _⟩ (fun h => absurd h.2 (not_lt.2 h₁.le))
      ⟨le_refl _, hc01⟩ (fun h => absurd h.1 (not_lt.2 h₀'.le))
      (fun s hs => hμhi s (le_of_lt hs)) (fun s hs => hμlo s (le_of_lt hs))
      (fun s hs h => by
        have h2 : b' - δ < s := hs
        have h3 := hμhi s h2.le
        have h4 := hμid s (Ioo_subset_Icc_self h)
        linarith [h.2])
      (fun s hs h => by
        have h2 : s < a' + δ := hs
        have h3 := hμlo s h2.le
        have h4 := hμid s (Ioo_subset_Icc_self h)
        linarith [h.1])
      (fun z hz hc => lt_of_lt_of_le (by linarith) (hin z hz hc))
      (fun z hz => lt_of_le_of_lt (hout z hz) (by linarith))
  exact ⟨_, _, hd.isBandChart_pantsPolar hG hG01 hGint hGsurj (Or.inr rfl) (Real.log 15)
    (fun p hp => hGout _ (one_le_norm_of_le_norm_add (le_norm_pantsPolar_neg_add hp)))
    (fun p hp => hGin _ (norm_pantsPolar_neg_add_le hp))⟩

end BordismB
