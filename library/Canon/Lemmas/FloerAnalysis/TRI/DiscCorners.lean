/-
Strip coordinates at rotated corners of the closed unit disc.
-/
import Canon.HeegaardFloer.Holomorphic.Moduli
import Canon.Lemmas.HeegaardFloer.CauchyRiemann
import Canon.Lemmas.HeegaardFloer.StripMap

/-!
# Strip coordinates at the corners of a polygon in the disc

The strip coordinates of the disc with corners `-i` and `i`, turned by a complex number `r` of
modulus one, are strip coordinates at the corners `-i r` and `i r`.  With `r = 1` and `r = -i`
they serve the three corners `-i`, `i`, `-1` of a triangle.  In them a polygon that is holomorphic
for a family which near a corner is a path at the turned strip coordinate solves the equation of
the strip for that path, and it tends uniformly to its value at the corner.

## Main results

* `FloerAnalysis.stripCoordinate_inv_mul_discChart`: the path parameter in these coordinates.
* `FloerAnalysis.mfderiv_comp_discChart_I_eq`: the equation in the strip coordinates.
* `FloerAnalysis.tendsto_discChart_atBot`, `FloerAnalysis.tendsto_discChart_atTop`: the corners.
* `FloerAnalysis.tendsto_comp_discChart`: the limit of a polygon at the end of the strip.
-/

open Complex Filter Set Topology HeegaardFloer
open scoped Real Manifold

namespace FloerAnalysis

/-- The disc turned by `r`, in the coordinate of the strip. -/
noncomputable def discChart (r w : ℂ) : ℂ :=
  r * stripMap w

/-- The closed strip goes into the closed disc. -/
theorem norm_discChart_le {r w : ℂ} (hr : ‖r‖ = 1) (hw : w.re ∈ Icc (0 : ℝ) 1) :
    ‖discChart r w‖ ≤ 1 := by
  rw [discChart, norm_mul, hr, one_mul]
  exact norm_stripMap_le hw.1 hw.2

/-- The open strip goes into the open disc. -/
theorem norm_discChart_lt {r w : ℂ} (hr : ‖r‖ = 1) (hw : w.re ∈ Ioo (0 : ℝ) 1) :
    ‖discChart r w‖ < 1 := by
  rw [discChart, norm_mul, hr, one_mul]
  exact norm_stripMap_lt hw.1 hw.2

/-- Every point of the open disc has coordinates in the open strip. -/
theorem exists_discChart_eq {r z : ℂ} (hr : ‖r‖ = 1) (hz : ‖z‖ < 1) :
    ∃ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 ∧ discChart r w = z := by
  have hr0 : r ≠ 0 := norm_pos_iff.1 (hr ▸ one_pos)
  have hz' : ‖r⁻¹ * z‖ < 1 := by rwa [norm_mul, norm_inv, hr, inv_one, one_mul]
  refine ⟨stripInv (r⁻¹ * z), ⟨re_stripInv_pos hz', re_stripInv_lt_one hz'⟩, ?_⟩
  rw [discChart, stripMap_stripInv hz', mul_inv_cancel_left₀ hr0]

/-- The strip coordinate of the point turned back is the real part of its coordinate. -/
theorem stripCoordinate_inv_mul_discChart {r w : ℂ} (hr : ‖r‖ = 1)
    (hw : w.re ∈ Icc (0 : ℝ) 1) : stripCoordinate (r⁻¹ * discChart r w) = w.re := by
  have hr0 : r ≠ 0 := norm_pos_iff.1 (hr ▸ one_pos)
  rw [discChart, inv_mul_cancel_left₀ hr0, stripCoordinate, ← halfPlanePoint,
    halfPlanePoint_stripMap (exp_pi_I_mul_add_I_ne_zero hw.1 hw.2),
    arg_exp_pi_I_mul (by linarith [hw.1]) hw.2]
  field_simp

/-- The coordinate is complex differentiable, with a derivative without zeros. -/
theorem exists_hasDerivAt_discChart {r w : ℂ} (hr : ‖r‖ = 1) (hw : w.re ∈ Icc (0 : ℝ) 1) :
    ∃ c : ℂ, c ≠ 0 ∧ HasDerivAt (discChart r) c w :=
  ⟨_, mul_ne_zero (norm_pos_iff.1 (hr ▸ one_pos))
      (deriv_stripMap_ne_zero (exp_pi_I_mul_add_I_ne_zero hw.1 hw.2)),
    (hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero hw.1 hw.2)).const_mul r⟩

section Equation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {Im : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- Where a family over the disc is a path at the turned strip coordinate, a map that is
holomorphic for the family satisfies in the coordinates `w = s + i t` the equation of the strip
for that path. -/
theorem mfderiv_comp_discChart_I_eq {f : ℂ → X} {r w : ℂ} (hr : ‖r‖ = 1)
    (hw : w.re ∈ Icc (0 : ℝ) 1) {J : ℂ → ∀ x : X, TangentSpace Im x →L[ℝ] TangentSpace Im x}
    {P : ℝ → ∀ x : X, TangentSpace Im x →L[ℝ] TangentSpace Im x}
    (hJ : J (discChart r w) = P (stripCoordinate (r⁻¹ * discChart r w)))
    (hsq : ∀ v, P w.re (f (discChart r w)) (P w.re (f (discChart r w)) v) = -v)
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) Im f (discChart r w))
    (h : mfderiv 𝓘(ℝ, ℂ) Im f (discChart r w) I =
      J (discChart r w) (f (discChart r w))
        (mfderiv 𝓘(ℝ, ℂ) Im f (discChart r w) (1 : ℂ))) :
    mfderiv 𝓘(ℝ, ℂ) Im (f ∘ discChart r) w I =
      P w.re (f (discChart r w)) (mfderiv 𝓘(ℝ, ℂ) Im (f ∘ discChart r) w (1 : ℂ)) := by
  rw [hJ, stripCoordinate_inv_mul_discChart hr hw] at h
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_discChart hr hw
  exact mfderiv_comp_I_eq hsq hf hc h

end Equation

/-- The negative end of the strip, uniformly in `s`, goes to the corner `-i r`. -/
theorem tendsto_discChart_atBot (r : ℂ) :
    Tendsto (discChart r) (comap im atBot) (𝓝 (r * -I)) := by
  have hE : Tendsto (fun w => cexp (-(π * I * w))) (comap im atBot) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h : (fun w : ℂ => ‖cexp (-(π * I * w))‖) = fun w => Real.exp (π * w.im) := by
      funext w; rw [norm_exp]; simp
    rw [h]
    exact (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot Real.pi_pos)).comp
      tendsto_comap
  have hc : ContinuousAt (fun F : ℂ => r * (-I * (1 - I * F) / (1 + I * F))) 0 :=
    continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp))
  have h := hc.tendsto.comp hE
  simp only [mul_zero, sub_zero, add_zero, mul_one, div_one] at h
  refine h.congr fun w => ?_
  have hne : cexp (π * I * w) ≠ 0 := exp_ne_zero _
  simp only [Function.comp_apply, discChart, stripMap, exp_neg]
  congr 1
  have h1 : 1 - I * (cexp (π * I * w))⁻¹ = (cexp (π * I * w) - I) / cexp (π * I * w) := by
    field_simp
  have h2 : 1 + I * (cexp (π * I * w))⁻¹ = (cexp (π * I * w) + I) / cexp (π * I * w) := by
    field_simp
  rw [h1, h2, ← mul_div_assoc, div_div_div_cancel_right₀ hne]

/-- The positive end of the strip, uniformly in `s`, goes to the corner `i r`. -/
theorem tendsto_discChart_atTop (r : ℂ) :
    Tendsto (discChart r) (comap im atTop) (𝓝 (r * I)) := by
  have hE : Tendsto (fun w => cexp (π * I * w)) (comap im atTop) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h : (fun w : ℂ => ‖cexp (π * I * w)‖) = fun w => Real.exp (-(π * w.im)) := by
      funext w; rw [norm_exp]; simp
    rw [h]
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop Real.pi_pos)).comp tendsto_comap
  have hc : ContinuousAt (fun E : ℂ => r * (-I * (E - I) / (E + I))) 0 :=
    continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp))
  have h := hc.tendsto.comp hE
  have hval : -I * ((0 : ℂ) - I) / (0 + I) = I := by
    rw [div_eq_iff (by simp)]
    ring
  rwa [hval] at h

/-- A map of the closed disc that is continuous at a corner tends to its value there along an end
of the strip, uniformly in `s`; `l` is either end. -/
theorem tendsto_comp_discChart {X : Type*} [TopologicalSpace X] {f : ℂ → X} {r v : ℂ}
    (hr : ‖r‖ = 1) {l : Filter ℂ} (hl : Tendsto (discChart r) l (𝓝 v))
    (hf : ContinuousWithinAt f (Metric.closedBall 0 1) v) :
    Tendsto (f ∘ discChart r) (l ⊓ 𝓟 {w | w.re ∈ Icc (0 : ℝ) 1}) (𝓝 (f v)) :=
  hf.tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨hl.mono_left inf_le_left, eventually_inf_principal.2 (Eventually.of_forall fun _ hw =>
      mem_closedBall_zero_iff.2 (norm_discChart_le hr hw))⟩)

end FloerAnalysis
