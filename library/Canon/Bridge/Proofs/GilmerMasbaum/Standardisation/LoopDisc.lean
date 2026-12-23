/-
Discs in smooth loops of the plane, and embeddings given near such loops.
-/
import Canon.Other.Proofs.Lemmas.Analysis.CircleCollar
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.DiscFilling
import Canon.Lemmas.Jordan.Mesh
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Schoenflies.Smooth.Orientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Discs in smooth loops

A smooth loop of the plane is the image of the round circle, with any given parametrisation,
under a diffeomorphism of the plane, which takes the round disc onto the closed inside of the
loop.  After a change of parameter a given proper closed part of the loop comes from the lower
half of the circle.  A map near a loop, with positive Jacobian, that takes the outer side to
outside the image loop agrees near the loop with a diffeomorphism of the plane.

## Main results

* `Standardisation.exists_disc_param`, `Standardisation.exists_disc_lower_half`.
* `Standardisation.exists_diffeomorph_near_loop`.
-/

noncomputable section

open Set Filter Function Metric Complex
open scoped Real Topology ContDiff Manifold

namespace Standardisation

open Canon.PlaneCurves

/-- The Jacobian of a diffeomorphism of the plane is nowhere zero. -/
theorem det_fderiv_ne_zero (D : ℂ ≃ₘ[ℝ] ℂ) (z : ℂ) : (fderiv ℝ D z).det ≠ 0 :=
  Schoenflies.det_fderiv_ne_zero D.toHomeomorph D.contDiff.contDiffAt D.symm.contDiff.contDiffAt

/-- The Jacobian of a diffeomorphism of the plane has one sign. -/
theorem det_fderiv_pos_of_exists (D : ℂ ≃ₘ[ℝ] ℂ) {z₀ : ℂ} (h : 0 < (fderiv ℝ D z₀).det) (z : ℂ) :
    0 < (fderiv ℝ D z).det := by
  by_contra hz
  have hc : Continuous fun w => (fderiv ℝ D w).det :=
    ContinuousLinearMap.continuous_det.comp (D.contDiff.continuous_fderiv (by simp))
  obtain ⟨w, -, hw⟩ := isPreconnected_univ.intermediate_value (mem_univ z) (mem_univ z₀)
    hc.continuousOn ⟨not_lt.1 hz, h.le⟩
  exact det_fderiv_ne_zero D w hw

/-- The round parametrisation covers the unit circle. -/
theorem range_circleMap_two_pi :
    range (fun t : ℝ => circleMap 0 1 (2 * π * t)) = sphere (0 : ℂ) 1 := by
  have h2 : Surjective fun t : ℝ => 2 * π * t := fun x => ⟨x / (2 * π), by field_simp⟩
  exact (h2.range_comp (circleMap 0 1)).trans (by rw [range_circleMap, abs_one])

/-- A loop with its parameter is carried from the round circle by a diffeomorphism. -/
theorem exists_disc_param {c : ℝ → ℂ} (h : IsLoop c) :
    ∃ D : ℂ ≃ₘ[ℝ] ℂ, ∀ t, D (circleMap 0 1 (2 * π * t)) = c t := by
  obtain ⟨T, -, hT⟩ := h.exists_motion_circle
  let D : ℂ ≃ₘ[ℝ] ℂ := ⟨⟨T.toFun 1, T.invFun 1, T.left_inv 1, T.right_inv 1⟩,
    T.contMDiff_toFun_apply 1, T.contMDiff_invFun_apply 1⟩
  rcases hT with hT | hT
  · exact ⟨D, hT⟩
  · refine ⟨Complex.conjCLE.toDiffeomorph.trans D, fun t => ?_⟩
    rw [← hT t]
    show T.toFun 1 (Complex.conjCLE (circleMap 0 1 (2 * π * t))) = _
    congr 1
    apply Complex.ext <;> simp [circleMap, Complex.exp_re, Complex.exp_im]

variable {c : ℝ → ℂ} {D : ℂ ≃ₘ[ℝ] ℂ}

/-- A disc of a loop takes the circle onto the loop. -/
theorem image_sphere_of_param (hD : ∀ t, D (circleMap 0 1 (2 * π * t)) = c t) :
    D '' sphere 0 1 = range c := by
  rw [← range_circleMap_two_pi, ← range_comp]
  exact congrArg range (funext hD)

/-- A disc of a loop takes the open disc onto its inside. -/
theorem inside_range_of_param (hD : ∀ t, D (circleMap 0 1 (2 * π * t)) = c t) :
    Jordan.inside (range c) = D '' ball 0 1 := by
  rw [← image_sphere_of_param hD]
  exact (Jordan.inside_image D.toHomeomorph _).trans (by rw [Jordan.inside_sphere one_pos]; rfl)

/-- A disc of a loop takes the closed disc onto the closure of its inside. -/
theorem closure_inside_range_of_param (hD : ∀ t, D (circleMap 0 1 (2 * π * t)) = c t) :
    closure (Jordan.inside (range c)) = D '' closedBall 0 1 := by
  rw [inside_range_of_param hD, ← closure_ball (0 : ℂ) one_ne_zero]
  exact (D.toHomeomorph.image_closure _).symm

/-- A disc of a loop takes what is outside the closed disc outside the loop. -/
theorem mem_outside_range_of_param (hD : ∀ t, D (circleMap 0 1 (2 * π * t)) = c t) {z : ℂ}
    (hz : 1 < ‖z‖) : D z ∈ Jordan.outside (range c) := by
  have hn : D z ∉ range c := fun h => by
    rw [← image_sphere_of_param hD] at h
    obtain ⟨y, hy, he⟩ := h
    rw [D.injective he, mem_sphere_zero_iff_norm] at hy
    linarith
  refine (Jordan.mem_inside_or_mem_outside hn).resolve_left fun h => ?_
  rw [inside_range_of_param hD] at h
  obtain ⟨y, hy, he⟩ := h
  rw [D.injective he, mem_ball_zero_iff] at hy
  linarith

/-- A change of parameter of the line that commutes with integer translations. -/
theorem isLoop_comp {φ : ℝ → ℝ} (h : IsLoop c) (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t)
    (hper : ∀ t, φ (t + 1) = φ t + 1) : IsLoop (c ∘ φ) where
  contDiff := h.contDiff.comp hφ
  periodic t := by simp [hper, h.periodic _]
  inj s t he := by
    obtain ⟨m, hm⟩ := h.inj _ _ he
    have hp : Periodic (fun x => φ x - x) 1 := fun x => by simp only; rw [hper]; ring
    have := hp.int_mul m s
    simp only [mul_one] at this
    exact ⟨m, (strictMono_of_deriv_pos hd).injective (by rw [hm]; linarith)⟩
  deriv_ne t := by
    rw [((h.contDiff.differentiable (by simp) _).hasDerivAt.scomp t
      (hφ.differentiable (by simp) t).hasDerivAt).deriv]
    exact smul_ne_zero (hd t).ne' (h.deriv_ne _)

/-- The change of parameter of the circle with the ratio `q`, spreading out the middle. -/
def spread (q x : ℝ) : ℝ :=
  x + Real.arctan (q * Real.sin (2 * π * x) / (1 - q * Real.cos (2 * π * x))) / π

/-- The denominator of the spreading is positive. -/
theorem spread_den_pos {q : ℝ} (hq : |q| < 1) (θ : ℝ) : 0 < 1 - q * Real.cos θ := by
  have h2 : |q * Real.cos θ| ≤ |q| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one θ)
  linarith [(abs_le.1 h2).2]

/-- The spreading commutes with translation by one. -/
theorem spread_add_one (q x : ℝ) : spread q (x + 1) = spread q x + 1 := by
  simp only [spread, mul_add, mul_one, Real.sin_add_two_pi, Real.cos_add_two_pi]
  ring

/-- The spreading is smooth with positive derivative. -/
theorem contDiff_spread {q : ℝ} (hq : |q| < 1) :
    ContDiff ℝ ∞ (spread q) ∧ ∀ x, 0 < deriv (spread q) x := by
  refine ⟨?_, fun x => ?_⟩
  · unfold spread
    exact contDiff_id.add ((Real.contDiff_arctan.comp ((contDiff_const.mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).div (contDiff_const.sub
        (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))))
      fun y => (spread_den_pos hq _).ne')).div_const _)
  · have hθ : HasDerivAt (fun y : ℝ => 2 * π * y) (2 * π) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * π)
    have hpos := spread_den_pos hq (2 * π * x)
    have hu := (hθ.sin.const_mul q).fun_div (hθ.cos.const_mul q |>.const_sub 1) hpos.ne'
    have h := (hasDerivAt_id x).fun_add (hu.arctan.div_const π)
    rw [show spread q = fun y => id y +
      Real.arctan (q * Real.sin (2 * π * y) / (1 - q * Real.cos (2 * π * y))) / π from rfl, h.deriv]
    have hcs := Real.sin_sq_add_cos_sq (2 * π * x)
    set C := Real.cos (2 * π * x)
    set S := Real.sin (2 * π * x)
    have hden : 0 < (1 - q * C) ^ 2 + (q * S) ^ 2 := by positivity
    have key : 1 + 1 / (1 + (q * S / (1 - q * C)) ^ 2) *
        ((q * (C * (2 * π)) * (1 - q * C) - q * S * -(q * (-S * (2 * π)))) / (1 - q * C) ^ 2) /
          π = (1 - q ^ 2) / ((1 - q * C) ^ 2 + (q * S) ^ 2) := by
      have hS : S ^ 2 = 1 - C ^ 2 := by linarith
      field_simp
      rw [hS]
      ring
    rw [key]
    exact div_pos (by have := sq_lt_one_iff_abs_lt_one q |>.2 hq; linarith) hden

/-- The spreading at the two quarter points. -/
theorem spread_quarter (q : ℝ) : spread q (1 / 4) = 1 / 4 + Real.arctan q / π ∧
    spread q (3 / 4) = 3 / 4 - Real.arctan q / π := by
  have e1 : 2 * π * (1 / 4 : ℝ) = π / 2 := by ring
  have e2 : 2 * π * (3 / 4 : ℝ) = π / 2 + π := by ring
  refine ⟨?_, ?_⟩
  · simp only [spread, e1, Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num
  · simp only [spread, e2, Real.sin_add_pi, Real.cos_add_pi, Real.sin_pi_div_two,
      Real.cos_pi_div_two]
    norm_num [Real.arctan_neg, neg_div]
    ring

/-- **A disc with a given part of the loop below.**  A closed proper part of a loop comes from
the open lower half of the circle under a disc of the loop. -/
theorem exists_disc_lower_half (h : IsLoop c) {K : Set ℂ} (hK : IsClosed K) {t₀ : ℝ}
    (ht₀ : c t₀ ∉ K) :
    ∃ D : ℂ ≃ₘ[ℝ] ℂ, D '' sphere 0 1 = range c ∧
      D '' closedBall 0 1 = closure (Jordan.inside (range c)) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, D z ∈ K → z.im < 0 := by
  obtain ⟨δ, hδ, hδK⟩ := Metric.mem_nhds_iff.1
    ((hK.isOpen_compl.preimage h.contDiff.continuous).mem_nhds ht₀)
  obtain ⟨d, hd⟩ : ∃ d, d = min (δ / 2) (1 / 8) := ⟨_, rfl⟩
  have hd0 : 0 < d := hd ▸ lt_min (by positivity) (by norm_num)
  have hd1 : d ≤ δ / 2 ∧ d ≤ 1 / 8 := hd ▸ ⟨min_le_left _ _, min_le_right _ _⟩
  obtain ⟨q, hqdef⟩ : ∃ q, q = Real.tan (π * (1 / 4 - d)) := ⟨_, rfl⟩
  have hlt : π * (1 / 4 - d) < π / 4 := by nlinarith [Real.pi_pos]
  have hge : 0 ≤ π * (1 / 4 - d) := mul_nonneg Real.pi_pos.le (by linarith [hd1.2])
  have hq : |q| < 1 := by
    have := Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hge (by linarith [Real.pi_pos]) hlt
    rw [Real.tan_pi_div_four] at this
    rwa [hqdef, abs_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hge (by linarith))]
  have harc : Real.arctan q / π = 1 / 4 - d := by
    rw [hqdef, Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]),
      mul_div_cancel_left₀ _ Real.pi_ne_zero]
  obtain ⟨hsm, hpos⟩ := contDiff_spread hq
  set φ : ℝ → ℝ := fun x => t₀ - 1 / 2 + spread q (x + 1 / 4) with hφ
  have hl : IsLoop (c ∘ φ) := isLoop_comp h (contDiff_const.add (hsm.comp
      (contDiff_id.add contDiff_const))) (fun t => by
    rw [hφ, deriv_const_add, deriv_comp_add_const]
    exact hpos _) fun t => by
    simp only [hφ]
    rw [show t + 1 + 1 / 4 = t + 1 / 4 + 1 by ring, spread_add_one]
    ring
  obtain ⟨D, hD⟩ := exists_disc_param hl
  have hr : range (c ∘ φ) = range c := by
    refine Subset.antisymm (range_comp_subset_range φ c) ?_
    rintro _ ⟨s, rfl⟩
    have hc : Continuous φ := continuous_const.add (hsm.continuous.comp
      (continuous_id.add continuous_const))
    have hp : Periodic (fun x => φ x - x) 1 := fun x => by
      simp only [hφ]
      rw [show x + 1 + 1 / 4 = x + 1 / 4 + 1 by ring, spread_add_one]
      ring
    obtain ⟨M, hM⟩ := (hp.compact_of_continuous one_ne_zero (hc.sub continuous_id)).bddAbove
    obtain ⟨m, hm⟩ := (hp.compact_of_continuous one_ne_zero (hc.sub continuous_id)).bddBelow
    have h1 := hM ⟨s - M, rfl⟩
    have h2 := hm ⟨s - m, rfl⟩
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (f := φ) (a := s - M) (b := s - m)
      (by linarith [hm ⟨0, rfl⟩, hM ⟨0, rfl⟩]) hc.continuousOn (show s ∈ Icc _ _ from
        ⟨by simp only at h1; linarith, by simp only at h2; linarith⟩)
    exact ⟨t, congrArg c ht⟩
  refine ⟨D, (image_sphere_of_param hD).trans hr, ?_, fun z hz hzK => ?_⟩
  · rw [← hr]
    exact (closure_inside_range_of_param hD).symm
  by_contra him
  rw [not_lt] at him
  rw [mem_sphere_zero_iff_norm] at hz
  set x := arg z / (2 * π) with hx
  have hx0 : 0 ≤ x := div_nonneg (arg_nonneg_iff.2 him) (by positivity)
  have hx1 : x ≤ 1 / 2 := by
    rw [hx, div_le_iff₀ (by positivity)]
    linarith [arg_le_pi z]
  have hzx : circleMap 0 1 (2 * π * x) = z := by
    rw [hx, mul_div_cancel₀ _ (by positivity), circleMap]
    simpa [hz] using norm_mul_exp_arg_mul_I z
  have hmono := (strictMono_of_deriv_pos hpos).monotone
  have h1 := hmono (show (1 / 4 : ℝ) ≤ x + 1 / 4 by linarith)
  have h2 := hmono (show x + 1 / 4 ≤ (3 / 4 : ℝ) by linarith)
  rw [(spread_quarter q).1, harc] at h1
  rw [(spread_quarter q).2, harc] at h2
  have hin : φ x ∈ ball t₀ δ := by
    rw [Real.ball_eq_Ioo]
    constructor <;> simp only [hφ] <;> linarith
  exact hδK hin (show c (φ x) ∈ K by rwa [← hzx, hD] at hzK)

/-- **An embedding given near a loop.**  A map near a loop, injective on it and with positive
Jacobian, which takes no nearby point outside the loop inside the image loop, agrees near the
loop with a diffeomorphism of the plane of positive Jacobian, which takes inside to inside. -/
theorem exists_diffeomorph_near_loop (h : IsLoop c) {U : Set ℂ} (hU : IsOpen U)
    (hcU : range c ⊆ U) {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f U) (hinj : InjOn f (range c))
    (hdet : ∀ z ∈ range c, 0 < (fderiv ℝ f z).det)
    (hside : ∀ z ∈ U ∩ Jordan.outside (range c), f z ∉ Jordan.inside (f '' range c)) :
    ∃ Q : ℂ ≃ₘ[ℝ] ℂ, (∀ z, 0 < (fderiv ℝ Q z).det) ∧ (∀ z ∈ range c, Q =ᶠ[𝓝 z] f) ∧
      Q '' Jordan.inside (range c) = Jordan.inside (f '' range c) := by
  have hd : ∀ {z}, z ∈ U → DifferentiableAt ℝ f z := fun hz =>
    (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hfl : IsLoop (f ∘ c) := by
    refine ⟨hf.comp_contDiff h.contDiff fun t => hcU ⟨t, rfl⟩, fun t => by simp [h.periodic _],
      fun s t he => h.inj s t (hinj ⟨s, rfl⟩ ⟨t, rfl⟩ he), fun t => ?_⟩
    rw [((hd (hcU ⟨t, rfl⟩)).hasFDerivAt.comp_hasDerivAt t
      (h.contDiff.differentiable (by simp) t).hasDerivAt).deriv]
    intro h0
    exact h.deriv_ne t (((fderiv ℝ f (c t)).toContinuousLinearEquivOfDetNeZero
      (hdet _ ⟨t, rfl⟩).ne').injective (by simpa using h0))
  obtain ⟨D₀, hD₀⟩ := exists_disc_param h
  obtain ⟨D₁, hD₁⟩ := exists_disc_param hfl
  rw [← range_comp] at hside ⊢
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun z => D₁.symm (f (D₀ z)) := ⟨_, rfl⟩
  set V := D₀ ⁻¹' U
  have hV : IsOpen V := hU.preimage D₀.continuous
  have hgs : ContDiffOn ℝ ∞ g V := hg ▸
    D₁.symm.contDiff.comp_contDiffOn (hf.comp D₀.contDiff.contDiffOn fun z hz => hz)
  have hsV : sphere (0 : ℂ) 1 ⊆ V := fun z hz =>
    hcU (image_sphere_of_param hD₀ ▸ mem_image_of_mem D₀ hz)
  have hfix : ∀ z : ℂ, ‖z‖ = 1 → g z = z := fun z hz => by
    obtain ⟨t, rfl⟩ : z ∈ range fun t : ℝ => circleMap 0 1 (2 * π * t) := by
      rw [range_circleMap_two_pi]
      exact mem_sphere_zero_iff_norm.2 hz
    simp only [hg]
    rw [hD₀, ← Function.comp_apply (f := f), ← hD₁, D₁.symm_apply_apply]
  have hgd : ∀ z, ‖z‖ = 1 → DifferentiableAt ℝ g z := fun z hz =>
    (hgs.contDiffAt (hV.mem_nhds (hsV (mem_sphere_zero_iff_norm.2 hz)))).differentiableAt (by simp)
  have hpos : ∀ z : ℂ, ‖z‖ = 1 → 0 < (fderiv ℝ g z).det := fun z hz => by
    have hzV := hsV (mem_sphere_zero_iff_norm.2 hz)
    have hz0 : D₀ z ∈ range c :=
      image_sphere_of_param hD₀ ▸ mem_image_of_mem D₀ (mem_sphere_zero_iff_norm.2 hz)
    have hne : (fderiv ℝ g z).det ≠ 0 := by
      have h1 : fderiv ℝ g z = (fderiv ℝ D₁.symm (f (D₀ z))).comp
          ((fderiv ℝ f (D₀ z)).comp (fderiv ℝ D₀ z)) := by
        rw [hg]
        exact (((D₁.symm.contDiff.differentiable (by simp) _).hasFDerivAt).comp z
          ((hd hzV).hasFDerivAt.comp z
            (D₀.contDiff.differentiable (by simp) z).hasFDerivAt)).fderiv
      rw [h1, Canon.det_clm_comp, Canon.det_clm_comp]
      exact mul_ne_zero (det_fderiv_ne_zero _ _)
        (mul_ne_zero (hdet _ hz0).ne' (det_fderiv_ne_zero _ _))
    have hL := Canon.fderiv_apply_mul_I_of_fix hz (hgd z hz) hfix
    refine lt_of_le_of_ne ?_ hne.symm
    rw [Canon.det_eq_of_fix_tangent hz hL]
    -- the radial derivative points outwards
    have hray : HasDerivAt (fun s : ℝ => g (((1 + s : ℝ) : ℂ) * z)) (fderiv ℝ g z z) 0 := by
      have h0 : HasDerivAt (fun s : ℝ => ((1 + s : ℝ) : ℂ) * z) z 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).ofReal_comp).mul_const z
      exact (show HasFDerivAt g (fderiv ℝ g z) (((1 + (0 : ℝ) : ℝ) : ℂ) * z) by
        simpa using (hgd z hz).hasFDerivAt).comp_hasDerivAt (0 : ℝ) h0
    have hn := hray.norm_sq
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 1 ≤ ‖g (((1 + s : ℝ) : ℂ) * z)‖ ^ 2 := by
      have hc : ContinuousAt (fun s : ℝ => ((1 + s : ℝ) : ℂ) * z) 0 := by fun_prop
      filter_upwards [nhdsWithin_le_nhds (hc.eventually (hV.mem_nhds (show
        ((1 + (0 : ℝ) : ℝ) : ℂ) * z ∈ V by simpa using hzV))), self_mem_nhdsWithin] with s hs hs0
      have h1 : 1 < ‖((1 + s : ℝ) : ℂ) * z‖ := by
        rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact lt_of_lt_of_le (by linarith [mem_Ioi.1 hs0]) (le_abs_self _)
      have h2 := hside _ ⟨hs, mem_outside_range_of_param hD₀ h1⟩
      rw [inside_range_of_param hD₁] at h2
      have h3 : ¬ ‖g (((1 + s : ℝ) : ℂ) * z)‖ < 1 := fun hlt => h2
        ⟨g (((1 + s : ℝ) : ℂ) * z), mem_ball_zero_iff.2 hlt, by
          simp only [hg, D₁.apply_symm_apply]⟩
      exact one_le_pow₀ (not_lt.1 h3)
    have hslope := hn.tendsto_slope.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 from
      nhdsWithin_mono (0 : ℝ) fun s hs => ne_of_gt hs)
    have hge := ge_of_tendsto hslope (hev.mp (eventually_mem_nhdsWithin.mono fun s hs h1 => by
      rw [slope_def_field]
      refine div_nonneg ?_ (by linarith [mem_Ioi.1 hs])
      simp [hfix z hz, hz]
      simpa using h1))
    simp only [add_zero, ofReal_one, one_mul, hfix z hz, Complex.inner] at hge
    simp at hge
    linarith
  obtain ⟨G, η, hη, hG, -, -⟩ := Canon.exists_diffeomorph_eqOn_of_fix_circle hV hsV hgs hfix hpos
  refine ⟨(D₀.symm.trans G).trans D₁, ?_, ?_, ?_⟩
  rotate_left
  · intro z hz
    rw [← image_sphere_of_param hD₀] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    have ho : IsOpen {w : ℂ | |‖w‖ - 1| < η} :=
      isOpen_lt (continuous_norm.sub continuous_const).abs continuous_const
    have hw : ∀ᶠ w in 𝓝 (D₀ y), |‖D₀.symm w‖ - 1| < η := by
      refine (ho.preimage D₀.symm.continuous).mem_nhds ?_
      simpa [mem_sphere_zero_iff_norm.1 hy] using hη
    filter_upwards [hw] with w hw
    show D₁ (G (D₀.symm w)) = f w
    rw [hG _ hw, hg]
    simp
  · have hGs : G '' sphere 0 1 = sphere 0 1 := by
      refine (image_congr fun w hw => ?_).trans (image_id _)
      have h1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
      rw [hG w (by simpa [h1] using hη), hfix w h1]
      rfl
    have hGb : G '' ball 0 1 = ball 0 1 := by
      have := Jordan.inside_image G.toHomeomorph (sphere 0 1)
      rw [Jordan.inside_sphere one_pos] at this
      rw [show (G.toHomeomorph : ℂ → ℂ) = G from rfl, hGs, Jordan.inside_sphere one_pos] at this
      exact this.symm
    rw [inside_range_of_param hD₀, inside_range_of_param hD₁, ← image_comp]
    conv_rhs => rw [← hGb, ← image_comp]
    exact image_congr fun w _ => by simp
  · have hev : ((D₀.symm.trans G).trans D₁ : ℂ → ℂ) =ᶠ[𝓝 (c 0)] f := by
      have ho : IsOpen {w : ℂ | |‖w‖ - 1| < η} :=
        isOpen_lt (continuous_norm.sub continuous_const).abs continuous_const
      filter_upwards [(ho.preimage D₀.symm.continuous).mem_nhds (show
        |‖D₀.symm (c 0)‖ - 1| < η by
          rw [← hD₀ 0, D₀.symm_apply_apply]
          simpa using hη)] with w hw
      show D₁ (G (D₀.symm w)) = f w
      rw [hG _ hw, hg]
      simp
    refine fun z => det_fderiv_pos_of_exists _ (z₀ := c 0) ?_ z
    rw [hev.fderiv_eq]
    exact hdet _ ⟨0, rfl⟩

end Standardisation
