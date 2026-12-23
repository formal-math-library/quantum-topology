import Canon.Lemmas.Export.Skein.BracketWitness.TwistNumbers

/-!
# The Möbius band with a right-handed half twist

The band round the unit circle whose direction makes half a right-handed turn is vertical once,
with sign `1`: its half-twist number is `1`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Export.BracketWitness

open Skein Skein.Fibred Skein.SurfaceDiagram Diagram Real

/-- The normal of the circle making half a right-handed turn about it: it changes sign once
round the circle. -/
def halfTurning (θ : ℝ) : Space :=
  !₂[cos (θ / 2) * cos θ, cos (θ / 2) * sin θ, -sin (θ / 2)]

/-- The half turning field is smooth. -/
theorem contDiff_halfTurning : ContDiff ℝ ∞ halfTurning := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i <;> simp [halfTurning] <;> fun_prop

/-- Once round the circle the half turning field changes sign. -/
theorem halfTurning_add_two_pi (θ : ℝ) : halfTurning (θ + 2 * π) = -halfTurning θ := by
  ext i
  fin_cases i <;> simp [halfTurning, add_div, cos_add_pi, sin_add_pi]

/-- The band with a half turn is a Möbius band. -/
theorem moebius_flip (w : ℝ) (i : Fin 1) (s t : ℝ) :
    bands circleCurve halfTurning w i (s + 1, t) = bands circleCurve halfTurning w i (s, -t) := by
  have h : 2 * π * (s + 1) = 2 * π * s + 2 * π := by ring
  simp only [bands, curveBand, h, periodic_data.1 _, halfTurning_add_two_pi, smul_neg, mul_neg,
    neg_smul]

/-- The band with a half turn is smooth. -/
theorem contMDiff_moebius (w : ℝ) (i : Fin 1) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Space) ∞ (bands circleCurve halfTurning w i) :=
  contMDiff_iff_contDiff.2
    (contDiff_curveBand (fun _ => contDiff_data.1) (fun _ => contDiff_halfTurning) w i)

/-- The twist function of the band with a half turn. -/
theorem twistDet_moebius (w : ℝ) (i : Fin 1) :
    twistDet proj logChart (bands circleCurve halfTurning w) i =
      fun s => -(2 * π * w * cos (π * s)) := by
  funext s
  rw [twistDet_bands contDiff_data.1, deriv_circleCurve, halfTurning, shadowL_vec, shadowL_vec,
    show 2 * π * s / 2 = π * s by ring]
  simp [planeDet]
  linear_combination (-(2 * π * w * cos (π * s))) * sin_sq_add_cos_sq (2 * π * s)

/-- The derivative of the twist function of the band with a half turn. -/
theorem deriv_twistDet_moebius (w : ℝ) (i : Fin 1) (s : ℝ) :
    deriv (twistDet proj logChart (bands circleCurve halfTurning w) i) s =
      2 * π * w * π * sin (π * s) := by
  rw [twistDet_moebius]
  have h1 : HasDerivAt (fun s => π * s) π s := by
    simpa using (hasDerivAt_id s).const_mul π
  have h2 := ((h1.cos).const_mul (2 * π * w)).fun_neg
  exact h2.deriv.trans (by ring)

/-- The band with a half turn is immersed along its core. -/
theorem injective_mfderiv_moebius {w : ℝ} (hw : 0 < w) (i : Fin 1) (s : ℝ) :
    Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Space) (bands circleCurve halfTurning w i) (s, 0)) := by
  suffices hi : LinearIndependent ℝ
      ![deriv circleCurve (bandScale (2 * π) w (s, 0)).1 +
          (bandScale (2 * π) w (s, 0)).2 • deriv halfTurning (bandScale (2 * π) w (s, 0)).1,
        halfTurning (bandScale (2 * π) w (s, 0)).1] by
    have key : Function.Injective (NormalBand.bandDeriv circleCurve halfTurning
        (bandScale (2 * π) w (s, 0)) ∘ bandScale (2 * π) w) :=
      (NormalBand.bandDeriv_injective hi).comp (bandScale_injective Real.two_pi_pos.ne' hw.ne')
    rw [mfderiv_eq_fderiv, bands, (hasFDerivAt_curveBand (fun _ => contDiff_data.1)
      (fun _ => contDiff_halfTurning) w i (s, 0)).fderiv]
    exact key
  rw [bandScale_apply, mul_zero, zero_smul, add_zero]
  set θ := 2 * π * s
  refine linearIndependent_of_planeDet ?_
  by_cases h : cos (θ / 2) = 0
  · refine Or.inr ⟨by simp [deriv_circleCurve], ?_, shadowL_deriv_circleCurve_ne_zero θ⟩
    have := sin_sq_add_cos_sq (θ / 2)
    simp [halfTurning]
    intro h'
    simp [h, h'] at this
  · left
    rw [deriv_circleCurve, halfTurning, shadowL_vec, shadowL_vec]
    simp [planeDet]
    intro h'
    apply h
    linear_combination (-1 : ℝ) * h' - cos (θ / 2) * sin_sq_add_cos_sq θ

/-- The core of the band with a half turn is the circle, a core system. -/
theorem isCoreSystem_moebius (w : ℝ) :
    IsCoreSystem 𝓘(ℝ, Space) fun i s => bands circleCurve halfTurning w i (s, 0) := by
  obtain ⟨v, -, hb, -⟩ := exists_flatBands
  simpa only [bands_core] using isCoreSystem_of_isBandFamily hb

/-- The shadow of the core of the band with a half turn is regular. -/
theorem isRegularOver_moebius (w : ℝ) :
    IsRegularOver spaceOrientation proj
      (fun i s => bands circleCurve halfTurning w i (s, 0)) univ := by
  obtain ⟨v, -, hb, -⟩ := exists_flatBands
  simpa only [bands_core] using isRegularOver_circle hb

/-- The vertical points of the band with a half turn are simple, and their signs add up to `1`. -/
theorem moebius_count {w : ℝ} (hw : 0 < w) :
    (∀ e ψ, IsFibreChart spaceOrientation proj e ψ → ∀ i s,
      proj (bands circleCurve halfTurning w i (s, 0)) ∈ e.source →
      twistDet proj e (bands circleCurve halfTurning w) i s = 0 →
      deriv (twistDet proj e (bands circleCurve halfTurning w) i) s ≠ 0) ∧
    IsHalfTwistNumber spaceOrientation proj (bands circleCurve halfTurning w) 1 := by
  have hpw : 2 * π * w ≠ 0 := by positivity
  have hsm := contMDiff_moebius w
  have hsin : ∀ s, cos (π * s) = 0 → sin (π * s) ≠ 0 := fun s hc hs => by
    simpa [hc, hs] using sin_sq_add_cos_sq (π * s)
  have hz : ∀ i s, twistDet proj logChart (bands circleCurve halfTurning w) i s = 0 ↔
      cos (π * s) = 0 := fun i s => by
    simp [twistDet_moebius, hpw]
  have hsimple : ∀ i s, twistDet proj logChart (bands circleCurve halfTurning w) i s = 0 →
      deriv (twistDet proj logChart (bands circleCurve halfTurning w) i) s ≠ 0 := fun i s h => by
    rw [deriv_twistDet_moebius]
    exact mul_ne_zero (by positivity) (hsin s ((hz i s).1 h))
  refine ⟨fun e ψ h i s hs h0 => isFibreChart_id.deriv_twistDet_ne_zero_of_isFibreChart h hsm i
    ⟨_, rfl⟩ (h.mem_range _ BoundarylessManifold.isInteriorPoint hs) (hsimple i s) h0,
    {((0 : Fin 1), (1 / 2 : ℝ))}, fun _ => 1, fun x => ?_, fun x hx e ψ h hsrc => ?_, by simp⟩
  · obtain ⟨i, s⟩ := x
    rw [(isFibreChart_id.isVerticalAt_iff hsm i BoundarylessManifold.isInteriorPoint
      (proj_mem_source _)).trans (hz i s), Subsingleton.elim i 0]
    simp only [Finset.mem_singleton, Prod.mk.injEq, true_and, mem_Ico]
    constructor
    · rintro rfl
      exact ⟨⟨by norm_num, by norm_num⟩,
        by rw [show π * (1 / 2) = π / 2 by ring, cos_pi_div_two]⟩
    · rintro ⟨⟨h0, h1⟩, hc⟩
      obtain ⟨k, hk⟩ := cos_eq_zero_iff.1 hc
      have hs : s = (2 * (k : ℝ) + 1) / 2 := by
        refine mul_left_cancel₀ Real.pi_ne_zero ?_
        linear_combination hk
      have hk0 : (-1 : ℤ) < k := by
        have : (-1 : ℝ) < k := by linarith
        exact_mod_cast this
      have hk1 : k < 1 := by
        have : (k : ℝ) < 1 := by linarith
        exact_mod_cast this
      rw [hs, show k = 0 by omega]
      norm_num
  · obtain ⟨i, s⟩ := x
    obtain ⟨-, rfl⟩ := Prod.mk.injEq .. ▸ Finset.mem_singleton.1 hx
    have hc : cos (π * (1 / 2)) = 0 := by
      rw [show π * (1 / 2) = π / 2 by ring, cos_pi_div_two]
    have hr := h.mem_range _ BoundarylessManifold.isInteriorPoint hsrc
    have hne : deriv (fun s => logChart (proj (bands circleCurve halfTurning w i (s, 0))))
        (1 / 2) ≠ 0 := by
      rw [deriv_shadow contDiff_data.1]
      exact smul_ne_zero (by positivity) (shadowL_deriv_circleCurve_ne_zero _)
    rw [isFibreChart_id.twistSign_eq h hsm i ⟨_, rfl⟩ hr ((hz i _).2 hc) hne]
    have hid : ∀ q : Space, chartHeight id q = q 2 := fun q => by
      rw [chartHeight, show (id : Space → Space) = fun x => x from rfl]
      exact congrArg (fun y : Space => y 2)
        (Function.leftInverse_invFun Function.injective_id q)
    have hlift : twistLift proj logChart id (bands circleCurve halfTurning w) i (1 / 2) =
        -w := by
      rw [twistLift]
      simp only [hid]
      have h0 : (fun u => bands circleCurve halfTurning w i (u, 0) 2) = fun _ => (0 : ℝ) := by
        funext u
        rw [bands_core]
        simp [circleCurve]
      rw [h0, deriv_const, mul_zero, sub_zero]
      have h1 : (fun t => bands circleCurve halfTurning w i (1 / 2, t) 2) = fun t => -w * t := by
        funext t
        simp [bands, curveBand, circleCurve, halfTurning,
          show 2 * π * (2 : ℝ)⁻¹ / 2 = π / 2 by ring]
      rw [h1]
      simp
    rw [twistSign, hlift, deriv_twistDet_moebius,
      show π * (1 / 2) = π / 2 by ring, sin_pi_div_two, mul_one, sign_neg (neg_lt_zero.2 hw),
      sign_pos (show 0 < 2 * π * w * π by positivity)]
    simp

end Export.BracketWitness
