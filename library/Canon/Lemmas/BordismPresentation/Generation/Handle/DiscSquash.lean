/-
A squashing of the plane which fixes the closed unit disc.
-/
import Canon.Lemmas.Analysis.RayMap
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# An embedding of a euclidean space into a slightly larger ball

A radial map of a finite-dimensional inner product space which fixes the closed unit ball, is an
injective local diffeomorphism and has its values in an open ball as close to it as desired.

## Main results

* `BordismPresentation.Handle.exists_squash`: the map.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Handle

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The space is embedded by a local diffeomorphism into the open ball of any squared radius
`ρ > 1`, the closed unit ball being fixed. -/
theorem exists_squash {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ r : V → V, IsLocalDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ r ∧ Injective r ∧
      (∀ w, ‖r w‖ ^ 2 < ρ) ∧ ∀ w, ‖w‖ ≤ 1 → r w = w := by
  set δ : ℝ := (ρ - 1) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set χ : ℝ → ℝ := SmoothReparam.step 1 (1 + δ) with hχ
  have h18 : 1 < 1 + δ := by linarith
  set k : ℝ → ℝ := fun q => √(1 + 2 * δ) / √(δ + q) with hk
  set g : V → ℝ := fun x => χ (‖x‖ ^ 2) * (k (‖x‖ ^ 2) - 1) with hg
  have hkpos : ∀ q : ℝ, 0 ≤ q → 0 < k q := fun q hq => by
    have : 0 < δ + q := by linarith
    simp only [hk]
    positivity
  have hksq : ∀ q : ℝ, 0 ≤ q → k q ^ 2 * (δ + q) = 1 + 2 * δ := fun q hq => by
    have h0 : 0 < δ + q := by linarith
    simp only [hk]
    rw [div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt h0.le]
    field_simp
  have hk1 : ∀ q : ℝ, 0 ≤ q → q ≤ 1 + δ → 1 ≤ k q := fun q hq hq' => by
    have h : 1 ≤ k q ^ 2 := by
      nlinarith [hksq q hq, mul_le_mul_of_nonneg_left
        (show δ + q ≤ 1 + 2 * δ by linarith) (sq_nonneg (k q))]
    nlinarith [hkpos q hq]
  have hgs : ContDiff ℝ ∞ g := by
    have h1 : ContDiff ℝ ∞ fun x : V => ‖x‖ ^ 2 := contDiff_norm_sq ℝ
    refine ((SmoothReparam.contDiff_step _ _).comp h1).mul (ContDiff.sub ?_ contDiff_const)
    have h2 : ContDiff ℝ ∞ fun x : V => √(δ + ‖x‖ ^ 2) :=
      (contDiff_const.add h1).sqrt fun x => (by positivity : (0 : ℝ) < δ + ‖x‖ ^ 2).ne'
    exact contDiff_const.div h2 fun x => (Real.sqrt_pos.2 (by positivity)).ne'
  have hinc : RayMap.IsRayIncreasing g := by
    intro x
    set q := ‖x‖ ^ 2 with hq
    have hq0 : 0 ≤ q := by positivity
    have hden : 0 < δ + q := by linarith
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2 * q) (2 * q) 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const q
    have hkd : HasDerivAt (fun s : ℝ => k (s ^ 2 * q)) (-(k q * q / (δ + q))) 1 := by
      have h := (hasDerivAt_const (1 : ℝ) √(1 + 2 * δ)).div
        ((hsq.const_add (δ)).sqrt (by simpa using hden.ne'))
        (by simpa using (Real.sqrt_pos.2 hden).ne')
      simp only [one_pow, one_mul] at h
      refine h.congr_deriv ?_
      simp only [hk]
      field_simp
      rw [Real.sq_sqrt (by positivity)]
      ring
    have hχd : HasDerivAt (fun s : ℝ => χ (s ^ 2 * q)) (deriv χ q * (2 * q)) 1 := by
      exact HasDerivAt.comp_of_eq (h₂ := χ) 1 (SmoothReparam.hasDerivAt_step 1 (1 + δ) q) hsq
        (by simp)
    refine ⟨1 + χ q * (k q - 1) +
      (deriv χ q * (2 * q) * (k q - 1) + χ q * (-(k q * q / (δ + q)))), ?_, ?_⟩
    · have b1 : 0 ≤ deriv χ q * (2 * q) * (k q - 1) := by
        rcases le_or_gt (1 + δ) q with h | h
        · rw [hχ, SmoothReparam.deriv_step_of_ge h18 h]; simp
        · exact mul_nonneg (mul_nonneg (SmoothReparam.deriv_step_nonneg h18 q) (by linarith))
            (sub_nonneg.2 (hk1 q hq0 h.le))
      have c0 : 0 ≤ χ q := SmoothReparam.step_nonneg _ _ _
      have c1 : χ q ≤ 1 := SmoothReparam.step_le_one _ _ _
      have e : k q - k q * q / (δ + q) = k q * δ / (δ + q) := by
        field_simp
        ring
      have hpos : 0 < k q * δ / (δ + q) :=
        div_pos (mul_pos (hkpos q hq0) hδ0) hden
      rw [← e] at hpos
      rcases c1.lt_or_eq with h | h
      · nlinarith [mul_nonneg c0 hpos.le]
      · rw [h]; linarith
    · have h := (hasDerivAt_id (1 : ℝ)).mul ((hχd.mul (hkd.sub_const 1)).const_add 1)
      have e : ∀ s : ℝ, g (s • x) = χ (s ^ 2 * q) * (k (s ^ 2 * q) - 1) := fun s => by
        simp only [hg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hq]
      simp only [id_eq, one_mul, one_pow, Pi.mul_apply] at h
      refine HasDerivAt.congr_deriv (h.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by simp [e s])) ?_
      ring
  refine ⟨RayMap.rayMap g, fun x => ?_, hinc.injective hgs.continuous, fun x => ?_, fun x hx => ?_⟩
  · have hs : ContDiff ℝ ∞ (RayMap.rayMap g) := (contDiff_const.add hgs).smul contDiff_id
    obtain ⟨L, hL⟩ :=
      hinc.exists_hasFDerivAt hgs.continuous ((hgs.differentiable (by simp)) x)
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun z => hs.contMDiff.contMDiffAt) ?_
    rw [mfderiv_eq_fderiv, hL.fderiv]
    exact L.bijective
  · set q := ‖x‖ ^ 2 with hq
    have hq0 : 0 ≤ q := by positivity
    have hn : ‖RayMap.rayMap g x‖ ^ 2 = (1 + g x) ^ 2 * q := by
      rw [RayMap.rayMap, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hgx : 1 + g x = (1 - χ q) + χ q * k q := by simp only [hg]; ring
    have c0 : 0 ≤ χ q := SmoothReparam.step_nonneg _ _ _
    have c1 : χ q ≤ 1 := SmoothReparam.step_le_one _ _ _
    have hbound : k q ^ 2 * q ≤ 1 + 2 * δ := by nlinarith [hksq q hq0]
    rw [hn, hgx]
    rcases le_or_gt (1 + δ) q with h | h
    · rw [show χ q = 1 from SmoothReparam.step_of_ge h18 h]
      linarith [show (1 - 1 + 1 * k q) ^ 2 * q = k q ^ 2 * q by ring]
    · have hle : (1 - χ q) + χ q * k q ≤ k q := by nlinarith [hk1 q hq0 h.le]
      have h1 : 0 ≤ (1 - χ q) + χ q * k q := by
        have := mul_nonneg c0 (hkpos q hq0).le
        linarith
      nlinarith [pow_le_pow_left₀ h1 hle 2]
  · refine RayMap.rayMap_of_eq_zero ?_
    have : χ (‖x‖ ^ 2) = 0 :=
      SmoothReparam.step_of_le h18 (by nlinarith [norm_nonneg x])
    simp [hg, this]

end BordismPresentation.Handle
