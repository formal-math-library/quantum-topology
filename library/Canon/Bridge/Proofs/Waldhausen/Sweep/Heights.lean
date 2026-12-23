import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Manifold3.Sweep.PlaneFibres
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# A family of heights between the coordinates of two diffeomorphisms

The height of a diffeomorphism of space is shrunk by dilations about the origin to an affine
function, moved through affine functions to another and grown to the height of a second
diffeomorphism, up to sign.  All members have plane levels, traced at a bounded speed in a ball.

## Main results

* `WaldhausenSphere.Sweep.exists_height_family`
-/

open Set Filter Topology Metric Module Manifold3.Sweep
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere.Sweep

/-- The negative of a function with plane fibres has plane fibres. -/
theorem hasPlaneFibres_neg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ}
    {K : Set V} {M : ℝ} (hf : HasPlaneFibres f K M) : HasPlaneFibres (fun x => -f x) K M := by
  obtain ⟨h, hh⟩ := hf
  refine ⟨((Homeomorph.refl ℂ).prodCongr (Homeomorph.neg ℝ)).trans h, fun w t => ?_⟩
  obtain ⟨hft, d, hd, hdM⟩ := hh w (-t)
  refine ⟨?_, -d, ?_, fun hK => ?_⟩
  · show -f (h (w, -t)) = t
    rw [hft, neg_neg]
  · show HasDerivAt (fun u => h (w, -u)) (-d) t
    simpa [Function.comp_def] using hd.scomp t (hasDerivAt_neg t)
  · rw [norm_neg]
    exact hdM hK

/-- The height of a diffeomorphism of space has plane fibres. -/
theorem exists_hasPlaneFibres_height (H : (EuclideanSpace ℝ (Fin 3)) ≃ₘ[ℝ]
    (EuclideanSpace ℝ (Fin 3))) (R : ℝ) :
    ∃ M, HasPlaneFibres (fun x => H x 2) (closedBall 0 R) M := by
  have hc : Continuous fun x => fderiv ℝ H.symm (H x) :=
    (H.symm.contDiff.continuous_fderiv (by simp)).comp H.contDiff.continuous
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
      R).exists_bound_of_continuousOn hc.continuousOn
  have hv : (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (EuclideanSpace.single 2 1) = 1 := by simp
  obtain ⟨h, hh⟩ := hasPlaneFibres_affine (K := univ) (V := (EuclideanSpace ℝ (Fin 3)))
      finrank_euclideanSpace_fin hv 0
  refine ⟨max M 0, h.trans H.toHomeomorph.symm, fun w t => ?_⟩
  obtain ⟨hft, d, hd, hdM⟩ := hh w t
  refine ⟨?_, fderiv ℝ H.symm (h (w, t)) d, ?_, fun hK => ?_⟩
  · show H (H.symm (h (w, t))) 2 = t
    rw [H.apply_symm_apply]
    simpa using hft
  · exact ((H.symm.contDiff.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t hd
  · have h1 := hM _ hK
    rw [show H (h.trans H.toHomeomorph.symm (w, t)) = h (w, t) from H.apply_symm_apply _] at h1
    refine ((fderiv ℝ H.symm (h (w, t))).le_opNorm d).trans ?_
    calc ‖fderiv ℝ H.symm (h (w, t))‖ * ‖d‖ ≤ max M 0 * 1 := by
          refine mul_le_mul (h1.trans (le_max_left _ _)) ?_ (norm_nonneg _) (le_max_right _ _)
          exact (hdM (mem_univ _)).trans (by simp)
      _ = max M 0 := mul_one _

/-- The dilations of a function about the origin, down to its first order part. -/
def dilation (f : (EuclideanSpace ℝ (Fin 3)) → ℝ) (p : ℝ × (EuclideanSpace ℝ (Fin 3))) : ℝ := f 0
    + Hadamard.meanFDeriv f (p.1 • p.2) p.2

/-- The dilations are smooth. -/
theorem contDiff_dilation {f : (EuclideanSpace ℝ (Fin 3)) → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ
    ∞ (dilation f) :=
  contDiff_const.add (Hadamard.contDiff_meanFDeriv_smul_apply hf)

/-- The last dilation is the first order part. -/
theorem dilation_zero (f : (EuclideanSpace ℝ (Fin 3)) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    dilation f (0, x) = f 0 + fderiv ℝ f 0 x := by
  simp [dilation, Hadamard.meanFDeriv_zero]

/-- A dilation is a rescaling. -/
theorem dilation_eq {f : (EuclideanSpace ℝ (Fin 3)) → ℝ} (hf : ContDiff ℝ ∞ f) {α : ℝ} (hα : α ≠
    0) (x : EuclideanSpace ℝ (Fin 3)) :
    dilation f (α, x) = f 0 + α⁻¹ * (f (α • x) - f 0) := by
  have h := Hadamard.meanFDeriv_apply hf (α • x)
  rw [map_smul, smul_eq_mul] at h
  rw [dilation, ← h, inv_mul_cancel_left₀ hα]

/-- The first dilation is the function. -/
theorem dilation_one {f : (EuclideanSpace ℝ (Fin 3)) → ℝ} (hf : ContDiff ℝ ∞ f) (x :
    EuclideanSpace ℝ (Fin 3)) : dilation f (1, x) = f x := by
  simp [dilation_eq hf one_ne_zero]

/-- The heights of two diffeomorphisms, one up to sign, are joined by a smooth family with plane
fibres of bounded speed in a ball. -/
theorem exists_height_family (H₀ H₁ : (EuclideanSpace ℝ (Fin 3)) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 3)))
    (R : ℝ) :
    ∃ (Φ : ℝ × (EuclideanSpace ℝ (Fin 3)) → ℝ) (M σ : ℝ), ContDiff ℝ ∞ Φ ∧ (σ = 1 ∨ σ = -1) ∧
      0 ≤ M ∧
      (∀ x, Φ (0, x) = H₀ x 2) ∧ (∀ x, Φ (1, x) = σ * H₁ x 2) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, HasPlaneFibres (fun x => Φ (s, x)) (closedBall 0 R) M := by
  have hsm : ∀ H : (EuclideanSpace ℝ (Fin 3)) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 3)), ContDiff ℝ ∞ fun x
      => H x 2 := fun H =>
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp H.contDiff
  have hne : ∀ H : (EuclideanSpace ℝ (Fin 3)) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 3)), ∃ v, fderiv ℝ (fun
      x => H x 2) 0 v ≠ 0 := fun H => by
    obtain ⟨M, h, hh⟩ := exists_hasPlaneFibres_height H 0
    obtain ⟨⟨w, t⟩, hwt⟩ := h.surjective 0
    obtain ⟨d, hd, -⟩ := (hh w t).2
    refine ⟨d, fun h0 => ?_⟩
    have h1 := (((hsm H).differentiable (by simp)) (h (w, t))).hasFDerivAt.comp_hasDerivAt t hd
    rw [hwt, h0] at h1
    have hid : HasDerivAt (fun u => H (h (w, u)) 2) 1 t := by
      rw [show (fun u => H (h (w, u)) 2) = id from funext fun u => (hh w u).1]
      exact hasDerivAt_id t
    exact zero_ne_one (h1.unique hid)
  -- a vector along which both first order parts move, and the sign
  obtain ⟨v, hv₀, hv₁⟩ : ∃ v, fderiv ℝ (fun x => H₀ x 2) 0 v ≠ 0 ∧
      fderiv ℝ (fun x => H₁ x 2) 0 v ≠ 0 := by
    obtain ⟨a, ha⟩ := hne H₀
    obtain ⟨b, hb⟩ := hne H₁
    by_cases h1 : fderiv ℝ (fun x => H₁ x 2) 0 a = 0
    · by_cases h0 : fderiv ℝ (fun x => H₀ x 2) 0 b = 0
      · exact ⟨a + b, by simp [h0, ha], by simp [h1, hb]⟩
      · exact ⟨b, h0, hb⟩
    · exact ⟨a, ha, h1⟩
  wlog hpos : 0 < fderiv ℝ (fun x => H₀ x 2) 0 v generalizing v
  · exact this (-v) (by simpa using hv₀) (by simpa using hv₁)
      (by rw [map_neg]; exact neg_pos.2 ((not_lt.1 hpos).lt_of_ne hv₀))
  obtain ⟨σ, hσ, hσpos⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * fderiv ℝ (fun x => H₁ x 2) 0 v := by
    rcases lt_or_gt_of_ne hv₁ with h | h
    exacts [⟨-1, Or.inr rfl, by linarith⟩, ⟨1, Or.inl rfl, by linarith⟩]
  set f₀ : (EuclideanSpace ℝ (Fin 3)) → ℝ := fun x => H₀ x 2
  set f₁ : (EuclideanSpace ℝ (Fin 3)) → ℝ := fun x => σ * H₁ x 2
  have hs₀ : ContDiff ℝ ∞ f₀ := hsm H₀
  have hs₁ : ContDiff ℝ ∞ f₁ := contDiff_const.mul (hsm H₁)
  have hd₁ : fderiv ℝ f₁ 0 = σ • fderiv ℝ (fun x => H₁ x 2) 0 :=
    (((hsm H₁).differentiable (by simp)) 0).hasFDerivAt.const_mul σ |>.fderiv
  set ℓ₀ := fderiv ℝ f₀ 0
  set ℓ₁ := fderiv ℝ f₁ 0
  have hℓ₁ : 0 < ℓ₁ v := by rw [show ℓ₁ = _ from hd₁]; simpa using hσpos
  obtain ⟨M₀, hM₀⟩ := exists_hasPlaneFibres_height H₀ R
  obtain ⟨M₁, hM₁⟩ : ∃ M, HasPlaneFibres f₁ (closedBall 0 R) M := by
    obtain ⟨M, hM⟩ := exists_hasPlaneFibres_height H₁ R
    rcases hσ with rfl | rfl
    · exact ⟨M, by simpa [f₁] using hM⟩
    · exact ⟨M, by simpa [f₁] using hasPlaneFibres_neg hM⟩
  set μ := min (ℓ₀ v) (ℓ₁ v)
  have hμ : 0 < μ := lt_min hpos hℓ₁
  set M := max (max M₀ M₁) (‖v‖ / μ)
  let α : ℝ → ℝ := fun s => Real.smoothTransition (1 - 3 * s)
  let θ : ℝ → ℝ := fun s => Real.smoothTransition (3 * s - 1)
  let β : ℝ → ℝ := fun s => Real.smoothTransition (3 * s - 2)
  have hst : ∀ a b : ℝ, ContDiff ℝ ∞ fun s => Real.smoothTransition (a * s + b) := fun a b =>
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  have hα : ContDiff ℝ ∞ α := by convert hst (-3) 1 using 3; ring
  have hθ : ContDiff ℝ ∞ θ := by convert hst 3 (-1) using 3; ring
  have hβ : ContDiff ℝ ∞ β := by convert hst 3 (-2) using 3; ring
  let Φ : ℝ × (EuclideanSpace ℝ (Fin 3)) → ℝ := fun p =>
    (1 - θ p.1) * dilation f₀ (α p.1, p.2) + θ p.1 * dilation f₁ (β p.1, p.2)
  refine ⟨Φ, M, σ, ?_, hσ, le_max_of_le_right (by positivity), fun x => ?_, fun x => ?_,
    fun s hs => ?_⟩
  · exact ((contDiff_const.sub (hθ.comp contDiff_fst)).mul ((contDiff_dilation hs₀).comp
      ((hα.comp contDiff_fst).prodMk contDiff_snd))).add ((hθ.comp contDiff_fst).mul
        ((contDiff_dilation hs₁).comp ((hβ.comp contDiff_fst).prodMk contDiff_snd)))
  · have h1 : θ 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have h2 : α 0 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    simp [Φ, h1, h2, dilation_one hs₀, f₀]
  · have h1 : θ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have h2 : β 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    simp [Φ, h1, h2, dilation_one hs₁, f₁]
  have hdil : ∀ {f : (EuclideanSpace ℝ (Fin 3)) → ℝ} {M' : ℝ}, ContDiff ℝ ∞ f → HasPlaneFibres f
      (closedBall 0 R) M' →
      M' ≤ M → 0 < fderiv ℝ f 0 v → μ ≤ fderiv ℝ f 0 v → ∀ a ∈ Icc (0 : ℝ) 1,
      HasPlaneFibres (fun x => dilation f (a, x)) (closedBall 0 R) M := by
    intro f M' hf hM' hle hfv hμv a ha
    rcases ha.1.eq_or_lt with h | h
    · subst h
      simp only [dilation_zero]
      refine (hasPlaneFibres_affine finrank_euclideanSpace_fin
        (v := (fderiv ℝ f 0 v)⁻¹ • v) (by simp [hfv.ne']) (f 0)).mono ?_
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hfv.le, inv_mul_eq_div]
      exact (div_le_div_of_nonneg_left (norm_nonneg _) hμ hμv).trans (le_max_right _ _)
    · simp only [dilation_eq hf h.ne']
      exact (hM'.dilate ⟨h, ha.2⟩ (f 0)).mono hle
  rcases le_or_gt s (1 / 3) with h | h
  · have h1 : θ s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [Φ, h1, sub_zero, one_mul, zero_mul, add_zero]
    exact hdil hs₀ hM₀ ((le_max_left _ _).trans (le_max_left _ _)) hpos (min_le_left _ _) _
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  rcases le_or_gt (2 / 3) s with h' | h'
  · have h1 : θ s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp only [Φ, h1, sub_self, one_mul, zero_mul, zero_add]
    exact hdil hs₁ hM₁ ((le_max_right _ _).trans (le_max_left _ _)) hℓ₁ (min_le_right _ _) _
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hα0 : α s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hβ0 : β s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  set L := (1 - θ s) • ℓ₀ + θ s • ℓ₁
  have hL : μ ≤ L v := by
    have := mul_le_mul_of_nonneg_left (min_le_left (ℓ₀ v) (ℓ₁ v))
      (sub_nonneg.2 (Real.smoothTransition.le_one (3 * s - 1)))
    have := mul_le_mul_of_nonneg_left (min_le_right (ℓ₀ v) (ℓ₁ v))
      (Real.smoothTransition.nonneg (3 * s - 1))
    simp only [L, θ, add_apply, smul_apply, smul_eq_mul, μ] at *
    nlinarith
  have heq : (fun x => Φ (s, x)) = fun x => ((1 - θ s) * f₀ 0 + θ s * f₁ 0) + L x :=
    funext fun x => by
    simp only [Φ, hα0, hβ0, dilation_zero, L, ℓ₀, ℓ₁, add_apply, smul_apply, smul_eq_mul]
    ring
  rw [heq]
  refine (hasPlaneFibres_affine finrank_euclideanSpace_fin (v := (L v)⁻¹ • v)
    (by simp [(hμ.trans_le hL).ne']) _).mono ?_
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (hμ.trans_le hL).le, inv_mul_eq_div]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) hμ hL).trans (le_max_right _ _)

end WaldhausenSphere.Sweep
