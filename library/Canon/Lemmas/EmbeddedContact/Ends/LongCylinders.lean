/-
Long holomorphic cylinders are exponentially close to the cylinder over the orbit.
-/
import Canon.Lemmas.EmbeddedContact.Ends.NearlyConstant
import Canon.Lemmas.EmbeddedContact.Ends.NormalDecay

/-!
# Long cylinders

A long holomorphic cylinder close to the cylinder over a nondegenerate closed orbit is exponentially
close to it in the middle, up to a shift of height and angle.  Its distance from the orbit decays by
the equation of the orbit, and so the height and the angle are nearly holomorphic functions.

## Main result

* `EmbeddedContact.Ends.exists_norm_iteratedFDeriv_le`: the decay.
-/

open Complex Set
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

/-- The height and the angle as a complex number. -/
private def heightAngle : ℝ × ℝ × ℂ →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)).prod
      (ContinuousLinearMap.fst ℝ ℝ ℂ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))

private theorem heightAngle_apply (v : ℝ × ℝ × ℂ) : heightAngle v = v.1 + v.2.1 * I := by
  simp [heightAngle, Complex.equivRealProdCLM_symm_apply]

/-- The cylinder over the orbit. -/
private def orbitCylinder : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} (hK : IsTubeStructure K)
include hK

/-- **Long cylinders** near a nondegenerate orbit are exponentially close to the cylinder over it,
up to a shift of height and angle. -/
theorem exists_norm_iteratedFDeriv_le (hn : Function.Injective (loopOperator hK.isSymmetricLoop)) :
    ∃ ε > 0, ∃ δ > 0, ∀ n : ℕ, ∃ C, ∀ (R : ℝ) (u : ℝ × ℝ → ℝ × ℝ × ℂ),
      ContDiffOn ℝ ∞ u {z | |z.1| < R} →
      (∀ z, |z.1| < R → fderiv ℝ u z (1, 0) + K (u z).2 (fderiv ℝ u z (0, 1)) = 0) →
      (∀ s t, |s| < R → u (s, t + 1) = u (s, t) + (0, 1, 0)) →
      (∀ z, |z.1| < R → |(u z).2.1 - z.2| ≤ ε ∧ ‖(u z).2.2‖ ≤ ε) →
      ∃ a₀ θ₀ : ℝ, ∀ z, |z.1| ≤ R - 1 →
        ‖iteratedFDeriv ℝ n (fun z => u z - (z.1 + a₀, z.2 + θ₀, 0)) z‖ ≤
          C * Real.exp (-δ * (R - |z.1|)) := by
  obtain ⟨ε₁, hε₁, δ₁, hδ₁, hw⟩ := exists_hasDepthDecay_normal hK hn
  obtain ⟨ε₂, hε₂, hB⟩ := exists_norm_iteratedFDeriv_long_le hK
  obtain ⟨ε₃, hε₃, M, hM0, hM⟩ := hK.exists_norm_sub_le_mul
  set ε := min ε₁ (min ε₂ ε₃) with hε
  set δ := min δ₁ (1 / 12) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < δ₁ := by linarith [min_le_left δ₁ (1 / 12)]
  have hδ12 : 12 * δ < 1 := by linarith [min_le_right δ₁ (1 / 12)]
  let ι := {p : ℝ × (ℝ × ℝ → ℝ × ℝ × ℂ) // IsLongCylinder K ε p.1 p.2}
  let ρ (i : ι) (z : ℝ × ℝ) : ℝ := i.1.1 - |z.1|
  let g (i : ι) (z : ℝ × ℝ) : ℂ := heightAngle (i.1.2 z - orbitCylinder z)
  have hJ (i : ι) := isOpen_abs_lt i.1.1
  have hu (i : ι) {z : ℝ × ℝ} (hz : 0 < ρ i z) : ContDiffAt ℝ ∞ i.1.2 z :=
    i.2.contDiffOn.contDiffAt ((isOpen_heights (hJ i)).mem_nhds (sub_pos.1 hz))
  have hwδ : HasDepthDecay ρ δ₁ fun i z => (i.1.2 z).2.2 :=
    hw (fun i : ι => i.1.1) (fun i => i.1.2) fun i => i.2.mono (min_le_left _ _)
  have hg (i : ι) : IsPeriodicOn {s | |s| < i.1.1} (g i) :=
    ⟨heightAngle.contDiff.comp_contDiffOn (i.2.contDiffOn.sub orbitCylinder.contDiff.contDiffOn),
      fun s t hs => congrArg heightAngle (by
        rw [i.2.map_add_one s t hs]
        ext <;> simp [orbitCylinder])⟩
  have hgd (i : ι) (z : ℝ × ℝ) (hz : 0 < ρ i z) :
      fderiv ℝ (g i) z = heightAngle ∘L (fderiv ℝ i.1.2 z - orbitCylinder) :=
    (heightAngle.hasFDerivAt.comp z (((hu i hz).differentiableAt (by simp)).hasFDerivAt.sub
      orbitCylinder.hasFDerivAt)).fderiv
  have hρc (i : ι) : Continuous (ρ i) := by fun_prop
  have hg0 : HasDepthDecay ρ 0 fun i => fderiv ℝ (g i) := by
    have h1 : HasDepthDecay ρ 0 fun i : ι => fderiv ℝ i.1.2 := fun n c hc => by
      obtain ⟨C, hC⟩ := hB n c hc
      refine ⟨C, fun i z hz => ?_⟩
      rw [neg_zero, zero_mul, Real.exp_zero, mul_one, norm_iteratedFDeriv_fderiv]
      exact hC _ _ (i.2.mono ((min_le_right _ _).trans (min_le_left _ _))) z hz
    have hc (i : ι) (z : ℝ × ℝ) (hz : 0 < ρ i z) : ContDiffAt ℝ ∞ (fderiv ℝ i.1.2) z :=
      (hu i hz).fderiv_right (by simp)
    refine ((h1.add hc (fun i z hz => contDiffAt_const) (.const (-orbitCylinder))).clm
      (.compL ℝ (ℝ × ℝ) (ℝ × ℝ × ℂ) ℂ heightAngle) fun i z hz => (hc i z hz).add
        contDiffAt_const).congr fun i z hz => ?_
    filter_upwards [(isOpen_lt continuous_const (hρc i)).mem_nhds hz] with x hx
    rw [hgd i x hx, sub_eq_add_neg]
    rfl
  have hE : HasDepthDecay ρ δ fun i z => fderiv ℝ (g i) z (1, 0) + I * fderiv ℝ (g i) z (0, 1) := by
    have hc (i : ι) (z : ℝ × ℝ) (hz : 0 < ρ i z) : ContDiffAt ℝ ∞ (fderiv ℝ (g i)) z :=
      ((hg i).contDiffAt (hJ i) (show |z.1| < i.1.1 from sub_pos.1 hz)).fderiv_right (by simp)
    let L : (ℝ × ℝ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ ((1, 0) : ℝ × ℝ) +
      (I • ContinuousLinearMap.id ℝ ℂ) ∘L ContinuousLinearMap.apply ℝ ℂ ((0, 1) : ℝ × ℝ)
    refine HasDepthDecay.of_norm_le (f := fun i z => L (fderiv ℝ (g i) z))
      (fun i => abs_depth_sub_le i.1.1)
      (fun i z hz => L.contDiff.contDiffAt.comp z (hc i z hz)) (hg0.clm L hc) (fun c hc => ?_)
      hδ₁.le hδ1
    obtain ⟨C, hC⟩ := hwδ 0 c hc
    obtain ⟨B, hB⟩ := hB 0 c hc
    refine ⟨‖heightAngle‖ * (M * |C| * |B|), fun i z hz => ?_⟩
    have hz' : |z.1| < i.1.1 := by linarith
    set q := fderiv ℝ i.1.2 z (0, 1) with hq
    have h1 : L (fderiv ℝ (g i) z) =
        -heightAngle ((K (i.1.2 z).2 - K ((i.1.2 z).2.1, 0)) q) := by
      have h2 := eq_neg_of_add_eq_zero_left (i.2.holomorphic z hz')
      have h3 : L (fderiv ℝ (g i) z) = heightAngle (fderiv ℝ i.1.2 z (1, 0) - (1, 0, 0)) +
          I * heightAngle (q - (0, 1, 0)) := by
        rw [hgd i z (by linarith)]
        rfl
      rw [h3, h2, sub_apply, hK.apply_zero]
      simp only [heightAngle_apply]
      apply Complex.ext <;> simp <;> ring
    have h2 : ‖K (i.1.2 z).2 - K ((i.1.2 z).2.1, 0)‖ ≤ M * (|C| * Real.exp (-δ₁ * ρ i z)) := by
      refine (hM _ _ ((i.2.abs_sub_le z hz').2.trans
        ((min_le_right _ _).trans (min_le_right _ _)))).trans (mul_le_mul_of_nonneg_left ?_ hM0)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
      simpa using hC i z hz
    have h3 : ‖q‖ ≤ |B| := by
      have h4 := hB _ _ (i.2.mono ((min_le_right _ _).trans (min_le_left _ _))) z hz
      rw [norm_iteratedFDeriv_one] at h4
      exact ((fderiv ℝ i.1.2 z).le_of_opNorm_le_of_le (h4.trans (le_abs_self B)) (x := (0, 1))
        (by simp)).trans_eq (mul_one _)
    rw [h1, norm_neg]
    refine (heightAngle.le_opNorm_of_le
      (ContinuousLinearMap.le_of_opNorm_le_of_le _ h2 h3)).trans_eq (by ring)
  have hg1 : HasDepthDecay ρ (δ / 4) fun i z => g i z - g i 0 :=
    .sub_of_fderiv hg (by positivity) (.fderiv_of_cauchyRiemann hg hg0 hE hδ0 hδ12 (by linarith))
  let L₁ : ℂ →L[ℝ] ℝ × ℝ × ℂ := reCLM.prod (imCLM.prod 0)
  let L₂ : ℂ →L[ℝ] ℝ × ℝ × ℂ := .inr ℝ ℝ (ℝ × ℂ) ∘L .inr ℝ ℝ ℂ
  have hgc (i : ι) (z : ℝ × ℝ) (hz : 0 < ρ i z) : ContDiffAt ℝ ∞ (fun z => g i z - g i 0) z :=
    ((hg i).contDiffAt (hJ i) (show |z.1| < i.1.1 from sub_pos.1 hz)).sub contDiffAt_const
  have hwc (i : ι) (z : ℝ × ℝ) (hz : 0 < ρ i z) : ContDiffAt ℝ ∞ (fun z => (i.1.2 z).2.2) z :=
    (hu i hz).snd.snd
  have h := (hg1.clm L₁ hgc).add (fun i z hz => L₁.contDiff.contDiffAt.comp z (hgc i z hz))
    (fun i z hz => L₂.contDiff.contDiffAt.comp z (hwc i z hz))
    ((hwδ.mono (δ' := δ / 4) (by linarith)).clm L₂ hwc)
  refine ⟨ε, by positivity, δ / 4, by positivity, fun n => ?_⟩
  obtain ⟨C, hC⟩ := h n 1 one_pos
  refine ⟨C, fun R u h1 h2 h3 h4 => ?_⟩
  let i : ι := ⟨(R, u), h1, h2, h3, h4⟩
  refine ⟨(g i 0).re, (g i 0).im, fun z hz => ?_⟩
  have h5 : (fun z => u z - (z.1 + (g i 0).re, z.2 + (g i 0).im, 0)) =
      fun z => L₁ (g i z - g i 0) + L₂ (u z).2.2 := by
    funext z
    ext <;> simp [L₁, L₂, g, i, heightAngle_apply, orbitCylinder] <;> ring
  rw [h5]
  exact hC i z (by linarith)

end EmbeddedContact.Ends
