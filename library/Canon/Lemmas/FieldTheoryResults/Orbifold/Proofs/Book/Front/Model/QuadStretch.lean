/-
Stretching the quadrilateral of the reference over the plane.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Slit
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PlaneReferenceRow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The stretch of the reference quadrilateral

A smooth injective map of the plane with positive Jacobian fixes a given smaller quadrilateral
and carries the inside of the reference quadrilateral over any given disc.

## Main results

* `FieldTheoryResults.Orbifold.exists_quadStretch`: the map.
-/

open Set Function Filter Topology
open scoped ContDiff
open DefectTQFT.SurgeryHQFT.OpenBook.Model (slitDir det_eq)

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- **The stretch of the reference quadrilateral.** -/
theorem exists_quadStretch (g : ℕ) {θ : ℝ} (hθ : θ < 1) (B : ℝ) :
    ∃ S : ℂ → ℂ, ContDiff ℝ ∞ S ∧ Injective S ∧ (∀ z, 0 < (fderiv ℝ S z).det) ∧
      (∀ z, |quadAcross g z| + |quadUp g z| ≤ θ → S z = z) ∧
      ∀ y : ℂ, ‖y‖ ≤ B → ∃ x, |quadAcross g x| + |quadUp g x| < 1 ∧ S x = y := by
  set m : ℂ := ((regionMiddle g : ℝ) : ℂ) with hm
  set A : ℂ →L[ℝ] ℝ := (quadSide g).re⁻¹ • Complex.reCLM
  set U : ℂ →L[ℝ] ℝ := (quadHeight g)⁻¹ • (Complex.imCLM - (quadSide g).im • A)
  have hA : ∀ w, quadAcross g (m + w) = A w := fun w => by
    simp [A, quadAcross, hm]
    ring
  have hU : ∀ w, quadUp g (m + w) = U w := fun w => by
    simp [A, U, quadUp, quadAcross, hm]
    ring
  -- the smoothed gauge
  set σ := ((1 - θ) / 8) ^ 2 with hσ
  have hσ0 : 0 < σ := by rw [hσ]; positivity [sub_pos.2 hθ]
  set Φ : ℂ → ℝ := fun w => Real.sqrt (A w ^ 2 + σ) + Real.sqrt (U w ^ 2 + σ) with hΦdef
  have hlow : ∀ w, |A w| + |U w| ≤ Φ w := fun w =>
    add_le_add (Real.abs_le_sqrt (by linarith)) (Real.abs_le_sqrt (by linarith))
  have hupp : ∀ w, Φ w ≤ |A w| + |U w| + (1 - θ) / 4 := fun w => by
    have key : ∀ a : ℝ, Real.sqrt (a ^ 2 + σ) ≤ |a| + (1 - θ) / 8 := fun a => by
      refine Real.sqrt_le_iff.2 ⟨by linarith [abs_nonneg a], ?_⟩
      rw [hσ]
      nlinarith [sq_abs a, abs_nonneg a]
    linarith [key (A w), key (U w)]
  have hΦs : ContDiff ℝ ∞ Φ :=
    ((A.contDiff.pow 2).add contDiff_const).sqrt (fun w => by positivity) |>.add
      (((U.contDiff.pow 2).add contDiff_const).sqrt fun w => by positivity)
  have hray : ∀ w, ∀ k : ℝ, 1 ≤ k → Φ w ≤ Φ (k • w) := fun w k hk => by
    have hk2 : (1 : ℝ) ≤ k ^ 2 := one_le_pow₀ hk
    simp only [hΦdef, map_smul, smul_eq_mul, mul_pow]
    exact add_le_add (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (A w)]))
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (U w)]))
  -- the factor
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) B).exists_bound_of_continuousOn
    (continuous_quad g).continuousOn
  set N := |C| + 2 with hN
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; linarith [abs_nonneg C]
  set t₀ := θ + (1 - θ) / 4 with ht₀
  set t₁ := θ + (1 - θ) / 2 with ht₁
  have ht : 0 < t₁ - t₀ := by rw [ht₀, ht₁]; linarith
  set f : ℝ → ℝ := fun t => 1 + (N - 1) * Real.smoothTransition ((t - t₀) / (t₁ - t₀)) with hf
  have hfs : ContDiff ℝ ∞ f := contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
  have hf1 : ∀ t, 1 ≤ f t := fun t => le_add_of_nonneg_right
    (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))
  have hfm : Monotone f := fun a b hab => by
    simp only [hf]
    gcongr
    exact Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) ht.le)
  have hfid : ∀ t ≤ t₀, f t = 1 := fun t h => by
    simp [hf, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) ht.le)]
  have hfN : ∀ t, t₁ ≤ t → f t = N := fun t h => by
    simp [hf, Real.smoothTransition.one_of_one_le
      ((one_le_div ht).2 (by linarith : t₁ - t₀ ≤ t - t₀))]
  set F : ℂ → ℂ := fun z => m + f (Φ (z - m)) • (z - m) with hF
  have hFs : ContDiff ℝ ∞ F := contDiff_const.add
    ((hfs.comp (hΦs.comp (contDiff_id.sub contDiff_const))).smul
      (contDiff_id.sub contDiff_const))
  refine ⟨F, hFs, fun x y h => ?_, fun z => ?_, fun z hz => ?_, fun y hy => ?_⟩
  · have e : f (Φ (x - m)) • (x - m) = f (Φ (y - m)) • (y - m) := add_left_cancel h
    have key : ∀ u v : ℂ, f (Φ u) • u = f (Φ v) • v → f (Φ u) ≤ f (Φ v) → u = v :=
      fun u v e hle => by
      have hu : 0 < f (Φ u) := one_pos.trans_le (hf1 _)
      set k := f (Φ v) / f (Φ u) with hk
      have hk1 : 1 ≤ k := (one_le_div hu).2 hle
      have ev : k • v = u := by
        rw [hk, div_eq_inv_mul, mul_smul, ← e, inv_smul_smul₀ hu.ne']
      have := hfm (hray v k hk1)
      rw [ev] at this
      rw [← ev, hk, le_antisymm this hle, div_self hu.ne', one_smul]
    have h' : x - m = y - m := by
      rcases le_total (f (Φ (x - m))) (f (Φ (y - m))) with hle | hle
      exacts [key _ _ e hle, (key _ _ e.symm hle).symm]
    simpa using h'
  · set w := z - m
    have hsq : ∀ L : ℂ →L[ℝ] ℝ, HasFDerivAt (fun v => Real.sqrt (L (v - m) ^ 2 + σ))
        ((L w / Real.sqrt (L w ^ 2 + σ)) • L) z := fun L => by
      have h1 : HasFDerivAt (fun v => L (v - m)) L z :=
        (L.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const m)).congr_fderiv (by simp)
      refine (((h1.pow 2).add_const σ).sqrt (by positivity)).congr_fderiv ?_
      ext v
      simp [w]
      field_simp
    have hΦd := (hsq A).fun_add (hsq U)
    have hfd := ((hfs.differentiable (by simp) (Φ w)).hasDerivAt).comp_hasFDerivAt z hΦd
    have hFd : HasFDerivAt F (f (Φ w) • ContinuousLinearMap.id ℝ ℂ +
        (deriv f (Φ w) • ((A w / Real.sqrt (A w ^ 2 + σ)) • A +
          (U w / Real.sqrt (U w ^ 2 + σ)) • U)).smulRight w) z :=
      (hfd.smul ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const m)).const_add m
    rw [hFd.fderiv]
    set p := deriv f (Φ w) • ((A w / Real.sqrt (A w ^ 2 + σ)) • A +
      (U w / Real.sqrt (U w ^ 2 + σ)) • U) with hp
    have hpw : 0 ≤ p w := by
      have hd : 0 ≤ deriv f (Φ w) := hfm.deriv_nonneg
      simp only [hp, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        div_mul_eq_mul_div]
      exact mul_nonneg hd (add_nonneg (div_nonneg (mul_self_nonneg _) (Real.sqrt_nonneg _))
        (div_nonneg (mul_self_nonneg _) (Real.sqrt_nonneg _)))
    have e : p w = w.re * p 1 + w.im * p Complex.I := by
      conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • Complex.I by simp [Complex.re_add_im]]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hpos : 0 < f (Φ w) * (f (Φ w) + p w) :=
      mul_pos (one_pos.trans_le (hf1 _)) (by linarith [hf1 (Φ w)])
    rw [e] at hpos
    rw [det_eq]
    simp
    linarith
  · have hz' : Φ (z - m) ≤ t₀ := by
      refine (hupp _).trans ?_
      rw [← hA, ← hU, add_sub_cancel, ht₀]
      linarith
    simp [hF, hfid _ hz']
  · set w := y - m with hw
    obtain ⟨k, hk, hkeq⟩ := intermediate_value_Icc zero_le_one
      (f := fun k : ℝ => k * f (Φ (k • w)))
      (continuous_id.mul (hfs.continuous.comp (hΦs.continuous.comp
        (continuous_id.smul continuous_const)))).continuousOn
      (show (1 : ℝ) ∈ Icc _ _ by simpa using hf1 _)
    refine ⟨m + k • w, ?_, ?_⟩
    · by_contra hge
      push Not at hge
      rw [hA, hU] at hge
      have hN' := hfN (Φ (k • w)) (le_trans (by rw [ht₁]; linarith) (hge.trans (hlow _)))
      simp only [hN'] at hkeq
      have hgy : |A w| + |U w| ≤ |C| := by
        have := hC y (mem_closedBall_zero_iff.2 hy)
        rw [Real.norm_eq_abs] at this
        rw [← hA, ← hU, hw, add_sub_cancel]
        exact (le_abs_self _).trans (this.trans (le_abs_self C))
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul, abs_of_nonneg hk.1,
        ← mul_add] at hge
      nlinarith [mul_le_mul_of_nonneg_left hgy hk.1, abs_nonneg C]
    · dsimp only at hkeq
      simp only [hF, add_sub_cancel_left, smul_smul]
      rw [mul_comm, hkeq, one_smul, hw, add_sub_cancel]

end FieldTheoryResults.Orbifold

end
