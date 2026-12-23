/-
Nearly holomorphic functions on long cylinders are nearly constant.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LongSlices
import Canon.Lemmas.EmbeddedContact.Ends.LoopMean

/-!
# Nearly holomorphic functions on long cylinders

Let `g` be a function with bounded derivatives on a long cylinder for which `∂g/∂s + i ∂g/∂t` decays
exponentially in the distance from the ends.  Then `g` differs from a constant by a function that
decays exponentially: the slices of `∂g/∂t` have mean zero, and on such loops `-i d/dt` has a gap.

## Main results

* `EmbeddedContact.Ends.HasDepthDecay.fderiv_of_cauchyRiemann`: the decay of the derivatives.
* `EmbeddedContact.Ends.HasDepthDecay.sub_of_fderiv`: **the constant**.
-/

open Complex Set
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

variable {ι : Type*} {R : ι → ℝ} {g : ι → ℝ × ℝ → ℂ} {δ δ' : ℝ}

/-- **The decay of the derivatives** of nearly holomorphic functions. -/
theorem HasDepthDecay.fderiv_of_cauchyRiemann (hg : ∀ i, IsPeriodicOn {s | |s| < R i} (g i))
    (hb : HasDepthDecay (fun i z => R i - |z.1|) 0 fun i => fderiv ℝ (g i))
    (he : HasDepthDecay (fun i z => R i - |z.1|) δ fun i z =>
      fderiv ℝ (g i) z (1, 0) + I * fderiv ℝ (g i) z (0, 1))
    (hδ : 0 < δ) (hδ1 : 12 * δ < 1) (hδ' : δ' < δ / 2) :
    HasDepthDecay (fun i z => R i - |z.1|) δ' fun i => fderiv ℝ (g i) := by
  have hJ (i) := isOpen_abs_lt (R i)
  set y : ι → ℝ × ℝ → ℂ := fun i z => fderiv ℝ (g i) z (0, 1) with hydef
  have hy (i) : IsPeriodicOn {s | |s| < R i} (y i) := (hg i).fderiv (hJ i) (0, 1)
  have hρ {i} {s c : ℝ} (hc : 0 < c) (h : c ≤ R i - |s|) : |s| < R i := by linarith
  have hy0 : HasDepthDecay (fun i z => R i - |z.1|) 0 y :=
    hb.clm (.apply ℝ ℂ ((0, 1) : ℝ × ℝ)) fun i z hz =>
      ((hg i).contDiffAt (hJ i) (show |z.1| < R i by linarith)).fderiv_right (by simp)
  have hT (i) {s : ℝ} (hs : |s| < R i) : turnMean (slice (y i) s) =
      slice (fun z => -I * fderiv ℝ (y i) z (0, 1) - (0 : ℂ →L[ℝ] ℂ) (y i z)) s := by
    rw [← loopOperator_slice isSymmetricLoop_zero (hy i) (hJ i) hs]
    refine (congrArg (loopOperator isSymmetricLoop_zero (slice (y i) s) + ·) ?_).trans (add_zero _)
    rw [hydef, ← loopDeriv_slice (hg i) (hJ i) hs, loopMean_loopDeriv]
  have hy1 : HasDepthDecay (fun i z => R i - |z.1|) δ' y := by
    refine .of_norm_slice_le (δ := δ) hy hy0 hδ.le
      (fun c hc => exists_norm_slice_le isSymmetric_turnMean norm_le_norm_turnMean hδ (by linarith)
        (ε := 0) le_rfl (by simp) one_pos hy (fun i => ?_) (fun c hc => ?_) ?_ ?_ hc) hδ'
    · exact (continuousOn_slice (isPeriodicOn_loopOperator isSymmetricLoop_zero (hy i) (hJ i))
        (hJ i)).congr fun s hs => hT i hs
    · obtain ⟨C, hC⟩ := hy0 0 c hc
      refine ⟨C, fun i s hs => norm_le_of_forall_le fun t => ?_⟩
      rw [slice_apply (hy i) (hJ i) (hρ hc hs)]
      simpa using hC i (s, t) hs
    · obtain ⟨C, hC⟩ := hy0 1 1 one_pos
      refine ⟨C, fun i s hs => norm_le_of_forall_le fun t => ?_⟩
      rw [hT i (hρ one_pos hs), slice_apply (isPeriodicOn_loopOperator isSymmetricLoop_zero (hy i)
        (hJ i)) (hJ i) (hρ one_pos hs)]
      have h1 := hC i (s, t) hs
      rw [neg_zero, zero_mul, Real.exp_zero, mul_one, norm_iteratedFDeriv_one] at h1
      rw [zero_apply, sub_zero, norm_mul, norm_neg, norm_I, one_mul]
      exact ((fderiv ℝ (y i) (s, t)).le_of_opNorm_le_of_le h1 (x := (0, 1))
        (by simp)).trans_eq (mul_one C)
    · obtain ⟨C, hC⟩ := he 1 1 one_pos
      refine ⟨C, fun i s hs => ?_⟩
      rw [zero_mul, zero_add]
      refine norm_le_of_forall_le fun t => ?_
      have hs' := hρ one_pos hs
      have h1 := hC i (s, t) hs
      rw [norm_iteratedFDeriv_one] at h1
      have h2 {k : ℝ × ℝ → ℂ} (hk : IsPeriodicOn {s | |s| < R i} k) :=
        (hk.differentiableAt (hJ i) (z := (s, t)) hs').hasFDerivAt
      have h3 := DFunLike.congr_fun ((h2 ((hg i).fderiv (hJ i) (1, 0))).add
        ((h2 (hy i)).const_mul I)).fderiv (0, 1)
      rw [hT i hs']
      change ‖(slice _ s : ℝ → ℂ) t - (slice _ s : ℝ → ℂ) t‖ ≤ _
      rw [slice_apply ((hy i).fderiv (hJ i) _) (hJ i) hs', slice_apply
        (isPeriodicOn_loopOperator isSymmetricLoop_zero (hy i) (hJ i)) (hJ i) hs',
        fderiv_fderiv_comm (hg i) (hJ i) (z := (s, t)) hs', zero_apply, sub_zero, neg_mul,
        sub_neg_eq_add]
      refine (congrArg norm h3.symm).trans_le ((ContinuousLinearMap.le_of_opNorm_le_of_le _ h1
        (x := (0, 1)) (by simp)).trans_eq (mul_one _))
  let L₁ : ℂ →L[ℝ] ℝ × ℝ →L[ℝ] ℂ := ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (.fst ℝ ℝ ℝ)
  let L₂ : ℂ →L[ℝ] ℝ × ℝ →L[ℝ] ℂ := ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (.snd ℝ ℝ ℝ)
  have hyc (i) (z : ℝ × ℝ) (hz : 0 < R i - |z.1|) : ContDiffAt ℝ ∞ (y i) z :=
    (hy i).contDiffAt (hJ i) (show |z.1| < R i by linarith)
  have hEc (i) (z : ℝ × ℝ) (hz : 0 < R i - |z.1|) : ContDiffAt ℝ ∞ (fun z =>
      fderiv ℝ (g i) z (1, 0) + I * fderiv ℝ (g i) z (0, 1)) z :=
    (((hg i).fderiv (hJ i) (1, 0)).contDiffAt (hJ i) (show |z.1| < R i by linarith)).add
      (contDiffAt_const.mul (hyc i z hz))
  have h1 := ((he.mono (δ' := δ') (by linarith)).clm L₁ hEc).add
    (fun i z hz => L₁.contDiff.contDiffAt.comp z (hEc i z hz))
    (fun i z hz => (L₂ - L₁ ∘L (I • .id ℝ ℂ)).contDiff.contDiffAt.comp z (hyc i z hz))
    (hy1.clm (L₂ - L₁ ∘L (I • .id ℝ ℂ)) hyc)
  convert h1 using 4
  ext <;> simp [L₁, L₂, hydef]

/-- **The constant.**  If the derivatives of a function decay, then the function tends to its value
in the middle. -/
theorem HasDepthDecay.sub_of_fderiv (hg : ∀ i, IsPeriodicOn {s | |s| < R i} (g i)) (hδ : 0 < δ)
    (h : HasDepthDecay (fun i z => R i - |z.1|) δ fun i => fderiv ℝ (g i)) :
    HasDepthDecay (fun i z => R i - |z.1|) δ fun i z => g i z - g i 0 := by
  have h0 : (fun i => fderiv ℝ fun z => g i z - g i 0) = fun i => fderiv ℝ (g i) :=
    funext fun i => funext fun z => fderiv_sub_const _
  refine .of_fderiv (fun c hc => ?_) (h0 ▸ h)
  obtain ⟨C, hC⟩ := h 0 c hc
  simp only [norm_iteratedFDeriv_zero] at hC
  refine ⟨|C| + |C| / δ, fun i z hz => ?_⟩
  have hJ := isOpen_abs_lt (R i)
  have hd (x : ℝ × ℝ) (hx : |x.1| ≤ |z.1|) : DifferentiableAt ℝ (g i) x :=
    (hg i).differentiableAt hJ (show |x.1| < R i by linarith)
  have hC' (x : ℝ × ℝ) (hx : |x.1| ≤ |z.1|) :
      ‖fderiv ℝ (g i) x‖ ≤ |C| * Real.exp (-δ * (R i - |x.1|)) :=
    (hC i x (by linarith)).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  have h1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖g i (z.1, t) - g i (z.1, 0)‖ ≤ |C| * Real.exp (-δ * (R i - |z.1|)) := by
    have h2 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => g i (z.1, t)) (C := |C| * Real.exp (-δ * (R i - |z.1|)))
      (fun t _ => (hasDerivAt_angle (hd (z.1, t) le_rfl)).hasDerivWithinAt) (fun t _ => ?_)
      (left_mem_Icc.2 zero_le_one) ht
    · refine h2.trans (mul_le_of_le_one_right (by positivity) ?_)
      rw [sub_zero, Real.norm_of_nonneg ht.1]
      exact ht.2
    · exact ((fderiv ℝ (g i) (z.1, t)).le_of_opNorm_le_of_le (hC' (z.1, t) le_rfl)
        (x := (0, 1)) (by simp)).trans_eq (mul_one _)
  have h2 : ‖g i (z.1, 0) - g i 0‖ ≤ |C| / δ * Real.exp (-δ * (R i - |z.1|)) := by
    obtain ⟨σ, hσ, hz1⟩ : ∃ σ : ℝ, |σ| = 1 ∧ |z.1| * σ = z.1 := by
      rcases abs_cases z.1 with h | h
      · exact ⟨1, abs_one, by rw [h.1, mul_one]⟩
      · exact ⟨-1, by simp, by rw [h.1]; ring⟩
    have habs {x : ℝ} (hx : 0 ≤ x) : |x * σ| = x := by rw [abs_mul, hσ, mul_one, abs_of_nonneg hx]
    have hf (x : ℝ) (hx : x ∈ Icc 0 |z.1|) : HasDerivAt (fun x => g i (x * σ, 0) - g i 0)
        (fderiv ℝ (g i) (x * σ, 0) (σ, 0)) x :=
      ((hd (x * σ, 0) ((habs hx.1).trans_le hx.2)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_mul_const σ).prodMk (hasDerivAt_const x 0))).sub_const _
    have h3 := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := fun x => g i (x * σ, 0) - g i 0) (a := 0) (b := |z.1|)
      (B := fun x => |C| / δ * Real.exp (-δ * (R i - x)))
      (B' := fun x => |C| * Real.exp (-δ * (R i - x)))
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hf x (Ico_subset_Icc_self hx)).hasDerivWithinAt) ?_ (fun x => ?_)
      (fun x hx => ?_) (right_mem_Icc.2 (abs_nonneg _))
    · simpa only [hz1] using h3
    · rw [zero_mul, Prod.mk_zero_zero, sub_self, norm_zero]
      positivity
    · have h4 := ((((hasDerivAt_id x).const_sub (R i)).const_mul (-δ)).exp).const_mul (|C| / δ)
      refine h4.congr_deriv ?_
      simp only [id_eq]
      field_simp
    · have hx' := habs hx.1
      have h4 := hC' (x * σ, 0) (hx'.trans_le hx.2.le)
      rw [hx'] at h4
      exact (ContinuousLinearMap.le_of_opNorm_le_of_le _ h4 (x := (σ, 0))
        (by simp [Prod.norm_def, hσ])).trans_eq (mul_one _)
  obtain ⟨t, ht, hzt⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun t => g i (z.1, t))
    (fun t => (hg i).map_add_one z.1 t (show |z.1| < R i by linarith)) one_pos z.2
  rw [add_mul, show g i z = g i (z.1, t) from hzt, ← sub_add_sub_cancel _ (g i (z.1, 0))]
  exact (norm_add_le _ _).trans (add_le_add (h1 t (Ico_subset_Icc_self ht)) h2)

end EmbeddedContact.Ends
