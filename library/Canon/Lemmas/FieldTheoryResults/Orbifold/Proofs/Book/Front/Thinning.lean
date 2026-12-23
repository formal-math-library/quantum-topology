/-
Thinning towards the plane of the holed rectangles.
-/
import Canon.Lemmas.Analysis.Distribution.ProductTest
import Canon.Lemmas.IsotopyExtension.Ambient
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Thinning

A compact set of space is carried near the plane `x₁ = 0` along the upright segments to it by a
diffeomorphism that scales the coordinate `x₁` there and is the identity outside a given
neighbourhood of the segments.

## Main results

* `FieldTheoryResults.Orbifold.exists_thinning`: the diffeomorphism.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The point on the upright segment through `x` at the proportion `s` of the height. -/
def scaleNormal (s : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  x + ((s - 1) * x 1) • EuclideanSpace.single 1 1

/-- Scaling the height twice. -/
theorem scaleNormal_scaleNormal (s t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    scaleNormal s (scaleNormal t x) = scaleNormal (s * t) x := by
  ext i
  fin_cases i <;> simp [scaleNormal]
  ring

/-- Scaling is continuous in the proportion and the point. -/
theorem continuous_scaleNormal : Continuous fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) => scaleNormal
    p.1 p.2 :=
  continuous_snd.add (((continuous_fst.sub continuous_const).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp continuous_snd)).smul continuous_const)

/-- One small step of thinning. -/
theorem exists_thinning_step {S O : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsCompact S)
    (hO : IsOpen O) (hSO : S ⊆ O) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ, |a| ≤ δ → ∃ f : (EuclideanSpace ℝ (Fin 3)) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        (EuclideanSpace ℝ (Fin 3)),
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) f ∧
        (∀ x ∉ O, f x = x) ∧ ∀ x ∈ S, f x = scaleNormal (1 + a) x := by
  obtain ⟨ρ, hρ, hρc, hρsub, hρS⟩ := exists_contDiff_eq_one_of_isCompact hS hO hSO
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => (ρ x * x 1) •
      EuclideanSpace.single 1 1
  have hg : ContDiff ℝ ∞ g := (hρ.mul (contDiff_piLp_apply (p := 2) (i := 1))).smul contDiff_const
  have hgc : HasCompactSupport (fderiv ℝ g) := by
    refine HasCompactSupport.fderiv ℝ ?_
    exact (hρc.mul_right).smul_right
  obtain ⟨L, hL⟩ := hgc.exists_bound_of_continuous (hg.continuous_fderiv (by simp))
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  refine ⟨1 / (2 * (L + 1)), by positivity, fun a ha => ?_⟩
  have hga : ContDiff ℝ ∞ (a • g) := hg.const_smul a
  have hbound : ∀ x, ‖fderiv ℝ (a • g) x‖₊ ≤ (1 / 2 : NNReal) := fun x => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, fderiv_const_smul (hg.differentiable (by simp) x)]
    rw [norm_smul, Real.norm_eq_abs]
    calc |a| * ‖fderiv ℝ g x‖ ≤ 1 / (2 * (L + 1)) * L :=
          mul_le_mul ha (hL x) (norm_nonneg _) (by positivity)
      _ ≤ _ := by
        push_cast
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
  obtain ⟨K, hK, hKl, hKr⟩ :=
    IsotopyExtension.exists_contDiff_inverse_id_add (by simp) hga (by norm_num) hbound
  refine ⟨⟨⟨fun x => x + (a • g) x, K, hKl, hKr⟩, (contDiff_id.add hga).contMDiff,
    hK.contMDiff⟩, fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    show 0 < (fderiv ℝ (fun y => y + (a • g) y) x).det
    have hd : HasFDerivAt (fun y => y + (a • g) y)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) + fderiv ℝ (a • g) x) x :=
      (hasFDerivAt_id x).add (hga.differentiable (by simp) x).hasFDerivAt
    rw [hd.fderiv]
    -- the determinant does not vanish on the way from the identity
    let F : ℝ → ℝ := fun s =>
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) + s • fderiv ℝ (a • g) x).det
    have hne : ∀ s ∈ Icc (0 : ℝ) 1, F s ≠ 0 := fun s hs => by
      have hs' : ‖-(s • fderiv ℝ (a • g) x)‖ < 1 := by
        rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
        have h2 : ‖fderiv ℝ (a • g) x‖ ≤ 1 / 2 := by exact_mod_cast hbound x
        nlinarith [hs.2, norm_nonneg (fderiv ℝ (a • g) x)]
      have h3 := LinearEquiv.isUnit_det'
        (ContinuousLinearEquiv.ofUnit (Units.oneSub _ hs')).toLinearEquiv
      have he : ((ContinuousLinearEquiv.ofUnit (Units.oneSub _ hs')).toLinearEquiv : EuclideanSpace
          ℝ (Fin 3) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3))) =
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) + s • fderiv ℝ (a • g) x :
              EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3))) := by
        refine LinearMap.ext fun y => ?_
        simp [ContinuousLinearEquiv.ofUnit]
      rw [he] at h3
      exact h3.ne_zero
    have hF : Continuous F :=
      ContinuousLinearMap.continuous_det.comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have hF0 : F 0 = 1 := by simp [F, ContinuousLinearMap.det]
    by_contra hneg
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one hF.continuousOn
      (show (0 : ℝ) ∈ Icc (F 1) (F 0) from
        ⟨by simpa [F] using not_lt.1 hneg, hF0 ▸ zero_le_one⟩)
    exact hne s hs hs0
  · have h0 : ρ x = 0 := notMem_support.1 fun h => hx (hρsub (subset_tsupport _ h))
    show x + (a • g) x = x
    simp [g, h0]
  · show x + (a • g) x = scaleNormal (1 + a) x
    simp [g, hρS x hx, scaleNormal, smul_smul]

/-- **Thinning.** -/
theorem exists_thinning {K O : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : ∀ x ∈ K, ∀ s ∈ Icc (0 : ℝ) 1, scaleNormal s x ∈ O) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) :
    ∃ f : (EuclideanSpace ℝ (Fin 3)) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (EuclideanSpace ℝ (Fin 3)),
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) f ∧
        (∀ x ∉ O, f x = x) ∧ ∀ x ∈ K, f x = scaleNormal ε x := by
  let S := (fun p : ℝ × (EuclideanSpace ℝ (Fin 3)) => scaleNormal p.1 p.2) '' (Icc (0 : ℝ) 1 ×ˢ K)
  obtain ⟨δ, hδ, hstep⟩ := exists_thinning_step (isCompact_Icc.prod hK |>.image
    continuous_scaleNormal) hO (image_subset_iff.2 fun p hp => hKO p.2 hp.2 p.1 hp.1)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (-Real.log ε / δ))
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hn.le)
  -- the ratio of one step
  let q := Real.exp (Real.log ε / n)
  have hq : |q - 1| ≤ δ := by
    have h1 : Real.log ε / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos hε.le hε1) hn0.le
    have h2 : q ≤ 1 := Real.exp_le_one_iff.2 h1
    have h3 : Real.log ε / n + 1 ≤ q := Real.add_one_le_exp _
    have h4 : -δ ≤ Real.log ε / n := by
      rw [le_div_iff₀ hn0]
      have := (le_max_right _ _).trans hn.le
      rw [div_le_iff₀ hδ] at this
      linarith
    rw [abs_le]
    constructor <;> linarith
  have hq01 : q ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos hε.le hε1) hn0.le)⟩
  obtain ⟨f, hfo, hfoff, hf⟩ := hstep (q - 1) hq
  have key : ∀ j : ℕ, ∃ F : (EuclideanSpace ℝ (Fin 3)) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ (EuclideanSpace ℝ (Fin 3)),
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) F ∧
        (∀ x ∉ O, F x = x) ∧ ∀ x ∈ K, F x = scaleNormal (q ^ j) x := by
    intro j
    induction j with
    | zero =>
      exact ⟨Diffeomorph.refl (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞, fun x =>
          Manifold.Orientation.preservesAt_id _ x,
        fun _ _ => rfl, fun x _ => by simp [scaleNormal]⟩
    | succ j ih =>
      obtain ⟨F, hFo, hFoff, hF⟩ := ih
      refine ⟨F.trans f, fun x => (hfo (F x)).comp (hFo x)
        (f.contMDiff.mdifferentiable (by simp) _) (F.contMDiff.mdifferentiable (by simp) _),
        fun x hx => by simp [hFoff x hx, hfoff x hx], fun x hx => ?_⟩
      have hmem : scaleNormal (q ^ j) x ∈ S :=
        ⟨(q ^ j, x), ⟨⟨pow_nonneg hq01.1 _, pow_le_one₀ hq01.1 hq01.2⟩, hx⟩, rfl⟩
      simp [hF x hx, hf _ hmem, scaleNormal_scaleNormal, pow_succ']
  obtain ⟨F, hFo, hFoff, hF⟩ := key n
  refine ⟨F, hFo, hFoff, fun x hx => ?_⟩
  rw [hF x hx, ← Real.exp_nat_mul, mul_div_cancel₀ _ hn0.ne', Real.exp_log hε]

end FieldTheoryResults.Orbifold

end
