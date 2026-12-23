/-
Primitives of a symplectic form that come from one-forms on a vector space.
-/
import Canon.Lemmas.BareCurves.Tame
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Primitives from one-forms on the coordinates

## Main results

* `BareCurves.hasPrimitiveNear_of_contDiff`: a one-form on the space of the coordinates.
* `BareCurves.hasPrimitiveNear_of_scale`: a one-form on a ball, at another scale, for coordinates
  that come from a linear map.
-/

open Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- A smooth function on a ball extends from a smaller ball. -/
theorem exists_contDiff_eqOn_ball {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} {z : V} {r : ℝ}
    (hr : 0 < r) (hf : ContDiffOn ℝ ∞ f (ball z r)) :
    ∃ g : V → W, ContDiff ℝ ∞ g ∧ EqOn g f (ball z (r / 2)) := by
  let χ : ContDiffBump z := ⟨r / 2, 3 / 4 * r, by positivity, by linarith⟩
  refine ⟨fun x => χ x • f x, contDiff_iff_contDiffAt.2 fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ ball z r
    · exact χ.contDiffAt.smul (hf.contDiffAt (isOpen_ball.mem_nhds hx))
    · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
      have h1 : (closedBall z (3 / 4 * r))ᶜ ∈ 𝓝 x := isClosed_closedBall.isOpen_compl.mem_nhds
        fun h => hx (closedBall_subset_ball (by linarith) h)
      filter_upwards [h1] with y hy
      rw [χ.zero_of_le_dist (not_le.1 fun h => hy (mem_closedBall.2 h)).le, zero_smul]
  · exact (congrArg (· • f x) (χ.one_of_mem_closedBall (ball_subset_closedBall hx))).trans
      (one_smul ℝ _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {L : Set X} {w : X → V} {C r : ℝ} {x : X}

/-- A one-form on the space of the coordinates gives primitives. -/
theorem hasPrimitiveNear_of_contDiff (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) {κ : V → V →L[ℝ] ℝ}
    (hκ : ContDiff ℝ ∞ κ)
    (hσ : ∀ y, ‖w y - w x‖ < r → ∀ v v', σ.toFun y ![v, v'] =
      fderiv ℝ κ (w y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w y v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w y v') -
        fderiv ℝ κ (w y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w y v') (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w y v))
    (hC : ∀ z ∈ ball (w x) r, ∀ z' ∈ ball (w x) r, ‖κ z - κ z'‖ ≤ C * ‖z - z'‖)
    (hL : ∀ y ∈ L, ‖w y - w x‖ < r → κ (w y) = 0) : HasPrimitiveNear σ L w C r x := by
  refine ⟨κ ∘ w, hκ.contMDiff.comp hw, fun y hy v v' => ?_, fun y y' hy hy' =>
    hC _ (mem_ball_iff_norm.2 hy) _ (mem_ball_iff_norm.2 hy'), hL⟩
  have h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] ℝ) (κ ∘ w) y =
      (fderiv ℝ κ (w y)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w y) := by
    rw [mfderiv_comp y (hκ.contMDiff.mdifferentiableAt (by simp))
      (hw.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    rfl
  rw [hσ y hy, h]
  rfl

/-- The same for a one-form at another scale, on the values of a linear map. -/
theorem hasPrimitiveNear_of_scale (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {T : V →L[ℝ] W} (hT : ‖T‖ ≤ 1)
    {z₀ : W} {ρ r' : ℝ} (hρ : 0 < ρ) (hr' : 0 < r') (hC0 : 0 ≤ C) {κ : W → W →L[ℝ] ℝ}
    (hκ : ContDiffOn ℝ ∞ κ (ball z₀ r'))
    (hC : ∀ z ∈ ball z₀ r', ∀ z' ∈ ball z₀ r', ‖κ z - κ z'‖ ≤ C * ‖z - z'‖)
    (hr : ∀ z ∈ ball (w x) r, ρ⁻¹ • T z ∈ ball z₀ (r' / 2))
    (hσ : ∀ y, ‖w y - w x‖ < r → ∀ v v', σ.toFun y ![v, v'] =
      fderiv ℝ κ (ρ⁻¹ • T (w y)) (T (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w y v))
          (T (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w y v')) -
        fderiv ℝ κ (ρ⁻¹ • T (w y)) (T (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w y v'))
          (T (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w y v)))
    (hL : ∀ y ∈ L, ‖w y - w x‖ < r → κ (ρ⁻¹ • T (w y)) = 0) : HasPrimitiveNear σ L w C r x := by
  obtain ⟨g, hg, hgκ⟩ := exists_contDiff_eqOn_ball hr' hκ
  have hsub : ball z₀ (r' / 2) ⊆ ball z₀ r' := ball_subset_ball (by linarith)
  let A : (W →L[ℝ] ℝ) →L[ℝ] V →L[ℝ] ℝ := ContinuousLinearMap.precomp ℝ T
  have hA : ∀ l v, A l v = l (T v) := fun l v => rfl
  have hd (z : V) : HasFDerivAt (fun z => ρ • A (g (ρ⁻¹ • T z)))
      (ρ • A.comp ((fderiv ℝ g (ρ⁻¹ • T z)).comp (ρ⁻¹ • T))) z :=
    (A.hasFDerivAt.comp z (((hg.differentiable (by simp)) _).hasFDerivAt.comp z
      (T.hasFDerivAt.const_smul ρ⁻¹))).const_smul ρ
  have hd' (z : V) (hz : z ∈ ball (w x) r) (v v' : V) :
      fderiv ℝ (fun z => ρ • A (g (ρ⁻¹ • T z))) z v v' =
        fderiv ℝ κ (ρ⁻¹ • T z) (T v) (T v') := by
    have h1 : fderiv ℝ g (ρ⁻¹ • T z) = fderiv ℝ κ (ρ⁻¹ • T z) :=
      (hgκ.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hr z hz))).fderiv_eq
    rw [(hd z).fderiv, h1]
    simp [hA, hρ.ne']
  refine hasPrimitiveNear_of_contDiff hw (κ := fun z => ρ • A (g (ρ⁻¹ • T z)))
    ((A.contDiff.comp (hg.comp (T.contDiff.const_smul ρ⁻¹))).const_smul ρ)
    (fun y hy v v' => ?_) (fun z hz z' hz' => ?_) fun y hy hyr => ?_
  · exact (hσ y hy v v').trans (congrArg₂ (· - ·) (hd' _ (mem_ball_iff_norm.2 hy) _ _).symm
      (hd' _ (mem_ball_iff_norm.2 hy) _ _).symm)
  · have h1 : ‖A‖ ≤ 1 := by
      refine A.opNorm_le_bound zero_le_one fun l => ?_
      rw [one_mul]
      exact (l.opNorm_comp_le T).trans (mul_le_of_le_one_right (norm_nonneg _) hT)
    have h2 := hC _ (hsub (hr z hz)) _ (hsub (hr z' hz'))
    rw [← smul_sub, ← map_sub, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le] at h2
    have h3 : ρ • A (g (ρ⁻¹ • T z)) - ρ • A (g (ρ⁻¹ • T z')) =
        ρ • A (κ (ρ⁻¹ • T z) - κ (ρ⁻¹ • T z')) := by
      rw [map_sub, smul_sub, hgκ (hr z hz), hgκ (hr z' hz')]
    calc ‖ρ • A (g (ρ⁻¹ • T z)) - ρ • A (g (ρ⁻¹ • T z'))‖
        = ρ * ‖A (κ (ρ⁻¹ • T z) - κ (ρ⁻¹ • T z'))‖ := by
          rw [h3, norm_smul, Real.norm_of_nonneg hρ.le]
      _ ≤ ρ * (C * (ρ⁻¹ * ‖T (z - z')‖)) := by
          gcongr
          exact (A.le_of_opNorm_le h1 _).trans ((one_mul _).trans_le h2)
      _ = C * ‖T (z - z')‖ := by field_simp
      _ ≤ C * ‖z - z'‖ := by
          gcongr
          exact (T.le_of_opNorm_le hT _).trans_eq (one_mul _)
  · show ρ • A (g (ρ⁻¹ • T (w y))) = 0
    rw [hgκ (hr _ (mem_ball_iff_norm.2 hyr)), hL y hy hyr, map_zero, smul_zero]

end BareCurves
