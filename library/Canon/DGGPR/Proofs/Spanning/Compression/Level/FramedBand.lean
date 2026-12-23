/-
A band with a given vector at the point a half away from its core.
-/
import Canon.Other.Proofs.Manifold.Surface.AnnularBand
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Turning a band

A band can be reparametrised by a diffeomorphism of the plane that commutes with the period, so
that its second direction at the point `(0, 1/2)` is a positive multiple of any given vector and
its core becomes one of the old parallels at `0` and `1`.

## Main results

* `DGGPR.Spanning.exists_planeMove`, `DGGPR.Spanning.isAnnularBand_comp_planeMove`.
-/

open scoped Manifold ContDiff Real
open Set Function Real

noncomputable section

namespace DGGPR.Spanning

/-- The shear of the plane that fixes the lines at `0` and at `1/2`. -/
def shearMove (k : ℝ) : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) where
  toFun q := (q.1 + k * (2 * q.2 * (q.2 - 1 / 2)), q.2)
  invFun q := (q.1 - k * (2 * q.2 * (q.2 - 1 / 2)), q.2)
  left_inv q := Prod.ext (by simp) rfl
  right_inv q := Prod.ext (by simp) rfl
  contMDiff_toFun := ((contDiff_fst.add (contDiff_const.mul
    ((contDiff_const.mul contDiff_snd).mul (contDiff_snd.sub contDiff_const)))).prodMk
      contDiff_snd).contMDiff
  contMDiff_invFun := ((contDiff_fst.sub (contDiff_const.mul
    ((contDiff_const.mul contDiff_snd).mul (contDiff_snd.sub contDiff_const)))).prodMk
      contDiff_snd).contMDiff

/-- The tilt of the plane that fixes the axis and the point `(0, 1/2)`. -/
def tiltMove (η : ℝ) : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) where
  toFun q := (q.1, q.2 * exp (η * sin (2 * π * q.1)))
  invFun q := (q.1, q.2 * exp (-(η * sin (2 * π * q.1))))
  left_inv q := Prod.ext rfl (by simp [mul_assoc, ← exp_add])
  right_inv q := Prod.ext rfl (by simp [mul_assoc, ← exp_add])
  contMDiff_toFun := (contDiff_fst.prodMk (contDiff_snd.mul
    (contDiff_const.mul (contDiff_const.mul contDiff_fst).sin).exp)).contMDiff
  contMDiff_invFun := (contDiff_fst.prodMk (contDiff_snd.mul
    (contDiff_const.mul (contDiff_const.mul contDiff_fst).sin).neg.exp)).contMDiff

/-- The flip of the plane about the line at `1/2`. -/
def flipMove : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) where
  toFun q := (q.1, 1 - q.2)
  invFun q := (q.1, 1 - q.2)
  left_inv q := Prod.ext rfl (by simp)
  right_inv q := Prod.ext rfl (by simp)
  contMDiff_toFun := (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contMDiff
  contMDiff_invFun := (contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)).contMDiff

theorem shearMove_apply (k : ℝ) (q : ℝ × ℝ) :
    shearMove k q = (q.1 + k * (2 * q.2 * (q.2 - 1 / 2)), q.2) := rfl

theorem tiltMove_apply (η : ℝ) (q : ℝ × ℝ) :
    tiltMove η q = (q.1, q.2 * exp (η * sin (2 * π * q.1))) := rfl

theorem flipMove_apply (q : ℝ × ℝ) : flipMove q = (q.1, 1 - q.2) := rfl

theorem hasFDerivAt_shearMove (k : ℝ) : ∃ A : ℝ × ℝ →L[ℝ] ℝ × ℝ,
    HasFDerivAt (shearMove k) A ((0 : ℝ), (1 / 2 : ℝ)) ∧ ∀ v, A v = (v.1 + k * v.2, v.2) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 + k * (2 * q.2 * (q.2 - 1 / 2))) _
      ((0 : ℝ), (1 / 2 : ℝ)) :=
    hasFDerivAt_fst.add (((hasFDerivAt_snd.const_mul (2 : ℝ)).mul
      ((hasFDerivAt_snd (𝕜 := ℝ)).sub_const (1 / 2 : ℝ))).const_mul k)
  exact ⟨_, h1.prodMk hasFDerivAt_snd, fun v => Prod.ext (by simp) rfl⟩

theorem hasFDerivAt_tiltMove (η : ℝ) : ∃ A : ℝ × ℝ →L[ℝ] ℝ × ℝ,
    HasFDerivAt (tiltMove η) A ((0 : ℝ), (1 / 2 : ℝ)) ∧ ∀ v, A v = (v.1, v.2 + η * π * v.1) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.2 * exp (η * sin (2 * π * q.1))) _
      ((0 : ℝ), (1 / 2 : ℝ)) :=
    hasFDerivAt_snd.mul ((((hasFDerivAt_fst.const_mul (2 * π)).sin).const_mul η).exp)
  exact ⟨_, hasFDerivAt_fst.prodMk h1, fun v => Prod.ext rfl (by simp; ring)⟩

/-- **A move of the plane** sending the second direction at `(0, 1/2)` to a positive multiple of a
given vector. -/
theorem exists_planeMove {v : ℝ × ℝ} (hv : v ≠ 0) :
    ∃ (ψ : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ)) (r l : ℝ), 0 < l ∧
      (∀ t s, ψ (t + 1, s) = ((ψ (t, s)).1 + 1, (ψ (t, s)).2)) ∧ (∀ t, ψ (t, 0) = (t, r)) ∧
      ψ ((0 : ℝ), (1 / 2 : ℝ)) = ((0 : ℝ), (1 / 2 : ℝ)) ∧
      fderiv ℝ ψ ((0 : ℝ), (1 / 2 : ℝ)) ((0 : ℝ), (1 : ℝ)) = l • v := by
  obtain ⟨a, b⟩ := v
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · obtain ⟨A, hA, hA'⟩ := hasFDerivAt_shearMove (a / -b)
    refine ⟨(shearMove (a / -b)).trans flipMove, 1, 1 / -b, one_div_pos.2 (neg_pos.2 hb),
      fun t s => ?_,
      fun t => ?_, ?_, ?_⟩
    · simp [shearMove_apply, flipMove_apply, add_right_comm]
    · simp [shearMove_apply, flipMove_apply]
    · norm_num [shearMove_apply, flipMove_apply]
    · have hF : ∀ q : ℝ × ℝ, HasFDerivAt flipMove
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) q := fun q =>
        hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_sub 1)
      show fderiv ℝ (flipMove ∘ shearMove (a / -b)) _ _ = _
      rw [((hF _).comp _ hA).fderiv, ContinuousLinearMap.comp_apply, hA']
      simp [div_eq_mul_inv, hb.ne]
      ring_nf
  · have ha : a ≠ 0 := fun ha => hv (by simp [ha])
    set σ : ℝ := a / |a| with hσ
    have hσ2 : σ * σ = 1 := by rw [hσ, div_mul_div_comm, abs_mul_abs_self, div_self (by simpa)]
    obtain ⟨A, hA, hA'⟩ := hasFDerivAt_shearMove (σ / π)
    obtain ⟨T, hT, hT'⟩ := hasFDerivAt_tiltMove (-σ)
    have he : shearMove (σ / π) ((0 : ℝ), (1 / 2 : ℝ)) = ((0 : ℝ), (1 / 2 : ℝ)) := by
      norm_num [shearMove_apply]
    refine ⟨(shearMove (σ / π)).trans (tiltMove (-σ)), 0, 1 / (π * |a|), by positivity,
      fun t s => ?_, fun t => ?_, ?_, ?_⟩
    · simp [shearMove_apply, tiltMove_apply, add_right_comm _ (1 : ℝ), mul_add, Real.sin_add_two_pi]
    · simp [shearMove_apply, tiltMove_apply]
    · show tiltMove (-σ) (shearMove (σ / π) _) = _
      rw [he]
      simp [tiltMove_apply]
    · show fderiv ℝ (tiltMove (-σ) ∘ shearMove (σ / π)) _ _ = _
      rw [← he] at hT
      rw [(hT.comp _ hA).fderiv, ContinuousLinearMap.comp_apply, hA', hT']
      refine Prod.ext ?_ ?_
      · simp [hσ, div_eq_mul_inv]
        ring
      · simp
        field_simp
        linarith
  · obtain ⟨A, hA, hA'⟩ := hasFDerivAt_shearMove (a / b)
    refine ⟨shearMove (a / b), 0, 1 / b, by positivity, fun t s => ?_, fun t => ?_, ?_, ?_⟩
    · simp [shearMove_apply, add_right_comm]
    · simp [shearMove_apply]
    · norm_num [shearMove_apply]
    · rw [hA.fderiv, hA']
      simp [div_eq_mul_inv, hb.ne', mul_comm]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  {e : ℝ × ℝ → M}

/-- A band reparametrised by a move of the plane that commutes with the period is a band. -/
theorem isAnnularBand_comp_planeMove (he : Canon.IsAnnularBand (𝓡 2) e)
    (ψ : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ))
    (hψ : ∀ t s, ψ (t + 1, s) = ((ψ (t, s)).1 + 1, (ψ (t, s)).2)) :
    Canon.IsAnnularBand (𝓡 2) (e ∘ ψ) where
  contMDiff := he.contMDiff.comp ψ.contMDiff
  periodic t s := by
    show e (ψ (t + 1, s)) = e (ψ (t, s))
    rw [hψ, he.periodic]
  injective_mod p q h := by
    obtain ⟨h2, m, h1⟩ := he.injective_mod _ _ h
    have hper : ∀ n : ℤ, ψ (p.1 + n, p.2) = ((ψ p).1 + n, (ψ p).2) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        push_cast at ih ⊢
        rw [← add_assoc, hψ, ih, add_assoc]
      | pred n ih =>
        push_cast at ih ⊢
        have := hψ (p.1 + (-(n : ℝ) - 1)) p.2
        rw [show p.1 + (-(n : ℝ) - 1) + 1 = p.1 + -(n : ℝ) by ring, ih] at this
        refine Prod.ext ?_ ?_
        · have h' := congrArg Prod.fst this
          simp only at h'
          linarith
        · exact (congrArg Prod.snd this).symm
    have e' : ψ q = ψ (p.1 + (m : ℝ), p.2) := by rw [hper]; exact Prod.ext h1 h2.symm
    have hq : q = (p.1 + (m : ℝ), p.2) := ψ.injective e'
    exact ⟨by rw [hq], m, by rw [hq]⟩
  bijective_mfderiv q := by
    rw [mfderiv_comp q (he.contMDiff.mdifferentiableAt (by simp))
      (ψ.mdifferentiable (by simp) q)]
    exact (he.bijective_mfderiv _).comp
      (ψ.mfderivToContinuousLinearEquiv (by simp) q).bijective

end DGGPR.Spanning

end
