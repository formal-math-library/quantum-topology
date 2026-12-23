/-
Calculus on the interval `[0, 1]` as a manifold with boundary, and changes of parameter of arcs
and circles.
-/
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The interval as a parameter space

* `Clasper.mfderiv_comp_subtypeVal_Icc_one`: the derivative along `[0, 1]` of a real function.
* `Clasper.mfderiv_Icc_eq_zero_of_deriv_eq_zero`: a map of `[0, 1]` to itself whose coordinate has
  vanishing derivative at a point has vanishing differential there.
* `Clasper.diffeomorph_Icc_apply_one`: a diffeomorphism of `[0, 1]` fixing `0` fixes `1`.
* `Clasper.deriv_pos_of_diffeomorph_of_add_two_pi`: a diffeomorphism of the line commuting with
  the translation by `2π` has positive derivative.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- The derivative along the interval `[0, 1]` of the restriction of a real function: on the unit
tangent vector of the interval it is the usual derivative. -/
theorem mfderiv_comp_subtypeVal_Icc_one {g : ℝ → ℝ} (t : Set.Icc (0 : ℝ) 1)
    (hg : DifferentiableAt ℝ g t) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s : Set.Icc (0 : ℝ) 1 => g s) t 1 = deriv g t := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g (t : ℝ) := hg.mdifferentiableAt
  have h2 : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) t :=
    contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) (by simp)
  have h3 := mfderiv_comp t h1 h2
  have h4 : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) t 1 = (1 : ℝ) :=
    mfderiv_subtypeVal_Icc_one t
  have h5 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g (t : ℝ) = fderiv ℝ g t := mfderiv_eq_fderiv
  have h6 : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s : Set.Icc (0 : ℝ) 1 => g s) t 1
      = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g (t : ℝ)
          (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) t 1) :=
    congrArg (fun φ => φ 1) h3
  have h7 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g (t : ℝ)
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) t 1) = fderiv ℝ g t (1 : ℝ) :=
    (congrArg (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g (t : ℝ)) h4).trans
      (congrArg (fun φ : ℝ →L[ℝ] ℝ => φ 1) h5)
  have h8 : fderiv ℝ g t (1 : ℝ) = deriv g t := fderiv_apply_one_eq_deriv
  exact h6.trans (h7.trans h8)

/-- A linear map on the tangent line of the interval that kills the unit tangent vector is
zero. -/
theorem eq_zero_of_apply_one_Icc_eq_zero {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F]
    (z : Set.Icc (0 : ℝ) 1) (L : TangentSpace (𝓡∂ 1) z →L[ℝ] F)
    (h : L (1 : TangentSpace (𝓡∂ 1) z) = 0) : L = 0 := by
  have h1 : (1 : TangentSpace (𝓡∂ 1) z) ≠ 0 := by
    intro h0
    have h2 := mfderiv_subtypeVal_Icc_one z
    rw [h0, map_zero] at h2
    exact (zero_ne_one : (0 : ℝ) ≠ 1) h2
  have hfin : Module.finrank ℝ (TangentSpace (𝓡∂ 1) z) = 1 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1
    simp
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one hfin h1 v
  rw [map_smul, h, smul_zero]
  rfl

/-- A smooth map of the interval to itself whose coordinate is a function with vanishing
derivative at a point has vanishing differential there. -/
theorem mfderiv_Icc_eq_zero_of_deriv_eq_zero {b : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1}
    {t : Set.Icc (0 : ℝ) 1} (hb : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) b t) {g : ℝ → ℝ}
    (hg : ∀ s : Set.Icc (0 : ℝ) 1, (b s : ℝ) = g s) (hd : DifferentiableAt ℝ g t)
    (h0 : deriv g t = 0) : mfderiv (𝓡∂ 1) (𝓡∂ 1) b t = 0 := by
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) (b t) :=
    contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) (by simp)
  have hcomp := mfderiv_comp t hval hb
  have e : (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) ∘ b = fun s : Set.Icc (0 : ℝ) 1 => g s :=
    funext hg
  have h1 := mfderiv_comp_subtypeVal_Icc_one t hd
  rw [← e, hcomp, h0] at h1
  -- the image of the unit vector is a multiple of the unit vector
  have hone : (1 : TangentSpace (𝓡∂ 1) (b t)) ≠ 0 := by
    intro h'
    have h2 := mfderiv_subtypeVal_Icc_one (b t)
    rw [h', map_zero] at h2
    exact (zero_ne_one : (0 : ℝ) ≠ 1) h2
  have hfin : Module.finrank ℝ (TangentSpace (𝓡∂ 1) (b t)) = 1 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1
    simp
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hfin hone
    (mfderiv (𝓡∂ 1) (𝓡∂ 1) b t (1 : TangentSpace (𝓡∂ 1) t))
  have h3 : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) (b t)
      (mfderiv (𝓡∂ 1) (𝓡∂ 1) b t (1 : TangentSpace (𝓡∂ 1) t)) = (0 : ℝ) := h1
  rw [← hc, map_smul, mfderiv_subtypeVal_Icc_one] at h3
  have hc0 : c = 0 := by
    have h4 : c • (1 : ℝ) = 0 := h3
    simpa using h4
  refine eq_zero_of_apply_one_Icc_eq_zero (F := TangentSpace (𝓡∂ 1) (b t)) t _ ?_
  rw [← hc, hc0, zero_smul]

/-- A diffeomorphism of the real line that commutes with the translation by `2π` has positive
derivative everywhere. -/
theorem deriv_pos_of_diffeomorph_of_add_two_pi (φ : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ)
    (hper : ∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi) (t : ℝ) : 0 < deriv φ t := by
  have hφ : ContDiff ℝ ∞ φ := contMDiff_iff_contDiff.1 φ.contMDiff
  have hψ : ContDiff ℝ ∞ φ.symm := contMDiff_iff_contDiff.1 φ.symm.contMDiff
  have hdφ : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hdψ : Differentiable ℝ φ.symm := hψ.differentiable (by simp)
  have hne : deriv φ t ≠ 0 := by
    intro h0
    have h1 : HasDerivAt (fun s => φ.symm (φ s)) (deriv φ.symm (φ t) * deriv φ t) t :=
      (hdψ (φ t)).hasDerivAt.comp t (hdφ t).hasDerivAt
    have h2 : (fun s => φ.symm (φ s)) = id := funext fun s => φ.symm_apply_apply s
    rw [h2, h0, mul_zero] at h1
    exact one_ne_zero ((hasDerivAt_id t).unique h1)
  have hmono : StrictMono φ := by
    rcases hφ.continuous.strictMono_of_inj φ.injective with h | h
    · exact h
    · exfalso
      have h1 : φ (0 + 2 * Real.pi) < φ 0 := h (by linarith [Real.pi_pos])
      rw [hper] at h1
      linarith [Real.pi_pos]
  exact lt_of_le_of_ne hmono.monotone.deriv_nonneg hne.symm

/-- A diffeomorphism of the interval `[0, 1]` that fixes `0` fixes `1`. -/
theorem diffeomorph_Icc_apply_one {φ : Set.Icc (0 : ℝ) 1 ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ Set.Icc (0 : ℝ) 1}
    (h0 : φ (0 : unitInterval) = (0 : unitInterval)) :
    φ (1 : unitInterval) = (1 : unitInterval) := by
  have hb : φ '' (𝓡∂ 1).boundary (Set.Icc (0 : ℝ) 1) = (𝓡∂ 1).boundary (Set.Icc (0 : ℝ) 1) :=
    φ.image_boundary (by simp)
  rw [boundary_Icc] at hb
  have h1 : φ (1 : unitInterval) ∈ ({⊥, ⊤} : Set (Set.Icc (0 : ℝ) 1)) := by
    rw [← hb]
    exact ⟨1, Or.inr rfl, rfl⟩
  rcases h1 with h1 | h1
  · exfalso
    have h : (1 : unitInterval) = 0 := φ.injective (h1.trans h0.symm)
    simpa using congrArg Subtype.val h
  · exact h1

end Clasper
