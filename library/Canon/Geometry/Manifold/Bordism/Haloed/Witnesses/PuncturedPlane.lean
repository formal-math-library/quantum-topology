import Canon.Geometry.Manifold.Bordism.Haloed.Witnesses.Annulus
import Canon.Lemmas.Manifold.InclusionSite
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The cylinder `S¹ × ℝ` as the punctured plane
-/

open CategoryTheory Set Manifold Module TopologicalSpace SmoothManifoldCat CodimOneHaloedSanity
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas.HaloedAnnulus

/-- The complex numbers that are not zero, read in the plane. -/
def nonzero : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The punctured plane. -/
def puncturedPlane : ManifoldWithInclusions.{0} 2 :=
  .ofOpens ⟨EuclideanSpace ℝ (Fin 2)⟩ nonzero

/-- The complex numbers as the plane. -/
def complexCoord : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv

/-- The cylinder `S¹ × ℝ` in the complex numbers: the pair `(z, t)` is the point `e ^ t z`. -/
def unrollFun (p : Circle × ℝ) : ℂ := (Real.exp p.2 : ℂ) * (p.1 : ℂ)

/-- The absolute value of `e ^ t z`. -/
theorem norm_unrollFun (p : Circle × ℝ) : ‖unrollFun p‖ = Real.exp p.2 := by
  rw [unrollFun, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    Real.abs_exp]

/-- The points of the cylinder are not zero. -/
theorem unrollFun_ne_zero (p : Circle × ℝ) : unrollFun p ≠ 0 :=
  norm_ne_zero_iff.1 ((norm_unrollFun p).trans_ne (Real.exp_ne_zero _))

/-- The cylinder in the complex numbers is smooth. -/
theorem contMDiff_unrollFun : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ unrollFun := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hF : ContDiff ℝ ∞ fun q : ℂ × ℝ => (Real.exp q.2 : ℂ) * q.1 :=
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_snd)).mul contDiff_fst
  exact hF.contMDiff.comp ((contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space contMDiff_snd)

/-- A complex number that is not zero has a direction. -/
theorem norm_div_norm {w : ℂ} (hw : w ≠ 0) : w / ‖w‖ ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
    div_self (norm_ne_zero_iff.2 hw)]

/-- The points of the punctured plane are not zero. -/
theorem complexCoord_symm_ne_zero (w : nonzero) : complexCoord.symm w.1 ≠ 0 :=
  fun h => w.2 ((map_eq_zero_iff _ complexCoord.symm.injective).1 h)

/-- The cylinder `S¹ × ℝ` is the punctured plane: the pair `(z, t)` is the point `e ^ t z`. -/
def unroll : Diffeomorph cylCat.I (𝓡 2) cylCat.M puncturedPlane ∞ where
  toFun p := (⟨complexCoord (unrollFun p), fun h =>
    unrollFun_ne_zero p ((map_eq_zero_iff _ complexCoord.injective).1 h)⟩ : nonzero)
  invFun w := (⟨complexCoord.symm w.1 / ‖complexCoord.symm w.1‖,
    norm_div_norm (complexCoord_symm_ne_zero w)⟩, Real.log ‖complexCoord.symm w.1‖)
  left_inv p := by
    refine Prod.ext (Circle.ext ?_) ?_
    · change complexCoord.symm (complexCoord (unrollFun p)) /
        ‖complexCoord.symm (complexCoord (unrollFun p))‖ = _
      rw [ContinuousLinearEquiv.symm_apply_apply, norm_unrollFun, unrollFun,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _))]
    · change Real.log ‖complexCoord.symm (complexCoord (unrollFun p))‖ = _
      rw [ContinuousLinearEquiv.symm_apply_apply, norm_unrollFun, Real.log_exp]
  right_inv w := by
    refine Subtype.ext ?_
    have hw := complexCoord_symm_ne_zero w
    change complexCoord ((Real.exp (Real.log ‖complexCoord.symm w.1‖) : ℂ) *
      (complexCoord.symm w.1 / ‖complexCoord.symm w.1‖)) = w.1
    rw [Real.exp_log (norm_pos_iff.2 hw), mul_div_cancel₀ _
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)), ContinuousLinearEquiv.apply_symm_apply]
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff nonzero _).1
    (complexCoord.contDiff.contMDiff.comp contMDiff_unrollFun)
  contMDiff_invFun := by
    have : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
    have h₀ : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun w : nonzero => complexCoord.symm w.1 :=
      complexCoord.symm.contDiff.contMDiff.comp contMDiff_subtype_val
    have h₁ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun w : nonzero => ‖complexCoord.symm w.1‖ := fun w =>
      (contDiffAt_norm ℝ (complexCoord_symm_ne_zero w)).contMDiffAt.comp w (h₀ w)
    have h₂ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun w : nonzero => Real.log ‖complexCoord.symm w.1‖ :=
      fun w => (Real.contDiffAt_log.2 (norm_ne_zero_iff.2
        (complexCoord_symm_ne_zero w))).contMDiffAt.comp w (h₁ w)
    have h₃ : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun w : nonzero =>
        complexCoord.symm w.1 / ‖complexCoord.symm w.1‖ := fun w => by
      have hw := complexCoord_symm_ne_zero w
      have h : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖⁻¹ • z) (complexCoord.symm w.1) :=
        ((contDiffAt_norm ℝ hw).inv (norm_ne_zero_iff.2 hw)).smul contDiffAt_id
      refine (h.contMDiffAt.comp w (h₀ w)).congr_of_eventuallyEq (.of_forall fun v => ?_)
      change complexCoord.symm v.1 / ‖complexCoord.symm v.1‖ =
        ‖complexCoord.symm v.1‖⁻¹ • complexCoord.symm v.1
      rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
    exact (h₃.codRestrict_sphere fun w => norm_div_norm (complexCoord_symm_ne_zero w)).prodMk h₂

end AdditionalLemmas.HaloedAnnulus
