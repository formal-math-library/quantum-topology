/-
Paths in the sheet of a determination.
-/
import Canon.ColoredJones.NonperturbativeRecursion
import Canon.Lemmas.TopologicalRecursion.BranchPrimitive.Integrable

/-!
# Paths in the sheet of a determination

On the sheet of a determination a branch of `log m` is one to one.  So `u` takes no value twice
along an embedded path in the sheet, and the integrand `B - du du' / (u - u') ^ 2` of
`TopologicalRecursion.inversePrimeForm` has no pole off the diagonal.

## Main result

* `ColoredJones.Determination.integral_du_ne_zero`: `u` takes no value twice.
-/

noncomputable section

open Filter Set TopologicalRecursion Supplements.RamifiedRoot
open FurtherTheory.RiemannRelations StableMappingClass.Moduli
open scoped Topology Manifold ContDiff

namespace ColoredJones

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {x ℓ : X → ℂ}
  {γ : ℝ → X}

/-- The form `dlog x` along a path near a time at which `log x` is a coordinate. -/
private theorem contDiffAt_comp (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) {t : ℝ}
    (ht : γ t ∈ logRegularSet x) : ContDiffAt ℝ 1 (x ∘ γ) t ∧
      formAlong (dlog x) γ t = deriv (x ∘ γ) t / x (γ t) := by
  have h1 : ContDiffAt ℝ 1 (fun s => chartAt ℂ (γ t) (γ s)) t := contDiffAt_chart hγ t
  have h2 : (x ∘ (chartAt ℂ (γ t)).symm) ∘ (fun s => chartAt ℂ (γ t) (γ s)) =ᶠ[𝓝 t] x ∘ γ := by
    filter_upwards [eventually_chart hγ t] with s hs
    exact congrArg x ((chartAt ℂ (γ t)).left_inv hs.1)
  have h3 : ContDiffAt ℝ 1 (x ∘ (chartAt ℂ (γ t)).symm) (chartAt ℂ (γ t) (γ t)) :=
    (ht.1.contDiffAt (n := 1)).restrict_scalars ℝ
  refine ⟨(h3.comp t h1).congr_of_eventuallyEq h2.symm, ?_⟩
  have h4 := (HasDerivAt.scomp (g₁ := x ∘ (chartAt ℂ (γ t)).symm) t
    ht.1.differentiableAt.hasDerivAt (h1.differentiableAt one_ne_zero).hasDerivAt)
  have h5 := (h4.congr_of_eventuallyEq h2.symm).deriv
  have h6 : x ((chartAt ℂ (γ t)).symm (chartAt ℂ (γ t) (γ t))) = x (γ t) :=
    congrArg x ((chartAt ℂ (γ t)).left_inv (mem_chart_source ℂ (γ t)))
  rw [h5, smul_eq_mul, ← h6]
  exact (mul_comm _ _).trans (mul_div_assoc _ _ _).symm

variable [CompactSpace X] [ConnectedSpace X] {g : ℕ} {A B : Fin g → ℝ → X}

/-- **The function `u` takes no value twice** along an embedded path that lies in the sheet of a
determination except for its beginning, and none along its image under the involution.  So no
denominator in the integrals of `TopologicalRecursion.inversePrimeForm` vanishes off the diagonal. -/
theorem Determination.integral_du_ne_zero (S : EynardOrantin.SpectralCurve x ℓ A B)
    (D : Determination x ℓ) {σ : X → X} (hσ : IsInversion x ℓ σ)
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hi : InjOn γ (Icc 0 1))
    (hD : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ∈ D.sheet) {s t : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Ioc (0 : ℝ) 1) (hst : s ≠ t) :
    (∫ r in t..s, formAlong S.du γ r) ≠ 0 ∧ (∫ r in t..s, formAlong S.du (σ ∘ γ) r) ≠ 0 := by
  obtain ⟨L, hL, hLi, hLx⟩ := D.exists_log
  have hsub : uIcc t s ⊆ Ioc (0 : ℝ) 1 := ordConnected_Ioc.uIcc_subset ht hs
  have hdu (r : ℝ) : formAlong S.du γ r = formAlong (dlog x) γ r / 2 := by
    change dlog x (γ r) / ((2 : ℕ) : ℂ) * _ = dlog x (γ r) * _ / 2
    push_cast
    ring
  have hnear {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) : ∀ᶠ q in 𝓝 r, γ q ∈ D.sheet :=
    hγ.continuous.continuousAt.eventually_mem (D.isOpen_sheet.mem_nhds (hD r hr))
  have hderiv (r : ℝ) (hr : r ∈ uIcc t s) : HasDerivAt (fun q => L (γ q) / 2)
      (formAlong S.du γ r) r := by
    have hr := hsub hr
    obtain ⟨h1, h2⟩ := contDiffAt_comp hγ (D.sheet_regular (hD r hr))
    have h0 : x (γ r) ≠ 0 := (D.sheet_regular (hD r hr)).2.1
    have h3 : ContinuousAt (fun q => L (γ q)) r :=
      ContinuousAt.comp (g := L) (hL.continuousAt (D.isOpen_sheet.mem_nhds (hD r hr)))
        hγ.continuous.continuousAt
    have h4 : (fun q => L (γ q)) =ᶠ[𝓝 r] fun q =>
        L (γ r) + Complex.log ((x ∘ γ) q / x (γ r)) := by
      filter_upwards [hnear hr, Metric.continuousAt_iff'.1 h3 Real.pi Real.pi_pos] with q hq hq'
      rw [dist_eq_norm] at hq'
      have h5 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hq')
      rw [Function.comp_apply, ← hLx _ hq, ← hLx _ (hD r hr), ← Complex.exp_sub,
        Complex.log_exp h5.1 h5.2.le, add_sub_cancel]
    have h5 : HasDerivAt (fun q => (x ∘ γ) q / x (γ r)) (deriv (x ∘ γ) r / x (γ r)) r :=
      (h1.differentiableAt one_ne_zero).hasDerivAt.div_const _
    have h6 : (x ∘ γ) r / x (γ r) = 1 := div_self h0
    have h7 := ((h5.clog_real (by rw [h6]; exact Complex.one_mem_slitPlane)).const_add
      (L (γ r))).congr_of_eventuallyEq h4
    rw [h6, div_one, ← h2] at h7
    rw [hdu]
    exact h7.div_const 2
  have hcont : ContinuousOn (formAlong S.du γ) (uIcc t s) := fun r hr => by
    have hr := hsub hr
    obtain ⟨h1, -⟩ := contDiffAt_comp hγ (D.sheet_regular (hD r hr))
    have h2 : ContinuousAt (deriv (x ∘ γ)) r :=
      ((h1.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
        (continuousAt_const (y := (1 : ℝ)))).congr (.of_forall fun _ => fderiv_apply_one_eq_deriv)
    refine (((h2.div h1.continuousAt (D.sheet_regular (hD r hr)).2.1).div_const 2).congr
      ?_).continuousWithinAt
    filter_upwards [hnear hr] with q hq
    rw [hdu, (contDiffAt_comp hγ (D.sheet_regular hq)).2]
    rfl
  have h : (∫ r in t..s, formAlong S.du γ r) ≠ 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    intro h
    have h1 : L (γ s) = L (γ t) := by linear_combination 2 * h
    exact hst (hi (Ioc_subset_Icc_self hs) (Ioc_subset_Icc_self ht) (hLi (hD s hs) (hD t ht) h1))
  refine ⟨h, ?_⟩
  simp only [formAlong_du_comp (S := S) hσ hγ, Pi.neg_apply]
  rw [intervalIntegral.integral_neg]
  exact neg_ne_zero.2 h

end ColoredJones

end
