/-
A push of the punctured plane away from the closed disc in the hole of a leaf.
-/
import Canon.Lemmas.Manifold.RadialPush
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Determinant

/-!
# The push off the hole of a leaf

A positive embedding of the punctured plane into the outside of the closed disc of radius `2/5`
which keeps the open unit disc and is the identity outside the disc of radius `9/10`.

## Main results

* `FiniteTypeFoundations.Slots.exists_leafPush`: the embedding.
* `FiniteTypeFoundations.Slots.exists_axisPushes`: the same off several points near the centre.
-/

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace FiniteTypeFoundations.Slots

/-- The determinant of a multiple of the identity of the plane plus a symmetric rank one map. -/
theorem det_smul_id_add_inner_smul (a b : ℝ) (ζ : ℂ) :
    LinearMap.det (a • LinearMap.id + b • (innerₛₗ ℝ ζ).smulRight ζ : ℂ →ₗ[ℝ] ℂ) =
      a ^ 2 + a * b * ‖ζ‖ ^ 2 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.sq_norm, Complex.normSq_apply, Complex.inner]
  ring

/-- **The push off the hole of a leaf.**  There is a positive embedding of the punctured plane
outside the closed disc of radius `2/5` which keeps the open unit disc and is the identity
outside the open disc of radius `9/10`. -/
theorem exists_leafPush :
    ∃ r : ℂ → ℂ, ContDiffOn ℝ ∞ r {0}ᶜ ∧ InjOn r {0}ᶜ ∧
      (∀ ζ ≠ 0, 0 < (fderiv ℝ r ζ).det) ∧ (∀ ζ, 9 / 10 ≤ ‖ζ‖ → r ζ = ζ) ∧
      (∀ ζ ≠ 0, 2 / 5 < ‖r ζ‖) ∧ ∀ ζ, ‖ζ‖ < 1 → ‖r ζ‖ < 1 := by
  obtain ⟨μ, hμ, hμ', -, hμ1, hμa⟩ := Manifold.exists_pushProfile (x₀ := 0) (x₁ := 1 / 10)
    (a := 6 / 10) (x₂ := 95 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
  let g : ℝ → ℝ := fun s => μ (1 / 10 + s) - 1 / 10
  have hg : ContDiff ℝ ∞ g := (hμ.comp (contDiff_const.add contDiff_id)).sub contDiff_const
  have hgd : ∀ s, HasDerivAt g (deriv μ (1 / 10 + s)) s := fun s =>
    ((hμ.differentiable (by simp) _).hasDerivAt.comp_const_add (1 / 10) s).sub_const _
  have hmono : StrictMono g := strictMono_of_hasDerivAt_pos hgd fun s => hμ' _
  have hg0 : ∀ s, 0 < s → 2 / 5 < g s := fun s hs => by
    refine lt_of_le_of_lt ?_ (hmono hs)
    have := hμa (1 / 10) le_rfl
    simp only [g, add_zero]
    linarith
  have hgid : ∀ s, 85 / 100 ≤ s → g s = s := fun s hs => by
    show μ (1 / 10 + s) - 1 / 10 = s
    rw [hμ1 _ (by linarith), add_sub_cancel_left]
  let r : ℂ → ℂ := fun ζ => (g ‖ζ‖ / ‖ζ‖) • ζ
  have hr : ∀ ζ, 9 / 10 ≤ ‖ζ‖ → r ζ = ζ := fun ζ h => by
    show (g ‖ζ‖ / ‖ζ‖) • ζ = ζ
    rw [hgid ‖ζ‖ (by linarith), div_self (by linarith : ‖ζ‖ ≠ 0), one_smul]
  have hnorm : ∀ ζ : ℂ, ζ ≠ 0 → ‖r ζ‖ = g ‖ζ‖ := fun ζ hζ => by
    have hp : 0 < g ‖ζ‖ := lt_trans (by norm_num) (hg0 _ (norm_pos_iff.2 hζ))
    simp only [r, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (div_pos hp (norm_pos_iff.2 hζ)), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hζ)]
  refine ⟨r, ?_, ?_, fun ζ hζ => ?_, hr, fun ζ hζ => hnorm ζ hζ ▸ hg0 _ (norm_pos_iff.2 hζ),
    fun ζ h => ?_⟩
  · intro ζ hζ
    have hn : ContDiffAt ℝ ∞ (fun ζ : ℂ => ‖ζ‖) ζ := contDiffAt_norm ℝ hζ
    exact ((((hg.contDiffAt).comp ζ hn).div hn (norm_ne_zero_iff.2 hζ)).smul
      contDiffAt_id).contDiffWithinAt
  · intro ζ hζ ζ' hζ' e
    have hn : ‖ζ‖ = ‖ζ'‖ := hmono.injective (by rw [← hnorm ζ hζ, ← hnorm ζ' hζ', e])
    have e' : (g ‖ζ‖ / ‖ζ‖) • ζ = (g ‖ζ‖ / ‖ζ‖) • ζ' := by
      simpa only [r, ← hn] using e
    exact smul_right_injective ℂ (div_pos (lt_trans (by norm_num) (hg0 _ (norm_pos_iff.2 hζ)))
      (norm_pos_iff.2 hζ)).ne' e'
  · let m : ℝ → ℝ := fun s => g (√s) / √s
    have hz : 0 < ‖ζ‖ := norm_pos_iff.2 hζ
    have hp : 0 < g ‖ζ‖ := lt_trans (by norm_num) (hg0 _ hz)
    set s := ‖ζ‖ ^ 2
    have hs : 0 < s := by positivity
    have hq : √s = ‖ζ‖ := Real.sqrt_sq (norm_nonneg ζ)
    let m' : ℝ := (deriv μ (1 / 10 + √s) * (1 / (2 * √s)) * √s - g √s * (1 / (2 * √s))) / √s ^ 2
    have hm : HasDerivAt m m' s :=
      ((hgd (√s)).comp s (Real.hasDerivAt_sqrt hs.ne')).div (Real.hasDerivAt_sqrt hs.ne')
        (Real.sqrt_pos.2 hs).ne'
    have hd : HasFDerivAt r
        (m s • ContinuousLinearMap.id ℝ ℂ + (m' • (2 • innerSL ℝ ζ)).smulRight ζ) ζ := by
      refine ((hm.comp_hasFDerivAt ζ (hasStrictFDerivAt_norm_sq ζ).hasFDerivAt).smul
        (hasFDerivAt_id ζ)).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      simp [m, r, Real.sqrt_sq (norm_nonneg z)]
    have e : ((m s • ContinuousLinearMap.id ℝ ℂ + (m' • (2 • innerSL ℝ ζ)).smulRight ζ :
        ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
        m s • LinearMap.id + (2 * m') • (innerₛₗ ℝ ζ).smulRight ζ := by
      ext v
      simp
      ring
    have hval : m s ^ 2 + m s * (2 * m') * ‖ζ‖ ^ 2 =
        g ‖ζ‖ * deriv μ (1 / 10 + ‖ζ‖) / ‖ζ‖ := by
      simp only [m, m', hq]
      field_simp
      ring
    rw [hd.fderiv, ContinuousLinearMap.det, e, det_smul_id_add_inner_smul, hval]
    exact div_pos (mul_pos hp (hμ' _)) hz
  · rcases eq_or_ne ζ 0 with rfl | hζ
    · simp [r]
    · rw [hnorm ζ hζ, ← hgid 1 (by norm_num)]
      exact hmono h

/-- **The pushes off several axes.**  There are distinct points in the hole of a leaf, as many as
wanted, with a push of the plane without each of them off the hole. -/
theorem exists_axisPushes (N : ℕ) :
    ∃ (z : Fin N → ℂ) (r : Fin N → ℂ → ℂ), Function.Injective z ∧ (∀ k, ‖z k‖ < 2 / 5) ∧
      ∀ k, ContDiffOn ℝ ∞ (r k) {z k}ᶜ ∧ InjOn (r k) {z k}ᶜ ∧
        (∀ ζ ≠ z k, 0 < (fderiv ℝ (r k) ζ).det) ∧ (∀ ζ, 9 / 10 ≤ ‖ζ‖ → r k ζ = ζ) ∧
        (∀ ζ ≠ z k, 2 / 5 < ‖r k ζ‖) ∧ ∀ ζ, ‖ζ‖ < 1 → ‖r k ζ‖ < 1 := by
  obtain ⟨r, hrd, hri, hrpos, hrid, hrlow, hr1⟩ := exists_leafPush
  let f : ContDiffBump (0 : ℂ) := ⟨1 / 10, 1 / 2, by norm_num, by norm_num⟩
  have hf : ContDiff ℝ ∞ (f : ℂ → ℝ) := f.contDiff
  obtain ⟨C, hC⟩ := (hf.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (f.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set ε : ℝ := min (1 / 10) (1 / (2 * (C + 1)))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hεC : C * ε < 1 := by
    have h1 : C * ε ≤ C * (1 / (2 * (C + 1))) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hC0
    have h2 : C * (1 / (2 * (C + 1))) < 1 := by
      rw [← div_eq_mul_one_div, div_lt_one (by positivity)]
      linarith
    linarith
  let z : Fin N → ℂ := fun k => ((ε * ((k : ℝ) / N) : ℝ) : ℂ)
  have hz : ∀ k, ‖z k‖ ≤ ε := fun k => by
    have hk : (k : ℝ) / N ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast k.isLt.le) (Nat.cast_nonneg N)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right hε.le hk
  let σ : Fin N → ℂ → ℂ := fun k ζ => ζ - f ζ • z k
  have hσ0 : ∀ k, σ k (z k) = 0 := fun k => by
    show z k - f (z k) • z k = 0
    rw [f.one_of_mem_closedBall (mem_closedBall_zero_iff.2
      ((hz k).trans (min_le_left _ _))), one_smul, sub_self]
  have hσd : ∀ k, ContDiff ℝ ∞ (σ k) := fun k => contDiff_id.sub (hf.smul contDiff_const)
  have hlip : ∀ x y, |f x - f y| ≤ C * ‖x - y‖ := fun x y =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun p _ => hf.differentiable (by simp) p) (fun p _ => hC p) (mem_univ y) (mem_univ x)
  have hσi : ∀ k, Function.Injective (σ k) := fun k x y e => by
    have e' : x - y = (f x - f y) • z k := by
      rw [sub_smul]
      linear_combination e
    have h1 : ‖x - y‖ ≤ C * ε * ‖x - y‖ := by
      conv_lhs => rw [e', norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul (hlip x y) (hz k) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
      ring
    refine sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _)))
    nlinarith [norm_nonneg (x - y)]
  have hσid : ∀ k ζ, 1 / 2 ≤ ‖ζ‖ → σ k ζ = ζ := fun k ζ h => by
    show ζ - f ζ • z k = ζ
    rw [f.zero_of_le_dist (show f.rOut ≤ dist ζ 0 by simpa [f] using h), zero_smul, sub_zero]
  have hσ1 : ∀ k ζ, ‖ζ‖ < 1 → ‖σ k ζ‖ < 1 := fun k ζ h => by
    rcases le_total (1 / 2) ‖ζ‖ with h' | h'
    · rwa [hσid k ζ h']
    · refine lt_of_le_of_lt (norm_sub_le _ _) ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg f.nonneg]
      have := mul_le_mul f.le_one (hz k) (norm_nonneg _) zero_le_one (a := f ζ)
      linarith [min_le_left (1 / 10 : ℝ) (1 / (2 * (C + 1)))]
  refine ⟨z, fun k => r ∘ σ k, fun i j e => ?_, fun k => ?_, fun k => ?_⟩
  · have h' := Complex.ofReal_injective e
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
    field_simp at h'
    exact Fin.ext (by exact_mod_cast h')
  · exact lt_of_le_of_lt ((hz k).trans (min_le_left _ _)) (by norm_num)
  have hne : ∀ ζ, ζ ≠ z k → σ k ζ ≠ 0 := fun ζ h e => h (hσi k (e.trans (hσ0 k).symm))
  refine ⟨hrd.comp (hσd k).contDiffOn fun ζ h => hne ζ h,
    fun x hx y hy e => hσi k (hri (hne x hx) (hne y hy) e), fun ζ h => ?_,
    fun ζ h => ?_, fun ζ h => hrlow _ (hne ζ h), fun ζ h => hr1 _ (hσ1 k ζ h)⟩
  · have hd : HasFDerivAt (σ k)
        (ContinuousLinearMap.id ℝ ℂ - (fderiv ℝ f ζ).smulRight (z k)) ζ :=
      (hasFDerivAt_id ζ).sub ((hf.differentiable (by simp) ζ).hasFDerivAt.smul_const (z k))
    have hrAt := ((hrd.contDiffAt (isOpen_compl_singleton.mem_nhds (hne ζ h))).differentiableAt
      (by simp)).hasFDerivAt
    rw [(hrAt.comp ζ hd).fderiv, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp]
    refine mul_pos (hrpos _ (hne ζ h)) ?_
    have e : LinearMap.det (ContinuousLinearMap.id ℝ ℂ - (fderiv ℝ f ζ).smulRight (z k) :
        ℂ →L[ℝ] ℂ).toLinearMap = 1 - fderiv ℝ f ζ (z k) := by
      rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      have hz' : fderiv ℝ f ζ (z k) = (z k).re * fderiv ℝ f ζ 1 + (z k).im * fderiv ℝ f ζ Complex.I := by
        conv_lhs => rw [show z k = (z k).re • (1 : ℂ) + (z k).im • Complex.I by
          simp [Complex.real_smul]]
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      simp [LinearMap.toMatrix_apply, hz']
      ring
    rw [e]
    have h1 := (fderiv ℝ f ζ).le_opNorm (z k)
    rw [Real.norm_eq_abs] at h1
    linarith [le_abs_self (fderiv ℝ f ζ (z k)),
      mul_le_mul (hC ζ) (hz k) (norm_nonneg _) hC0]
  · show r (σ k ζ) = ζ
    rw [hσid k ζ (by linarith), hrid ζ h]

end FiniteTypeFoundations.Slots

end
