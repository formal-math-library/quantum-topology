/-
Lemmas only: the turns of functions without zeros along the boundary of a surface.
-/
import Canon.Lemmas.BareCurves.HolomorphicFunctions
import Canon.Lemmas.BareCurves.LoopStokes

/-!
# Turns along the boundary

Let `f` be a complex function without zeros on a compact Riemann surface with boundary.  Its angular
form `dθ` is closed, so the turns of `f` along the boundary loops have the sum zero; and the
derivative of `log |f| dθ` is the area in logarithmic coordinates.

## Main results

* `BareCurves.exists_angularForm`: the two forms.
* `BareCurves.sum_turn_eq_zero`: the turns along the boundary have the sum zero.
-/

open Complex Manifold Set SkeinCount
open FurtherProofs.OoguriVafa
open SkeinsOnBranes (IsBoundaryLoops)
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- The angular form `dθ` of a function `f` without zeros is closed, and the derivative of
`log |f| dθ` is the area in logarithmic coordinates. -/
theorem exists_angularForm {f : S → ℂ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f) (h0 : ∀ p, f p ≠ 0) :
    ∃ a : (p : S) → TangentSpace (𝓡∂ 2) p [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm (𝓡∂ 2) a ∧
      IsSmoothForm (𝓡∂ 2) (fun p => Real.log ‖f p‖ • a p) ∧
      (∀ p j, a p ![EuclideanSpace.single j (1 : ℝ)] = (partialDeriv f j p / f p).im) ∧
      (∀ p, density (Manifold.extDeriv (𝓡∂ 2) a) p = 0) ∧ ∀ p,
        density (Manifold.extDeriv (𝓡∂ 2) fun p => Real.log ‖f p‖ • a p) p =
          (conj (partialDeriv f 1 p) * partialDeriv f 0 p).im / ‖f p‖ ^ 2 := by
  have hd (p) : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) f p := hf.mdifferentiableAt (by simp)
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ imCLM).comp (ContinuousLinearMap.mul ℝ ℂ)
  have hL (z w : ℂ) : L z w = (z * w).im := rfl
  have hi (p : S) : HasFDerivAt (fun z : ℂ => L z⁻¹) _ (f p) :=
    L.hasFDerivAt.comp (f p) ((hasDerivAt_inv (h0 p)).hasFDerivAt.restrictScalars ℝ)
  obtain ⟨a, ha, hav, had⟩ := exists_oneForm hf (κ := fun p => L (f p)⁻¹) fun p =>
    (L.contDiff.contDiffAt.comp (f p)
      ((contDiffAt_inv ℂ (h0 p)).restrict_scalars ℝ)).contMDiffAt.comp p (hf p)
  have hκ (p j w) : partialDeriv (fun p => L (f p)⁻¹) j p w =
      -(partialDeriv f j p * w / f p ^ 2).im := by
    rw [partialDeriv_comp_fderiv (hi p).differentiableAt (hd p), (hi p).fderiv]
    refine (hL _ w).trans ?_
    rw [← neg_im]
    congr 1
    simp [div_eq_mul_inv]
    ring
  have hav' (p j) : a p ![EuclideanSpace.single j (1 : ℝ)] = (partialDeriv f j p / f p).im := by
    rw [hav, hL, div_eq_inv_mul]
  have had' (p) : density (Manifold.extDeriv (𝓡∂ 2) a) p = 0 := by
    rw [had, hκ, hκ, mul_comm (partialDeriv f 1 p), sub_self]
  have hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun p => Real.log ‖f p‖ := fun p =>
    ((contDiffAt_norm ℝ (h0 p)).log (norm_ne_zero_iff.2 (h0 p))).contMDiffAt.comp p (hf p)
  have hl (p j) : partialDeriv (fun p => Real.log ‖f p‖) j p = (partialDeriv f j p / f p).re := by
    have h1 := ((hasStrictFDerivAt_norm_sq (f p)).hasFDerivAt.log
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 p)))).const_mul (1 / 2 : ℝ)
    have h2 : (fun z : ℂ => Real.log ‖z‖) = fun z => 1 / 2 * Real.log (‖z‖ ^ 2) :=
      funext fun z => by rw [Real.log_pow]; push_cast; ring
    rw [← h2] at h1
    rw [partialDeriv_comp_fderiv h1.differentiableAt (hd p), h1.fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, Complex.inner, div_re,
      normSq_eq_norm_sq]
    simp
    ring
  refine ⟨a, ha, ha.fun_smul hg, hav', had', fun p => ?_⟩
  rw [density_extDeriv_smul hg ha, had', mul_zero, add_zero, hl, hl, hav', hav']
  have h1 := normSq_pos.2 (h0 p)
  simp only [div_re, div_im, mul_im, conj_re, conj_im, ← normSq_eq_norm_sq]
  field_simp
  rw [normSq_apply]
  ring

variable [CompactSpace S] {n : ℕ} {γ : Fin n → ℝ → S}

omit [BorderedRiemannSurface S] [CompactSpace S] in
/-- The velocity of a map along a boundary loop. -/
theorem deriv_comp_loop_eq_smul {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hγ : IsBoundaryLoops γ) {f : S → V} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ f) (k : Fin n) (t : ℝ) :
    deriv (fun t => f (γ k t)) t =
      BorderedRiemannSurface.boundarySpeed (γ k) univ t • partialDeriv f 1 (γ k t) := by
  have h1 := (hγ.1 k).1.mdifferentiableAt (x := t) (by simp)
  have h2 := mfderiv_comp t (hf.mdifferentiableAt (x := γ k t) (by simp)) h1
  rw [mfderiv_eq_fderiv] at h2
  rw [← fderiv_apply_one_eq_deriv]
  exact (congrArg (fun T => T (1 : ℝ)) h2).trans ((congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, V) f (γ k t))
    (mfderiv_eq_boundarySpeed_smul h1 ((hγ.1 k).2 t).2.1)).trans (map_smul _ _ _))

omit [BorderedRiemannSurface S] [CompactSpace S] in
/-- The velocity of a function along a boundary loop. -/
theorem deriv_comp_loop (hγ : IsBoundaryLoops γ) {f : S → ℂ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f)
    (k : Fin n) (t : ℝ) : deriv (fun t => f (γ k t)) t =
      BorderedRiemannSurface.boundarySpeed (γ k) univ t * partialDeriv f 1 (γ k t) :=
  (deriv_comp_loop_eq_smul hγ hf k t).trans (real_smul ..)

/-- Two-forms with the same value on the frame have the same integral. -/
theorem integral_congr_density {α β : (p : S) → TangentSpace (𝓡∂ 2) p [⋀^Fin 2]→L[ℝ] ℝ}
    (hα : ContinuousInCharts (𝓡∂ 2) α) (hβ : ContinuousInCharts (𝓡∂ 2) β)
    (h : ∀ p, density α p = density β p) :
    integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S) α =
      integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S) β :=
  (integral_le_integral hα hβ fun p => (h p).le).antisymm
    (integral_le_integral hβ hα fun p => (h p).ge)

/-- **The turns of a function without zeros** along the boundary of a surface have the sum zero. -/
theorem sum_turn_eq_zero (hγ : IsBoundaryLoops γ) {f : S → ℂ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f)
    (h0 : ∀ p, f p ≠ 0) :
    ∑ k, ∫ t in (0 : ℝ)..1, (deriv (fun t => f (γ k t)) t / f (γ k t)).im = 0 := by
  obtain ⟨a, ha, -, hav, had, -⟩ := exists_angularForm hf h0
  have hc := ha.extDeriv.continuousInCharts
  have h1 := integral_congr_density (β := fun p => (0 : ℝ) • Manifold.extDeriv (𝓡∂ 2) a p)
    hc (fun x v => (hc x v).const_smul (0 : ℝ)) fun p => (had p).trans (zero_mul _).symm
  rw [integral_const_smul, zero_mul, integral_extDeriv_eq_sum hγ ha] at h1
  refine Eq.trans ?_ h1
  simp only [deriv_comp_loop hγ hf, hav, mul_div_assoc, im_ofReal_mul]

end BareCurves
