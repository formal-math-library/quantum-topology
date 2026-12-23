/-
The norm of smooth loops in the plane.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Loops
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Decay
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The norm of loops

The norm of a loop is the square mean over a period.  It is at most the supremum, and with the norm
of the derivative it bounds the supremum.  Products with smooth loops of endomorphisms are bounded.

## Main definitions

* `EmbeddedContact.Ends.loopDeriv`: the derivative of loops.
* `EmbeddedContact.Ends.loopProd`: the product with a smooth loop of endomorphisms.

## Main results

* `EmbeddedContact.Ends.norm_le_of_forall_le`, `norm_apply_le`: norm and supremum.
* `EmbeddedContact.Ends.exists_norm_loopProd_le`: products are bounded.
-/

open Complex MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Ends

theorem inner_eq_integral (f g : loops) :
    ⟪f, g⟫ = ∫ t in (0 : ℝ)..1, ⟪(f : ℝ → ℂ) t, (g : ℝ → ℂ) t⟫ := rfl

theorem norm_sq_eq_integral (f : loops) : ‖f‖ ^ 2 = ∫ t in (0 : ℝ)..1, ‖(f : ℝ → ℂ) t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral]
  exact intervalIntegral.integral_congr fun t _ => real_inner_self_eq_norm_sq _

/-- The norm of a loop is at most its supremum. -/
theorem norm_le_of_forall_le {f : loops} {C : ℝ} (h : ∀ t, ‖(f : ℝ → ℂ) t‖ ≤ C) : ‖f‖ ≤ C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (h 0)
  refine le_of_sq_le_sq ?_ hC
  rw [norm_sq_eq_integral]
  refine (intervalIntegral.integral_mono_on zero_le_one
    (((contDiff_loop f).continuous.norm.pow 2).intervalIntegrable 0 1) intervalIntegrable_const
    fun t _ => pow_le_pow_left₀ (norm_nonneg _) (h t) 2).trans_eq ?_
  simp

/-- A pointwise bound for the norms gives one for the loops. -/
theorem norm_le_mul_norm {f g : loops} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t, ‖(f : ℝ → ℂ) t‖ ≤ C * ‖(g : ℝ → ℂ) t‖) : ‖f‖ ≤ C * ‖g‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_sq_eq_integral, norm_sq_eq_integral g, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    (((contDiff_loop f).continuous.norm.pow 2).intervalIntegrable 0 1)
    ((((contDiff_loop g).continuous.norm.pow 2).const_mul _).intervalIntegrable 0 1) fun t _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h t) 2

/-- The derivative of loops. -/
def loopDeriv : Module.End ℝ loops where
  toFun f := ⟨deriv (f : ℝ → ℂ), deriv_mem_loops f⟩
  map_add' f g := Subtype.ext <| funext fun t =>
    deriv_add (differentiable_loop f t) (differentiable_loop g t)
  map_smul' c f := Subtype.ext <| funext fun t => deriv_const_smul c (differentiable_loop f t)

theorem hasDerivAt_loop (f : loops) (t : ℝ) :
    HasDerivAt (f : ℝ → ℂ) ((loopDeriv f : ℝ → ℂ) t) t := (differentiable_loop f t).hasDerivAt

/-- The supremum of a loop is bounded by its norm and that of its derivative. -/
theorem norm_apply_sq_le (f : loops) (t : ℝ) :
    ‖(f : ℝ → ℂ) t‖ ^ 2 ≤ 2 * ‖f‖ ^ 2 + 2 * ‖loopDeriv f‖ ^ 2 := by
  obtain ⟨s, hs, hst⟩ := (periodic_loop f).exists_mem_Ico₀ one_pos t
  have h := KapustinWitten.KnotEstimate.sobolev_interval zero_lt_one
    (fun x _ => hasDerivAt_loop f x) (contDiff_loop (loopDeriv f)).continuous.continuousOn
    (Ico_subset_Icc_self hs)
  rw [sub_zero, div_one, mul_one, ← norm_sq_eq_integral, ← norm_sq_eq_integral] at h
  rwa [hst]

theorem norm_apply_le (f : loops) (t : ℝ) :
    ‖(f : ℝ → ℂ) t‖ ≤ 2 * ‖f‖ + 2 * ‖loopDeriv f‖ := by
  refine le_of_sq_le_sq ((norm_apply_sq_le f t).trans ?_) (by positivity)
  nlinarith [norm_nonneg f, norm_nonneg (loopDeriv f)]

/-- The product with a smooth loop of endomorphisms. -/
def loopProd {A : ℝ → ℂ →L[ℝ] ℂ} (hA : ContDiff ℝ ∞ A) (hp : Function.Periodic A 1) :
    Module.End ℝ loops where
  toFun f := ⟨fun t => A t ((f : ℝ → ℂ) t), hA.clm_apply (contDiff_loop f), fun t => by
    dsimp only
    rw [hp t, periodic_loop f t]⟩
  map_add' f g := Subtype.ext <| funext fun t => map_add (A t) _ _
  map_smul' c f := Subtype.ext <| funext fun t => map_smul (A t) c _

theorem norm_loopProd_le {A : ℝ → ℂ →L[ℝ] ℂ} (hA : ContDiff ℝ ∞ A)
    (hp : Function.Periodic A 1) {C : ℝ} (hC : ∀ t, ‖A t‖ ≤ C) (f : loops) :
    ‖loopProd hA hp f‖ ≤ C * ‖f‖ :=
  norm_le_mul_norm ((norm_nonneg _).trans (hC 0)) fun t =>
    ((A t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _))

theorem exists_norm_le_of_periodic {E : Type*} [SeminormedAddCommGroup E] {A : ℝ → E}
    (hA : Continuous A) (hp : Function.Periodic A 1) : ∃ C, ∀ t, ‖A t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hA.continuousOn
  refine ⟨C, fun t => ?_⟩
  obtain ⟨s, hs, hst⟩ := hp.exists_mem_Ico₀ one_pos t
  rw [hst]
  exact hC s (Ico_subset_Icc_self hs)

/-- The product with a smooth loop of endomorphisms is bounded. -/
theorem exists_norm_loopProd_le {A : ℝ → ℂ →L[ℝ] ℂ} (hA : ContDiff ℝ ∞ A)
    (hp : Function.Periodic A 1) : ∃ C, 0 ≤ C ∧ ∀ f, ‖loopProd hA hp f‖ ≤ C * ‖f‖ := by
  obtain ⟨C, hC⟩ := exists_norm_le_of_periodic hA.continuous hp
  exact ⟨C, (norm_nonneg _).trans (hC 0), norm_loopProd_le hA hp hC⟩

/-- Integration by parts. -/
theorem inner_loopDeriv (f g : loops) : ⟪loopDeriv f, g⟫ = -⟪f, loopDeriv g⟫ := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => ⟪(f : ℝ → ℂ) t, (g : ℝ → ℂ) t⟫)
      (⟪(f : ℝ → ℂ) t, (loopDeriv g : ℝ → ℂ) t⟫ + ⟪(loopDeriv f : ℝ → ℂ) t, (g : ℝ → ℂ) t⟫) t :=
    fun t _ => (hasDerivAt_loop f t).inner ℝ (hasDerivAt_loop g t)
  have h1 := intervalIntegrable_inner f (loopDeriv g) 0 1
  have h2 := intervalIntegrable_inner (loopDeriv f) g 0 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h1.add h2)
  rw [intervalIntegral.integral_add h1 h2, ← inner_eq_integral, ← inner_eq_integral,
    ← zero_add (1 : ℝ), periodic_loop f, periodic_loop g, sub_self] at h
  linarith

/-- The equation `y' = c y + h` has a periodic solution. -/
theorem exists_loopDeriv_eq {c : ℝ} (hc : c ≠ 0) (h : loops) :
    ∃ y : loops, loopDeriv y = c • y + h := by
  set F : ℝ → ℂ := fun t => ∫ s in (0 : ℝ)..t, Real.exp (-c * s) • (h : ℝ → ℂ) s with hF
  have hg : ContDiff ℝ ∞ fun s => Real.exp (-c * s) • (h : ℝ → ℂ) s :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).smul (contDiff_loop h)
  have hFd : ∀ t, HasDerivAt F (Real.exp (-c * t) • (h : ℝ → ℂ) t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
      (hg.continuous.stronglyMeasurableAtFilter _ _) hg.continuous.continuousAt
  have hFs : ContDiff ℝ ∞ F := contDiff_infty_iff_deriv.2
    ⟨fun t => (hFd t).differentiableAt, by rwa [funext fun t => (hFd t).deriv]⟩
  have hi : ∀ a b, IntervalIntegrable (fun s => Real.exp (-c * s) • (h : ℝ → ℂ) s) volume a b :=
    fun a b => hg.continuous.intervalIntegrable a b
  have he : Real.exp (-c) - 1 ≠ 0 := by
    rw [sub_ne_zero, Ne, Real.exp_eq_one_iff, neg_eq_zero]
    exact hc
  have hper : ∀ t, F (t + 1 + 1) - F (t + 1) = Real.exp (-c) • (F (t + 1) - F t) := by
    intro t
    simp only [hF]
    rw [intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _),
      intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _),
      ← intervalIntegral.integral_comp_add_right, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [periodic_loop h, smul_smul, ← Real.exp_add]
    ring_nf
  have hE : ContDiff ℝ ∞ fun t : ℝ => Real.exp (c * t) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hD : ContDiff ℝ ∞ fun t => F (t + 1) - F t :=
    (hFs.comp (contDiff_id.add contDiff_const)).sub hFs
  refine ⟨⟨fun t => (Real.exp (-c) - 1)⁻¹ • Real.exp (c * t) • (F (t + 1) - F t),
    (hE.smul hD).const_smul _, fun t => ?_⟩, Subtype.ext <| funext fun t => ?_⟩
  · dsimp only
    rw [hper, smul_smul (Real.exp _) (Real.exp _), ← Real.exp_add]
    ring_nf
  · have h1 : HasDerivAt (fun t => F (t + 1) - F t)
        (Real.exp (-c * (t + 1)) • (h : ℝ → ℂ) (t + 1) - Real.exp (-c * t) • (h : ℝ → ℂ) t) t :=
      ((hFd (t + 1)).comp_add_const t 1).sub (hFd t)
    have h2 : HasDerivAt (fun t => Real.exp (c * t)) (Real.exp (c * t) * c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).exp
    refine ((h2.smul h1).const_smul (Real.exp (-c) - 1)⁻¹).deriv.trans ?_
    have e1 : Real.exp (c * t) * Real.exp (-c * (t + 1)) = Real.exp (-c) := by
      rw [← Real.exp_add]
      ring_nf
    have e2 : Real.exp (c * t) * Real.exp (-c * t) = 1 := by
      rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
    have e3 : Real.exp (c * t) • (Real.exp (-c * (t + 1)) • (h : ℝ → ℂ) t -
        Real.exp (-c * t) • (h : ℝ → ℂ) t) = (Real.exp (-c) - 1) • (h : ℝ → ℂ) t := by
      rw [smul_sub, smul_smul, smul_smul, e1, e2, sub_smul]
    rw [periodic_loop h, e3, smul_add, inv_smul_smul₀ he, add_comm]
    refine congrArg (· + (h : ℝ → ℂ) t) ?_
    simp only [smul_smul, Submodule.coe_smul, Pi.smul_apply]
    ring_nf

end EmbeddedContact.Ends
