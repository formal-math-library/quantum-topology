/-
The mean of loops and the gap of the derivative.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LoopOperator

/-!
# The mean of loops

On loops the operator `-i d/dt` has the constant loops as its kernel.  With the mean added it is
symmetric and has a gap.

## Main definitions

* `EmbeddedContact.Ends.loopMean`: the mean of a loop.
* `EmbeddedContact.Ends.turnMean`: the operator `-i d/dt`, with the mean added.

## Main results

* `EmbeddedContact.Ends.norm_le_norm_turnMean`: **the gap**.
-/

open Complex MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace EmbeddedContact.Ends

/-- The mean of a loop. -/
def loopMean : Module.End ℝ loops where
  toFun f := ⟨fun _ => ∫ t in (0 : ℝ)..1, (f : ℝ → ℂ) t, contDiff_const, fun _ => rfl⟩
  map_add' f g := Subtype.ext <| funext fun _ => intervalIntegral.integral_add
    ((contDiff_loop f).continuous.intervalIntegrable 0 1)
    ((contDiff_loop g).continuous.intervalIntegrable 0 1)
  map_smul' c _ := Subtype.ext <| funext fun _ => intervalIntegral.integral_smul c _

theorem loopMean_apply (f : loops) (t : ℝ) :
    (loopMean f : ℝ → ℂ) t = ∫ s in (0 : ℝ)..1, (f : ℝ → ℂ) s := rfl

theorem inner_loopMean (f g : loops) : ⟪f, loopMean g⟫ = ⟪loopMean f, loopMean g⟫ := by
  have h (f : loops) (c : ℂ) : ∫ t in (0 : ℝ)..1, ⟪(f : ℝ → ℂ) t, c⟫ =
      ⟪∫ t in (0 : ℝ)..1, (f : ℝ → ℂ) t, c⟫ := by
    simp only [real_inner_comm c]
    exact (innerSL ℝ c).intervalIntegral_comp_comm
      ((contDiff_loop f).continuous.intervalIntegrable 0 1)
  rw [inner_eq_integral, inner_eq_integral]
  simp only [loopMean_apply]
  rw [h]
  simp

theorem isSymmetric_loopMean : loopMean.IsSymmetric := fun f g => by
  rw [inner_loopMean, real_inner_comm, inner_loopMean, real_inner_comm]

theorem norm_loopMean_le (f : loops) : ‖loopMean f‖ ≤ ‖f‖ := by
  have h := real_inner_le_norm f (loopMean f)
  rw [inner_loopMean, real_inner_self_eq_norm_sq] at h
  by_contra! hc
  nlinarith [norm_nonneg f]

theorem loopMean_loopMean (f : loops) : loopMean (loopMean f) = loopMean f :=
  Subtype.ext (funext fun t => by simp [loopMean_apply])

theorem loopMean_loopDeriv (f : loops) : loopMean (loopDeriv f) = 0 := by
  refine Subtype.ext (funext fun _ => ?_)
  rw [loopMean_apply, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_loop f t)
    ((contDiff_loop (loopDeriv f)).continuous.intervalIntegrable 0 1), ← zero_add (1 : ℝ),
    periodic_loop f, sub_self]
  rfl

/-- A loop is close to its mean if its derivative is small. -/
theorem norm_sub_loopMean_le (f : loops) : ‖f - loopMean f‖ ≤ ‖loopDeriv f‖ := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  have hc0 : 0 < c := (norm_nonneg _).trans_lt hc
  have h1 {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖(f : ℝ → ℂ) t - (f : ℝ → ℂ) s‖ ≤ c := by
    have h2 : ‖loopDeriv (c⁻¹ • f)‖ ^ 2 ≤ 1 := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
      exact pow_le_one₀ (by positivity) ((div_le_one hc0).2 hc.le)
    have h3 := norm_sub_le_sqrt h2 hs ht
    have h4 : ((c⁻¹ • f : loops) : ℝ → ℂ) t - ((c⁻¹ • f : loops) : ℝ → ℂ) s =
        c⁻¹ • ((f : ℝ → ℂ) t - (f : ℝ → ℂ) s) := (smul_sub c⁻¹ (f.1 t) (f.1 s)).symm
    have h5 : √|t - s| ≤ 1 := Real.sqrt_le_one.2 (abs_le.2 ⟨by linarith [hs.2, ht.1],
      by linarith [hs.1, ht.2]⟩)
    rw [h4, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div, div_le_iff₀ hc0] at h3
    nlinarith
  refine norm_le_of_forall_le fun t => ?_
  obtain ⟨s, hs, hst⟩ := (periodic_loop (f - loopMean f)).exists_mem_Ico₀ one_pos t
  rw [hst]
  change ‖(f : ℝ → ℂ) s - ∫ x in (0 : ℝ)..1, (f : ℝ → ℂ) x‖ ≤ c
  have h2 : (f : ℝ → ℂ) s - ∫ x in (0 : ℝ)..1, (f : ℝ → ℂ) x =
      ∫ x in (0 : ℝ)..1, ((f : ℝ → ℂ) s - (f : ℝ → ℂ) x) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((contDiff_loop f).continuous.intervalIntegrable 0 1)]
    simp
  rw [h2]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => h1 ?_
    (Ico_subset_Icc_self hs)).trans (by simp)
  exact Ioc_subset_Icc_self (by simpa using hx)

/-- There is no term of order zero over a flat orbit. -/
theorem isSymmetricLoop_zero : IsSymmetricLoop fun _ => 0 := ⟨contDiff_const, fun _ => rfl, by simp⟩

/-- The operator `-i d/dt` with the mean added. -/
def turnMean : Module.End ℝ loops := loopOperator isSymmetricLoop_zero + loopMean

theorem isSymmetric_turnMean : turnMean.IsSymmetric :=
  (isSymmetric_loopOperator _).add isSymmetric_loopMean

/-- **The gap.** -/
theorem norm_le_norm_turnMean (f : loops) : 1 / 3 * ‖f‖ ≤ ‖turnMean f‖ := by
  have h0 : turnMean f = loopOperator isSymmetricLoop_zero f + loopMean f := rfl
  have h1 : loopMean (turnMean f) = loopMean f := by
    have h2 : loopProd isSymmetricLoop_zero.contDiff isSymmetricLoop_zero.periodic f = 0 := rfl
    rw [h0, loopOperator_eq, h2, ← loopDeriv_loopI, sub_zero, map_add, map_neg, loopMean_loopDeriv,
      loopMean_loopMean, neg_zero, zero_add]
  have h2 := norm_loopMean_le (turnMean f)
  have h3 := norm_sub_loopMean_le f
  have h4 : ‖loopDeriv f‖ ≤ ‖loopOperator isSymmetricLoop_zero f‖ + 0 * ‖f‖ :=
    norm_loopDeriv_le _ (norm_loopProd_le _ _ (by simp)) f
  have h5 : ‖loopOperator isSymmetricLoop_zero f‖ ≤ ‖turnMean f‖ + ‖loopMean f‖ := by
    rw [← add_sub_cancel_right (loopOperator isSymmetricLoop_zero f) (loopMean f), ← h0]
    exact norm_sub_le _ _
  have h6 := norm_le_norm_add_norm_sub' f (loopMean f)
  rw [h1] at h2
  linarith

end EmbeddedContact.Ends
