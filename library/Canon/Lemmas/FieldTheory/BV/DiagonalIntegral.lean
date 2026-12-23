/-
Integrals of derivatives of arrays over the diagonal.
-/
import Canon.Lemmas.FieldTheory.BV.GradedSymmetry
import Canon.Lemmas.FieldTheory.BV.SlotDerivative

/-!
# Integrals of derivatives over the diagonal

The integral over the diagonal of the derivatives of a test array in all places adds up to zero.

## Main results

* `BVTheory.sum_integral_slotDeriv`: integration by parts over the diagonal.
* `BVTheory.integral_slotDeriv_reindex`: the integrals for an array with permuted places.
-/

open scoped ContDiff
open MeasureTheory FurtherNotions.PolyDifferential FurtherNotions.ClassicalObservables

noncomputable section

namespace BVTheory

variable {n k : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {s : Kernel E k}

/-- Arrays with compact support are integrable over the diagonal. -/
theorem integrable_diagonal (h : Continuous s) (hc : HasCompactSupport s) (i : Fin k)
    (α : Fin k → Fin E.size) : Integrable fun x => s (fun _ => x) α :=
  ((continuous_apply α).comp (h.comp
    (continuous_pi fun _ => continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hc.isCompact.image (continuous_apply i)) fun x hx =>
        congrFun (image_eq_zero_of_notMem_tsupport (x := fun _ => x) fun hm => hx ⟨_, hm, rfl⟩) α)

/-- The derivatives of a test array in one place are integrable over the diagonal. -/
theorem integrable_slotDeriv (hs : IsTestKernel s) (i : Fin k) (v : EuclideanSpace ℝ (Fin n))
    (α : Fin k → Fin E.size) : Integrable fun x => slotDeriv i v s (fun _ => x) α :=
  integrable_diagonal (contDiff_slotDeriv i v (isSmoothKernel_iff_contDiff.1 hs.1)).continuous
    (hs.2.fderiv_apply ℝ _) i α

/-- **Integration by parts over the diagonal**: the integrals of the derivatives in all places add
up to zero. -/
theorem sum_integral_slotDeriv (hs : IsTestKernel s) (i₀ : Fin k) (v : EuclideanSpace ℝ (Fin n))
    (α : Fin k → Fin E.size) : ∑ i, ∫ x, slotDeriv i v s (fun _ => x) α = 0 := by
  have h := isSmoothKernel_iff_contDiff.1 hs.1
  let δ : EuclideanSpace ℝ (Fin n) →L[ℝ] Fin k → EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ _
  have he : ∀ x, fderiv ℝ (fun x => s (fun _ => x) α) x v =
      ∑ i, slotDeriv i v s (fun _ => x) α := fun x => by
    have hd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) α).hasFDerivAt.comp x
      ((h.differentiable (by simp) (δ x)).hasFDerivAt.comp x δ.hasFDerivAt)).fderiv
    refine (congrArg (· v) hd).trans ?_
    show fderiv ℝ s (fun _ => x) (fun _ => v) α = _
    simp only [slotDeriv]
    rw [← Finset.sum_apply, ← map_sum, Finset.univ_sum_single]
  have hi := integrable_finsetSum Finset.univ fun i _ => integrable_slotDeriv hs i v α
  rw [← integral_finsetSum _ fun i _ => integrable_slotDeriv hs i v α]
  simp only [← he] at hi ⊢
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
    (f := fun _ => (1 : ℝ)) (g := fun x => s (fun _ => x) α) (by simp) (by simpa using hi)
    (by simpa using integrable_diagonal h.continuous hs.2 i₀ α)
    (fun _ _ => differentiableAt_const _)
    fun x _ => ((contDiff_pi.1 h α).comp δ.contDiff).differentiable (by simp) x

/-- The integral over the diagonal of a derivative of an array with permuted places. -/
theorem integral_slotDeriv_reindex (hs : IsTestKernel s) (π : Equiv.Perm (Fin k)) (i : Fin k)
    (v : EuclideanSpace ℝ (Fin n)) (α : Fin k → Fin E.size) :
    ∫ x, slotDeriv i v (reindex π s) (fun _ => x) α =
      koszulSign π α * ∫ x, slotDeriv (π.symm i) v s (fun _ => x) (α ∘ π) := by
  rw [slotDeriv_reindex i v π (isSmoothKernel_iff_contDiff.1 hs.1)]
  exact integral_const_mul _ _

end BVTheory
