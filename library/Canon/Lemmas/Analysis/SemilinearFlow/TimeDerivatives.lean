/-
The derivatives in the time of flow lines, as functions of their values in higher orders.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.AllOrders

/-!
# Derivatives of flow lines in the time

A line of a semilinear flow solves its differential equation in every order of the scale.  So the
derivatives of the line in the time are smooth functions of its values in higher orders, which do
not depend on the line.

## Main result

* `SemilinearFlow.IsScaleField.exists_iteratedDeriv_eq`: the derivatives in the time.
-/

open Filter Topology Set UniformSpace
open SpectralFlow (SolvableOperator)
open scoped ContDiff

noncomputable section

namespace SemilinearFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : Module.End ℝ S}
  {ι : Type*} {hT : SolvableOperator T} {b : HilbertBasis ι ℝ (Completion S)}
  {lam : ι → ℝ} {U : Set (Completion S)} {N : ℕ → Completion S → Completion S}

/-- The derivatives in the time of lines are smooth functions of the values in higher orders. -/
theorem IsScaleField.exists_iteratedDeriv_eq (h : IsScaleField hT b lam U N) (m n j : ℕ) :
    ∃ G : Completion S → Completion S, ContDiffOn ℝ ∞ G U ∧ ∀ v : ℝ → S,
      (∀ n t, HasDerivAt (fun t => hT.embed (n + m) (v t))
        (hT.baseMap (hT.embed (n + m + 1) (v t)) - N n (hT.embed (n + m) (v t))) t) →
      (∀ n t, hT.embed n (v t) ∈ U) → ∀ t,
        iteratedDeriv j (fun t => hT.embed (n + m) (v t)) t = G (hT.embed (n + j + m) (v t)) := by
  induction j with
  | zero => exact ⟨id, contDiffOn_id, fun v _ _ t => by simp⟩
  | succ j ih =>
    obtain ⟨G, hG, hGv⟩ := ih
    have hU : MapsTo hT.inclusion U U := fun x hx => (h.inclusion_mem_iff x).2 hx
    refine ⟨fun x => fderiv ℝ G (hT.inclusion x) (hT.baseMap x - N (n + j) (hT.inclusion x)),
      ((hG.fderiv_of_isOpen h.isOpen (by simp)).comp hT.inclusion.contDiff.contDiffOn hU).clm_apply
        (hT.baseMap.contDiff.contDiffOn.sub
          ((h.contDiffOn (n + j)).comp hT.inclusion.contDiff.contDiffOn hU)), fun v hv hvU t => ?_⟩
    rw [iteratedDeriv_succ, funext (hGv v hv hvU), ← add_assoc, add_right_comm (n + j)]
    beta_reduce
    rw [hT.inclusion_embed]
    exact (((hG.differentiableOn (by simp) _ (hvU _ t)).differentiableAt
      (h.isOpen.mem_nhds (hvU _ t))).hasFDerivAt.comp_hasDerivAt t (hv (n + j) t)).deriv

end SemilinearFlow
