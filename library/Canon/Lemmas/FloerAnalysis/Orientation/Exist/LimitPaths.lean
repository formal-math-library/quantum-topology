/-
The limits of a path of changes of frame at the ends of the strip.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.ChangePaths
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeInterpolate
import Canon.Lemmas.Analysis.Calculus.EndomorphismProduct
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Limits of paths of changes of frame

The limits of a path of changes of frame at an end of the strip do not depend on the time.  They are
again a path of changes of frame.

## Main results

* `FloerAnalysis.Orientation.IsFramePath.limit`: the limits at one end.
* `FloerAnalysis.Orientation.IsFramePath.limit_left`: the limits at the end `t → -∞`.
* `FloerAnalysis.Orientation.IsFramePath.limit_right`: the limits at the end `t → +∞`.
-/

open Set Filter HeegaardFloer
open scoped ContDiff Topology

noncomputable section

namespace FloerAnalysis.Orientation

/-- Limits lie in closed sets. -/
theorem EndLimit.mem_of_isClosed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {l : ℝ → F} {ε : ℤˣ} (h : EndLimit f l ε) {K : Set F} (hK : IsClosed K) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hf : ∀ t, f (s, t) ∈ K) : l s ∈ K := by
  refine hK.closure_subset (Metric.mem_closure_iff.2 fun δ hδ => ?_)
  obtain ⟨T, hT⟩ := h.exists_norm_sub_le (half_pos hδ)
  refine ⟨_, hf (((ε : ℤ) : ℝ) * T), ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine (hT (s, ((ε : ℤ) : ℝ) * T) ⟨hs, mem_univ _⟩ (le_of_eq ?_)).trans_lt (half_lt_self hδ)
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

variable {d : ℕ} {W : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {l m n : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The derivative of a function of the place. -/
theorem fderivWithin_comp_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} (hg : ContDiffOn ℝ ∞ g (Icc 0 1)) {p : ℝ × ℝ} (hp : p ∈ strip) (v : ℝ × ℝ) :
    fderivWithin ℝ (fun p : ℝ × ℝ => g p.1) strip p v = v.1 • derivWithin g (Icc 0 1) p.1 := by
  have h1 := ((hg p.1 hp.1).differentiableWithinAt (by simp)).hasDerivWithinAt.hasFDerivWithinAt
  have h2 := h1.comp p (hasFDerivWithinAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (s := strip)) fun q hq =>
    hq.1
  rw [show (fun p : ℝ × ℝ => g p.1) = g ∘ Prod.fst from rfl,
    h2.fderivWithin (uniqueDiffOn_strip p hp)]
  simp

namespace IsFramePath

/-- The inverse changes have bounded derivatives. -/
theorem hasBoundedDeriv_inverse (h : IsFramePath W l m) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    HasBoundedDeriv (fun p => Ring.inverse (W σ p)) strip :=
  hasBoundedDeriv_of_endLimits (contDiffOn_inverse (h.contDiffOn σ hσ) (h.isUnit σ hσ))
    ((h.right σ hσ).inverse fun s hs => (h.isUnit_end σ hσ s hs).2)
      ((h.left σ hσ).inverse fun s hs => (h.isUnit_end σ hσ s hs).1)

/-- **The limits at one end** are a path of changes of frame. -/
theorem limit (h : IsFramePath W l m) {ε : ℤˣ}
    (hn : ∀ σ ∈ Icc (0 : ℝ) 1, EndLimit (W σ) (n σ) ε)
    (hu : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (n σ s)) :
    IsFramePath (fun σ p => n σ p.1) n n where
  isSupContinuousC1 := by
    refine ⟨fun σ₀ hσ₀ δ hδ => ?_, fun v σ₀ hσ₀ δ hδ => ?_⟩
    · filter_upwards [h.isSupContinuousC1.1 σ₀ hσ₀ δ hδ, self_mem_nhdsWithin] with σ h1 hσ p hp
      exact ((hn σ hσ).sub (hn σ₀ hσ₀)).norm_limit_le h1 hp.1
    · filter_upwards [h.isSupContinuousC1.2 v σ₀ hσ₀ δ hδ, self_mem_nhdsWithin] with σ h1 hσ p hp
      rw [fderivWithin_comp_fst (hn σ hσ).contDiffOn_limit hp,
        fderivWithin_comp_fst (hn σ₀ hσ₀).contDiffOn_limit hp]
      exact (((hn σ hσ).fderivWithin_apply v).sub
        ((hn σ₀ hσ₀).fderivWithin_apply v)).norm_limit_le h1 hp.1
  contDiffOn σ hσ := (hn σ hσ).contDiffOn_limit.comp contDiff_fst.contDiffOn fun p hp => hp.1
  isUnit σ hσ p hp := hu σ hσ p.1 hp.1
  commute σ hσ p hp := by
    refine (hn σ hσ).mem_of_isClosed (K := {A | Commute A (Gauge.mulI d)}) ?_ hp.1
      fun t => h.commute σ hσ _ ⟨hp.1, mem_univ t⟩
    exact isClosed_eq (continuous_id.clm_mul continuous_const)
        (continuous_const.clm_mul continuous_id)
  mem_realVectors σ hσ p hp he v hv := by
    have hK : IsClosed {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) | A v ∈ realVectors d} := by
      have h1 : IsClosed (realVectors d) := by
        rw [realVectors, ofPred_forall]
        exact isClosed_iInter fun k => isClosed_eq (by fun_prop) continuous_const
      exact h1.preimage (ContinuousLinearMap.apply ℝ (Fin d → ℂ) v).continuous
    have h1 (t : ℝ) := h.mem_realVectors σ hσ (p.1, t) ⟨hp.1, mem_univ t⟩ he v hv
    exact ⟨(hn σ hσ).mem_of_isClosed hK hp.1 fun t => (h1 t).1,
      ((hn σ hσ).inverse (hu σ hσ)).mem_of_isClosed hK hp.1 fun t => (h1 t).2⟩
  left σ hσ := .of_fst (hn σ hσ).contDiffOn_limit _
  right σ hσ := .of_fst (hn σ hσ).contDiffOn_limit _
  isUnit_end σ hσ s hs := ⟨hu σ hσ s hs, hu σ hσ s hs⟩

/-- **The limits at the end** `t → -∞` are a path of changes of frame. -/
theorem limit_left (h : IsFramePath W l m) : IsFramePath (fun σ p => l σ p.1) l l :=
  h.limit h.left fun σ hσ s hs => (h.isUnit_end σ hσ s hs).1

/-- **The limits at the end** `t → +∞` are a path of changes of frame. -/
theorem limit_right (h : IsFramePath W l m) : IsFramePath (fun σ p => m σ p.1) m m :=
  h.limit h.right fun σ hσ s hs => (h.isUnit_end σ hσ s hs).2

end IsFramePath

end FloerAnalysis.Orientation
