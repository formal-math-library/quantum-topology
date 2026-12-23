/-
The change of argument along a path of totally real subspaces is unique.
-/
import Canon.Lemmas.FloerAnalysis.CR.Frames

/-!
# Uniqueness of the change of argument

## Main results

* `FloerAnalysis.CR.isArgumentChange_unique`: a path of totally real subspaces has at most one
  change of argument.
-/

open Complex Matrix Set Filter
open scoped Topology

namespace FloerAnalysis.CR

/-- A path of totally real subspaces has at most one change of argument. -/
theorem isArgumentChange_unique {d : ℕ} {F : ℝ → Submodule ℝ (Fin d → ℂ)} {a a' : ℝ}
    (ha : IsArgumentChange F a) (ha' : IsArgumentChange F a') : a = a' := by
  obtain ⟨e, φ, -, hφ, he, b, c, hb, hc, rfl⟩ := ha
  obtain ⟨e', φ', -, hφ', he', b', c', hb', hc', rfl⟩ := ha'
  have hd : ∀ {e : ℝ → Fin d → Fin d → ℂ} {φ : ℝ → ℝ}, (∀ t, Submodule.span ℝ (range (e t)) = F t ∧
      ∃ r : ℝ, 0 < r ∧ (Matrix.of (e t)).det = r * exp (φ t * I)) →
      ∀ t, ∃ r : ℝ, 0 < r ∧ ((Matrix.of (e t))ᵀ).det = r * exp (φ t * I) := fun h t => by
    rw [Matrix.det_transpose]
    exact (h t).2
  have hsub : ∀ t, φ' t - φ' 0 = φ t - φ 0 := fun t => by
    refine argument_sub_eq_of_real_frame (g := fun t => (Matrix.of (e t))ᵀ)
      (g' := fun t => (Matrix.of (e' t))ᵀ) (fun s => ?_) (fun s => ?_) hφ hφ'
      (fun s => (hd he s).imp fun _ h => h.2) (fun s => (hd he' s).imp fun _ h => h.2) 0 t
    · obtain ⟨r, hr, h⟩ := hd he' s
      rw [h]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (exp_ne_zero _)
    · refine exists_real_mul_of_span_le (le_of_eq ?_)
      exact (he' s).1.trans (he s).1.symm
  have hb2 : Tendsto φ' atTop (𝓝 (b + (φ' 0 - φ 0))) :=
    (hb.add_const _).congr fun t => by linarith [hsub t]
  have hc2 : Tendsto φ' atBot (𝓝 (c + (φ' 0 - φ 0))) :=
    (hc.add_const _).congr fun t => by linarith [hsub t]
  rw [tendsto_nhds_unique hb' hb2, tendsto_nhds_unique hc' hc2]
  ring

end FloerAnalysis.CR
