import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.NormalMap
import Canon.CobordismProgram.Submanifolds.Proofs.Family

/-!
# Submanifolds invariant in time near a level

Where a submanifold of `ℝ^(N+1)` is invariant under translations in time the direction of time is
tangent to it, so displacements in normal directions keep the time.

## Main results

* `CobordismProgram.Topological.single_mem_tangentSpan`
* `CobordismProgram.Topological.le_iff_of_isNormal`
-/

open Set CobordismProgram.Submanifolds FurtherTheorems.TopologicalCobordism

noncomputable section

namespace CobordismProgram.Topological

variable {N : ℕ} {A : Set (EuclideanSpace ℝ (Fin (N + 1)))}
  {e w : EuclideanSpace ℝ (Fin (N + 1))} {c ε x : ℝ}

/-- Where a set is invariant under translations in time the direction of time is tangent. -/
theorem single_mem_tangentSpan (hε : 0 < ε)
    (h : ∀ x, |x| < ε → e + EuclideanSpace.single 0 x ∈ A) :
    EuclideanSpace.single 0 1 ∈ tangentSpan A e := by
  have hseg : segment ℝ e (e + EuclideanSpace.single 0 (ε / 2)) ⊆ A := by
    rw [segment_eq_image']
    rintro _ ⟨t, ht, rfl⟩
    have h₁ : e + t • (e + EuclideanSpace.single 0 (ε / 2) - e) =
        e + EuclideanSpace.single 0 (t * (ε / 2)) := by
      ext i
      by_cases hi : i = 0 <;> simp [hi]
    show e + t • _ ∈ A
    rw [h₁]
    refine h _ ?_
    rw [abs_of_nonneg (mul_nonneg ht.1 (half_pos hε).le)]
    nlinarith [ht.2]
  have h₁ := mem_tangentConeAt_of_segment_subset hseg
  rw [add_sub_cancel_left] at h₁
  have h₂ : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (N + 1))) =
      (2 / ε) • EuclideanSpace.single 0 (ε / 2) := by
    ext i
    by_cases hi : i = 0
    · subst hi
      simp
      field_simp
    · simp [hi]
  exact h₂ ▸ Submodule.smul_mem _ _ (Submodule.subset_span h₁)

/-- Displacements in normal directions by less than the width of invariance do not cross the
level. -/
theorem le_iff_of_isNormal (hA : ∀ e x, |e 0 - c| < ε → |e 0 + x - c| < ε → e ∈ A →
    e + EuclideanSpace.single 0 x ∈ A) (hw : w ∈ A) (hd : dist e w < ε) (hn : IsNormal A w e) :
    (w 0 ≤ c ↔ e 0 ≤ c) ∧ (c ≤ w 0 ↔ c ≤ e 0) := by
  have h₁ : |e 0 - w 0| < ε := (PiLp.norm_apply_le (e - w) 0).trans_lt (dist_eq_norm e w ▸ hd)
  by_cases h : |w 0 - c| < ε
  · have h₂ : EuclideanSpace.single 0 1 ∈ tangentSpan A w :=
      single_mem_tangentSpan (sub_pos.2 h) fun x hx ↦ hA w x h (by
        rw [add_sub_right_comm]
        linarith [abs_add_le (w 0 - c) x]) hw
    have h₃ : inner ℝ (EuclideanSpace.single 0 1) (e - w) = 0 := hn _ h₂
    rw [EuclideanSpace.inner_single_left] at h₃
    have h₄ : e 0 = w 0 := by
      simpa [sub_eq_zero] using h₃
    rw [h₄]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · have h₅ := abs_lt.1 h₁
    rcases le_abs.1 (not_lt.1 h) with h₆ | h₆
    · exact ⟨iff_of_false (by linarith) (by linarith), iff_of_true (by linarith) (by linarith)⟩
    · exact ⟨iff_of_true (by linarith) (by linarith), iff_of_false (by linarith) (by linarith)⟩

end CobordismProgram.Topological
