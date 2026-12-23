/-
The composition of configurations of little disks.
-/
import Canon.AlgebraicTopology.Operad.LittleDisks.Configuration
import Mathlib.Algebra.BigOperators.Fin

/-!
# Composition of configurations of little disks

The structure maps of the little disks operad compose the disks: for a `k`-tuple `f` and tuples
`g_1, …, g_k` of nonoverlapping little disks, the composite is the tuple of the disks
`f_i ∘ g_{i,l}`, arranged lexicographically by `(i, l)`.

## Main definitions

* `Operad.LittleDiskConfig.comp`: the operadic composition of configurations.
-/

noncomputable section

namespace Operad

universe u

open Function

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The composition of configurations of little disks: `(f; g_1, …, g_k)`, with `f` a `k`-tuple and
`g_i` a `js i`-tuple, is sent to the tuple of the composites `f_i ∘ g_{i,l}`, arranged
lexicographically by `(i, l)`.

See more: blumberg-hill-operadic-norms p.8
See more: blumberg-hill-operadic-norms p.9; blumberg-hill-operadic-norms p.9 -/
def LittleDiskConfig.comp {k : ℕ} (js : Fin k → ℕ) (c : LittleDiskConfig E k)
    (d : ∀ i, LittleDiskConfig E (js i)) : LittleDiskConfig E (∑ i, js i) :=
  ⟨fun m ↦ match finSigmaFinEquiv.symm m with | ⟨i, l⟩ => (c.1 i).comp ((d i).1 l), by
    have same : ∀ D e e' : LittleDisk E, e.Apart e' → (D.comp e).Apart (D.comp e') := by
      intro D e e' h
      simp only [LittleDisk.apart_iff, LittleDisk.comp] at h ⊢
      rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg D.radius_pos.le]
      nlinarith [D.radius_pos]
    have diff : ∀ D D' e e' : LittleDisk E, D.Apart D' → (D.comp e).Apart (D'.comp e') := by
      intro D D' e e' h
      simp only [LittleDisk.apart_iff, LittleDisk.comp] at h ⊢
      have t := norm_sub_le (D.radius • e.centre + D.centre - (D'.radius • e'.centre + D'.centre))
        (D.radius • e.centre - D'.radius • e'.centre)
      rw [show D.radius • e.centre + D.centre - (D'.radius • e'.centre + D'.centre) -
        (D.radius • e.centre - D'.radius • e'.centre) = D.centre - D'.centre by abel] at t
      have t' := norm_sub_le (D.radius • e.centre) (D'.radius • e'.centre)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg D.radius_pos.le,
        Real.norm_of_nonneg D'.radius_pos.le] at t'
      nlinarith [mul_le_mul_of_nonneg_left e.radius_add_norm_le D.radius_pos.le,
        mul_le_mul_of_nonneg_left e'.radius_add_norm_le D'.radius_pos.le]
    have key : Pairwise fun p q : (Σ i, Fin (js i)) ↦
        ((c.1 p.1).comp ((d p.1).1 p.2)).Apart ((c.1 q.1).comp ((d q.1).1 q.2)) := by
      rintro ⟨i, l⟩ ⟨i', l'⟩ h
      by_cases hi : i = i'
      · subst hi
        exact same _ _ _ ((d i).2 fun e ↦ h (Sigma.ext rfl (heq_of_eq e)))
      · exact diff _ _ _ _ (c.2 hi)
    exact key.comp_of_injective finSigmaFinEquiv.symm.injective⟩

end Operad
