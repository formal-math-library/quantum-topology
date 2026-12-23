/-
Internal direct sums with two nonzero summands.
-/
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Internal direct sums with two nonzero summands

A module that is the direct sum of two complementary submodules `A` and `B` is an internal direct
sum over any index type: `A` in one degree, `B` in another, zero in every other degree.  This is
used to grade small examples by pairs of integers.
-/

namespace DirectSum

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M] [DecidableEq ι]

/-- If `A` and `B` are complementary submodules and `p ≠ q`, the family that is `A` at `p`, `B` at
`q` and `⊥` elsewhere is an internal direct sum decomposition. -/
theorem isInternal_ite_of_isCompl {p q : ι} (hpq : p ≠ q) {A B : Submodule R M}
    (h : IsCompl A B) :
    DirectSum.IsInternal (fun x : ι => if x = p then A else if x = q then B else ⊥) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun x => ?_, ?_⟩
  · by_cases hx : x = p
    · subst hx
      have hle : (⨆ (y) (_ : y ≠ x), (if y = x then A else if y = q then B else ⊥)) ≤ B :=
        iSup₂_le fun y hy => by rw [if_neg hy]; split_ifs <;> simp
      show Disjoint (if x = x then A else if x = q then B else ⊥) _
      rw [if_pos rfl]
      exact h.disjoint.mono_right hle
    · by_cases hx' : x = q
      · subst hx'
        have hle : (⨆ (y) (_ : y ≠ x), (if y = p then A else if y = x then B else ⊥)) ≤ A :=
          iSup₂_le fun y hy => by split_ifs <;> simp
        show Disjoint (if x = p then A else if x = x then B else ⊥) _
        rw [if_neg hx, if_pos rfl]
        exact h.symm.disjoint.mono_right hle
      · show Disjoint (if x = p then A else if x = q then B else ⊥) _
        rw [if_neg hx, if_neg hx']
        exact disjoint_bot_left
  · refine eq_top_iff.2 (h.sup_eq_top ▸ sup_le ?_ ?_)
    · exact le_iSup_of_le p (by rw [if_pos rfl])
    · exact le_iSup_of_le q (by rw [if_neg hpq.symm, if_pos rfl])

/-- The family that is `⊤` at `p` and `⊥` elsewhere is an internal direct sum decomposition. -/
theorem isInternal_ite_top (p : ι) :
    DirectSum.IsInternal (fun x : ι => if x = p then (⊤ : Submodule R M) else ⊥) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun x => ?_, eq_top_iff.2 (le_iSup_of_le p (by rw [if_pos rfl]))⟩
  by_cases hx : x = p
  · subst hx
    have hle : (⨆ (y) (_ : y ≠ x), (if y = x then (⊤ : Submodule R M) else ⊥)) ≤ ⊥ :=
      iSup₂_le fun y hy => by rw [if_neg hy]
    exact disjoint_bot_right.mono_right hle
  · show Disjoint (if x = p then (⊤ : Submodule R M) else ⊥) _
    rw [if_neg hx]
    exact disjoint_bot_left

end DirectSum
