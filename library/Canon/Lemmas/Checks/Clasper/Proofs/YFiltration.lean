import Canon.Clasper.YFiltration.Proofs

/-!
# The clasper filtration and `Y_n`-equivalence

Habiro's remark on his filtration: manifolds that are `Y_n`-equivalent differ by an element of the
`n`-th subgroup.  The surgeries that lead from one to the other need not stay in one manifold.

## Main statement

* `Checks.YFiltration.exists_sub_mem`
-/

namespace Checks.YFiltration

open Clasper

variable {M M' : BordismB.ClosedOrientedManifold 3} {n : ℕ}

/-- **`Y_n`-equivalent manifolds are equal up to the `n`-th subgroup of the clasper filtration**,
for positive `n`. -/
theorem exists_sub_mem (hn : 1 ≤ n) (h : YEquivalent n M M') :
    ∃ h₁ : YEquivalent 1 M M',
      FreeAbelianGroup.of (YClass.mk M M (Relation.EqvGen.refl M)) -
        FreeAbelianGroup.of (YClass.mk M M' h₁) ∈ yFiltration M n := by
  obtain ⟨h₁, h⟩ := yEquivalent_invariant_eq_proved
    (A := FreeAbelianGroup (YClass M) ⧸ yFiltration M n) n hn M M' h
  refine ⟨h₁, (QuotientAddGroup.eq_iff_sub_mem).1
    (h (n - 1) (QuotientAddGroup.mk' _) (by omega) fun x hx => ?_)⟩
  rw [Nat.sub_add_cancel hn] at hx
  exact (QuotientAddGroup.eq_zero_iff x).2 hx

end Checks.YFiltration
