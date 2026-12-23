/-
Poly-torsion-free-abelian groups.
-/
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Poly-torsion-free-abelian groups

A group is poly-torsion-free-abelian, PTFA for short, when it has a subnormal series ending at
the trivial subgroup whose successive quotients are torsion-free abelian groups.

## Main definitions

* `Group.IsPolyTorsionFreeAbelian G`: the group `G` is PTFA.
-/

namespace Group

/-- The group `G` is **poly-torsion-free-abelian** (PTFA): there is a finite chain of subgroups
`G = H 0 ⊇ H 1 ⊇ … ⊇ H m = 1`, each normal in the one before it, such that each quotient
`H i / H (i+1)` is abelian and has no element of finite order but the identity.  In elements: the
commutator of two elements of `H i` lies in `H (i+1)`, and an element of `H i` with a positive
power in `H (i+1)` lies in `H (i+1)`.

See more: cot-knot-concordance-whitney p.12
Convention: the series is subnormal, as in the literature that the source mentions, and this is the same notion as the source's, for the series can always be replaced by one of subgroups normal in the whole group; normality in the previous term follows from the commutators lying in the next one. -/
def IsPolyTorsionFreeAbelian (G : Type*) [Group G] : Prop :=
  ∃ (m : ℕ) (H : ℕ → Subgroup G), H 0 = ⊤ ∧ H m = ⊥ ∧ ∀ i < m,
    H (i + 1) ≤ H i ∧ (∀ x ∈ H i, ∀ y ∈ H i, x * y * x⁻¹ * y⁻¹ ∈ H (i + 1)) ∧
      ∀ x ∈ H i, ∀ n : ℕ, 0 < n → x ^ n ∈ H (i + 1) → x ∈ H (i + 1)

end Group
