/-
Metabolizers of pairings of finite abelian groups.
-/
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Metabolizers of pairings of finite abelian groups

A pairing of a finite abelian group with itself, such as the linking form of a rational homology
sphere, is metabolic when it vanishes on a subgroup whose order squared is the order of the
group.

## Main definitions

* `AddMonoidHom.IsMetabolizer l L`: the subgroup `L` is a metabolizer of the pairing `l`.
-/

namespace AddMonoidHom

/-- The subgroup `L` is a **metabolizer** of the pairing `l : H × H → A` of the finite abelian
group `H`: the pairing vanishes on `L × L` and `|L|² = |H|`.

See more: livingston-survey-knot-concordance p.9
Convention: the pairing is biadditive with values in any abelian group, the linking form taking them in `ℚ/ℤ`; symmetry and nonsingularity are not part of the predicate. -/
def IsMetabolizer {H A : Type*} [AddCommGroup H] [AddCommGroup A] (l : H →+ H →+ A)
    (L : AddSubgroup H) : Prop :=
  Finite H ∧ (∀ x ∈ L, ∀ y ∈ L, l x y = 0) ∧ Nat.card L ^ 2 = Nat.card H

end AddMonoidHom
