import Canon.AlgebraicTopology.SteenrodAlgebra.Square
import Mathlib.Tactic.NormNum.Prime

namespace SteenrodAlgebra.ExcessWidening

/-- `e(1, 2) = (1 - 2·2) + 2 = -1`, and `Sq¹Sq²` is not admissible: `excess` is evaluated at a
sequence that the print's ⸤admissible monomial⸥ excludes, where its value is negative.
Original citation: Hatcher, Algebraic Topology, §4.L.
See more: Yamaguchi, On excess filtration on the Steenrod algebra, arXiv:0903.4711, Section 1,
Definition 1.1.
Catalogue: ht-def-excess-of-an-admissible-monomial. -/
theorem excess_one_two : excess [1, 2] = -1 ∧ ¬ IsAdmissible [1, 2] := by
  refine ⟨by norm_num [excess], by unfold IsAdmissible; decide⟩

/-- At `p = 3`, `e(P⁰βP¹) = (0 - 2·3·1 - 1) + 2·1 = -5`, and the sequence of `P⁰βP¹` is not
admissible
(`0 < 1 + 3·1`): `oddExcess` is evaluated at a sequence that the print's ⸤admissible monomial⸥
excludes, where its value is negative.
Original citation: Hatcher, Algebraic Topology, §4.L.
See more: Yamaguchi, On excess filtration on the Steenrod algebra, arXiv:0903.4711, Section 1,
Definition 1.1.
Catalogue: ht-def-excess-of-an-admissible-monomial. -/
theorem oddExcess_three_not_admissible :
    oddExcess 3 [(false, 0), (true, 1)] = -5 ∧ ¬ IsOddAdmissible 3 [(false, 0), (true, 1)] := by
  refine ⟨by norm_num [oddExcess], by unfold IsOddAdmissible; decide⟩

/-- At `p = 4`, which is neither prime nor odd, `e(P⁵βP¹) = (2·5 - 2·4·1 - 1) + 2·1 = 3`:
`oddExcess` is evaluated at a value of `p` that the print's ⸤odd `p`⸥ excludes.
Original citation: Hatcher, Algebraic Topology, §4.L.
See more: Yamaguchi, On excess filtration on the Steenrod algebra, arXiv:0903.4711, Section 1,
Definition 1.1.
Catalogue: ht-def-excess-of-an-admissible-monomial. -/
theorem oddExcess_four :
    oddExcess 4 [(false, 5), (true, 1)] = 3 ∧ ¬ Nat.Prime 4 ∧ ¬ Odd 4 := by
  refine ⟨by norm_num [oddExcess], by norm_num, by decide⟩

/-- The standard cases: `Sq⁴Sq²Sq¹` is admissible of excess `1`, and at the odd prime `p = 3`,
`P⁴βP¹` is admissible of excess `(8 - 6 - 1) + 2 = 3`.
Original citation: Hatcher, Algebraic Topology, §4.L.
See more: Yamaguchi, On excess filtration on the Steenrod algebra, arXiv:0903.4711, Section 1,
Definition 1.1.
Catalogue: ht-def-excess-of-an-admissible-monomial. -/
theorem excess_printed :
    (excess [4, 2, 1] = 1 ∧ IsAdmissible [4, 2, 1]) ∧
      (oddExcess 3 [(false, 4), (true, 1)] = 3 ∧ IsOddAdmissible 3 [(false, 4), (true, 1)] ∧
        Nat.Prime 3 ∧ Odd 3) := by
  refine ⟨⟨by norm_num [excess], by unfold IsAdmissible; decide⟩,
    by norm_num [oddExcess], by unfold IsOddAdmissible; decide, Nat.prime_three, by decide⟩

end SteenrodAlgebra.ExcessWidening
