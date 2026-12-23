import Canon.AlgebraicTopology.SteenrodAlgebra.Square
import Mathlib.Tactic.NormNum.Prime

namespace SteenrodAlgebra.AdmissibleWidening

/-- At `p = 4`, which is neither prime nor odd, `P⁵βP¹` is admissible (`5 ≥ 1 + 4·1`, the bound
attained) and `P⁴βP¹` is not (`4 < 1 + 4·1`): the predicate is evaluated, and bites, at a value of
`p` that the usual hypothesis on `p` excludes.
Original citation: Hatcher, Algebraic Topology, §4.L.
See more: Cohen, Bundles, Manifolds, and Homotopy; Yamaguchi, On excess filtration on the Steenrod
algebra, arXiv:0903.4711, Definition 1.4.
Catalogue: ht-def-admissible-monomial. -/
theorem isOddAdmissible_four :
    (IsOddAdmissible 4 [(false, 5), (true, 1)] ∧ ¬ IsOddAdmissible 4 [(false, 4), (true, 1)]) ∧
      ¬ Nat.Prime 4 ∧ ¬ Odd 4 := by
  refine ⟨by unfold IsOddAdmissible; decide, by norm_num, by decide⟩

/-- At `p = 2`, a prime that is not odd, `P³βP¹` is admissible (`3 ≥ 1 + 2·1`) and `P²βP¹` is not:
the predicate is evaluated at the even prime, which the print's ⸤odd `p`⸥ excludes.
Original citation: Hatcher, Algebraic Topology, §4.L.
See more: Yamaguchi, On excess filtration on the Steenrod algebra, arXiv:0903.4711, Definition 1.4;
Cohen, Bundles, Manifolds, and Homotopy.
Catalogue: ht-def-admissible-monomial. -/
theorem isOddAdmissible_two :
    (IsOddAdmissible 2 [(false, 3), (true, 1)] ∧ ¬ IsOddAdmissible 2 [(false, 2), (true, 1)]) ∧
      Nat.Prime 2 ∧ ¬ Odd 2 := by
  refine ⟨by unfold IsOddAdmissible; decide, Nat.prime_two, by decide⟩

/-- The standard case: at the odd prime `p = 3`, `P⁴βP¹` is admissible (`4 ≥ 1 + 3·1`).
Original citation: Hatcher, Algebraic Topology, §4.L.
See more: Cohen, Bundles, Manifolds, and Homotopy; Yamaguchi, On excess filtration on the Steenrod
algebra, arXiv:0903.4711, Definition 1.4.
Catalogue: ht-def-admissible-monomial. -/
theorem isOddAdmissible_three_printed :
    IsOddAdmissible 3 [(false, 4), (true, 1)] ∧ Nat.Prime 3 ∧ Odd 3 := by
  refine ⟨by unfold IsOddAdmissible; decide, Nat.prime_three, by decide⟩

end SteenrodAlgebra.AdmissibleWidening
