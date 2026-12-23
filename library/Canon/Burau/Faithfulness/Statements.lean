import Canon.Burau.Basic
import Canon.Burau.RowReduced

/-!
# Faithfulness of the reduced Burau representation

The reduced Burau representation of the braid group is faithful on at most three strands, and
it is not faithful on six or more strands, nor on five.

* `Burau.reducedBurau_injective_of_le_three`: faithfulness on at most three strands.
* `Burau.exists_ne_one_reducedBurau_eq_one_of_nine_le`: Moody's theorem, for at least nine
  strands.
* `Burau.exists_ne_one_reducedBurau_eq_one_of_six_le`: the theorem of Long and Paton, for at
  least six strands.
* `Burau.exists_ne_one_rowReducedBurau_five_eq_one`: Bigelow's theorem, for five strands.
-/

namespace Burau

/-- **Faithfulness on at most three strands.** For `1 ≤ n ≤ 3` the reduced Burau representation
of the braid group on `n` strands, with values in the invertible matrices of size `n - 1` over
the integral Laurent polynomials in `t`, is injective.

Catalogue: qt-thm-w-reduced-burau-representation-is-faithful-for-at
First proved or stated (we believe): Magnus, Peluso (1969), On a theorem of V. I. Arnol'd. -/
theorem reducedBurau_injective_of_le_three (n : ℕ) (h₁ : 1 ≤ n) (h₂ : n ≤ 3) :
    Function.Injective (reducedBurau n) :=
  sorry

/-- **Moody's theorem.** For every `n ≥ 9` some braid on `n` strands other than `1` is sent to
the identity matrix by the reduced Burau representation.

Catalogue: qt-thm-w-moody-the-reduced-burau-representation-is-not-fa
First proved or stated (we believe): Moody (1991), The Burau representation of the braid group B_n is unfaithful for large n; Moody (1993), The faithfulness question for the Burau representation; Long, Paton (1993), The Burau representation is not faithful for n ≥ 6. -/
theorem exists_ne_one_reducedBurau_eq_one_of_nine_le (n : ℕ) (hn : 9 ≤ n) :
    ∃ β : Braid.BraidGroup n, β ≠ 1 ∧ reducedBurau n β = 1 :=
  sorry

/-- **The theorem of Long and Paton.** For every `n ≥ 6` some braid on `n` strands other than
`1` is sent to the identity matrix by the reduced Burau representation.

Catalogue: qt-thm-w-reduced-burau-representation-is-unfaithful-for-n
First proved or stated (we believe): Long, Paton (1993), The Burau representation is not faithful for n ≥ 6. -/
theorem exists_ne_one_reducedBurau_eq_one_of_six_le (n : ℕ) (hn : 6 ≤ n) :
    ∃ β : Braid.BraidGroup n, β ≠ 1 ∧ reducedBurau n β = 1 :=
  sorry

/-- **Bigelow's theorem.** On five strands some braid other than `1` is sent to the identity
matrix by the reduced Burau representation, written here in row form: `σ_1, …, σ_4` go to the
identity matrices of size 4 with the rows `(-t, 1, 0, 0)`, `(t, -t, 1, 0)`, `(0, t, -t, 1)`,
`(0, 0, t, -t)` in the places 1, …, 4.

Catalogue: qt-thm-w-the-reduced-burau-representation-of-b-5-is-not-f
First proved or stated (we believe): Bigelow (1999), The Burau representation is not faithful for n = 5. -/
theorem exists_ne_one_rowReducedBurau_five_eq_one :
    ∃ β : Braid.BraidGroup 5, β ≠ 1 ∧ rowReducedBurau 5 β = 1 :=
  sorry

end Burau
