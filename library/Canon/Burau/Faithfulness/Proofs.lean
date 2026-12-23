import Canon.Burau.Faithfulness.Statements
import Canon.Lemmas.Burau.BigelowKernel
import Canon.Lemmas.Burau.FaithfulThree
import Canon.Lemmas.Burau.Transposed

/-!
# Faithfulness of the reduced Burau representation: proofs

* `Burau.reducedBurau_injective_of_le_three_proved`: faithfulness on at most three strands.
* `Burau.exists_ne_one_reducedBurau_eq_one_of_nine_le_proved`,
  `Burau.exists_ne_one_reducedBurau_eq_one_of_six_le_proved`: unfaithfulness, from the kernel
  element of five strands.
* `Burau.exists_ne_one_rowReducedBurau_five_eq_one_proved`: Bigelow's theorem on five strands.
-/

namespace Burau

/-- The reduced Burau representation is injective on one, two and three strands.

Route: the survey cites the fact without proof; one strand gives the trivial group, two strands
are detected by the determinant, and on three strands `Burau.mem_zpowers_of_toSLThree_eq_one`
(the specialisation at minus one, inverted modulo a central subgroup by the presentation
`ModularGroup.lift` of the modular group) is followed by `Burau.detAtNegTwo_σ`, which separates
the powers of the full twist; assembled in `Burau.injective_reducedBurau_of_le_three`. -/
theorem reducedBurau_injective_of_le_three_proved (n : ℕ) (_h₁ : 1 ≤ n) (h₂ : n ≤ 3) :
    Function.Injective (reducedBurau n) :=
  injective_reducedBurau_of_le_three h₂

/-- On nine or more strands the reduced Burau representation has a non-trivial kernel.

Route: the survey cites the fact without proof. Moody's proof, by two arcs in the punctured disc
whose algebraic crossings cancel, is not followed, and no criterion by arcs is used. The
commutator of two explicit braids on five strands, Bigelow's, is read on `n` strands:
`Burau.reducedBurau_bigelow_comm` computes that it lies in the kernel, and
`Burau.bigelow_not_comm` shows by a finite Hurwitz action that it is not `1`; the two are put
together in `Burau.exists_ne_one_reducedBurau_eq_one`. -/
theorem exists_ne_one_reducedBurau_eq_one_of_nine_le_proved (n : ℕ) (hn : 9 ≤ n) :
    ∃ β : Braid.BraidGroup n, β ≠ 1 ∧ reducedBurau n β = 1 :=
  exists_ne_one_reducedBurau_eq_one (by omega)

/-- On six or more strands the reduced Burau representation has a non-trivial kernel.

Route: the survey cites the fact without proof. The proof of Long and Paton, again by arcs in the
punctured disc, is not followed. Bigelow's explicit element for five strands is read on `n`
strands; `Burau.exists_ne_one_reducedBurau_eq_one` shows that it lies in the kernel and is not
`1`, as for nine strands. -/
theorem exists_ne_one_reducedBurau_eq_one_of_six_le_proved (n : ℕ) (hn : 6 ≤ n) :
    ∃ β : Braid.BraidGroup n, β ≠ 1 ∧ reducedBurau n β = 1 :=
  exists_ne_one_reducedBurau_eq_one (by omega)

/-- On five strands the reduced Burau representation in row form has a non-trivial kernel.

Route: departs from the survey, which derives the theorem from a criterion by two arcs in the
punctured disc, its Theorem 13, one case of which is due to Long and Paton; the criterion is not
used here. The explicit element is Bigelow's all the same:
`Burau.exists_ne_one_reducedBurau_eq_one` checks by computation, in the column form, that it lies
in the kernel and is not `1`, and `Burau.rowReducedBurau_eq_one_iff_reverse` carries it to the row
form by reversal of words. -/
theorem exists_ne_one_rowReducedBurau_five_eq_one_proved :
    ∃ β : Braid.BraidGroup 5, β ≠ 1 ∧ rowReducedBurau 5 β = 1 := by
  obtain ⟨β, hne, h⟩ := exists_ne_one_reducedBurau_eq_one (n := 5) le_rfl
  refine ⟨(Braid.BraidGroup.reverse 5 β).unop, fun h' => hne ?_, ?_⟩
  · exact Braid.BraidGroup.unop_reverse_eq_one_iff.mp h'
  · rw [rowReducedBurau_eq_one_iff_reverse, Braid.BraidGroup.unop_reverse_unop_reverse]
    exact h

end Burau
