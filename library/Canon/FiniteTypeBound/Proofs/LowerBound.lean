/-
Proof of the lower bound for the spaces of primitive chord diagrams.
-/
import Canon.FiniteTypeBound.Statements
import Canon.Lemmas.FiniteTypeBound.NecklacePrimitives
import Canon.Lemmas.Combinatorics.RestrictedPartitionFamily
import Canon.Lemmas.FiniteTypeBound.PrimitiveInvariantCount

/-!
# The lower bound for primitive Vassiliev invariants: proof

Restricted partitions give linearly independent primitive chord diagrams, and there are more
than `exp (c √n)` of them of total degree `n` for every `c < π √(2/3)` and all large `n`. The
dimension of the primitive diagrams is the number of independent primitive invariants.
-/

noncomputable section

namespace ChordDiagram

/-- The space of primitive unframed chord diagrams of each degree is finite-dimensional, its
dimension in degree `n` is the number of independent primitive invariants of degree `n`, and it
exceeds `exp (c √n)` for every `c < π √(2/3)` and all large `n`.

Route: the book deduces the corollary from Dasbach's Theorem 14.5.7 (the linear independence of
Pont-Neuf diagrams in the space of open diagrams) and a count of partitions after Kontsevich.
In place of Theorem 14.5.7 is `FiniteTypeBound.card_partitions_le_finrank_primitive`. Departures:
(1) the work is done among chord diagrams, without the isomorphism with open diagrams: products of
linked brackets of chord ends are primitive and fixed by the deframing operator
(`FiniteTypeBound.bracketClass_mem_primitivePart`,
`FiniteTypeBound.unframedSection_bracketClass`); (2) the family consists of necklaces of bubbles
and bridges on a cycle, indexed by partitions of an even number with bounded parts, and it is
separated by one coefficient of the top symbol of the weight systems of the general
linear Lie algebras (`FiniteTypeBound.exists_wordFunctional_bracketClass`,
`FiniteTypeBound.sum_necklace`, `FiniteTypeBound.coeff_necklaceSum_eq_zero_iff`); (3) the count of
partitions is `PartitionBox.exists_many_partitions`, an elementary large deviation bound, without
the asymptotic formula of Hardy and Ramanujan. The identification with primitive invariants uses
Kontsevich's integral as the source does
(`Vassiliev.finrank_quotient_primitiveInvariantsOfOrderLE`); the complement of the decomposable
diagrams is found with the endomorphism `μ ∘ Δ` in place of the structure theorem of Hopf
algebras (`Bialgebra.primitive_sup_posPower_two`). -/
theorem exists_exp_mul_sqrt_lt_finrank_primitivePart_proved :
    (∀ n : ℕ, Module.Finite ℚ (ReducedSpace.primitivePart ℚ n)) ∧
    (∀ n : ℕ,
      Module.Finite ℚ (↥(Vassiliev.primitiveInvariantsOfOrderLE ℚ n) ⧸
        (Vassiliev.primitiveInvariantsOfOrderLE ℚ (n - 1)).submoduleOf
          (Vassiliev.primitiveInvariantsOfOrderLE ℚ n)) ∧
      Module.finrank ℚ (↥(Vassiliev.primitiveInvariantsOfOrderLE ℚ n) ⧸
          (Vassiliev.primitiveInvariantsOfOrderLE ℚ (n - 1)).submoduleOf
            (Vassiliev.primitiveInvariantsOfOrderLE ℚ n))
        = Module.finrank ℚ (ReducedSpace.primitivePart ℚ n)) ∧
    ∀ c : ℝ, c < Real.pi * Real.sqrt (2 / 3) →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Real.exp (c * Real.sqrt n)
        < (Module.finrank ℚ (ReducedSpace.primitivePart ℚ n) : ℝ) := by
  refine ⟨fun n => ?_, Vassiliev.finrank_quotient_primitiveInvariantsOfOrderLE,
    fun c hc => ?_⟩
  · have := (finrank_reducedDegree_le_regularCount ℚ n).1
    exact Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨N, hN⟩ := PartitionBox.exists_many_partitions hc 0
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨b, k, M, hsum, hk, hM, hcard⟩ := hN n hn
  obtain rfl : 2 * b + M + k = n := hsum
  exact hcard.trans_le
    (Nat.cast_le.mpr (FiniteTypeBound.card_partitions_le_finrank_primitive b k M hM hk))

end ChordDiagram

end
