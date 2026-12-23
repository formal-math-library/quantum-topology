/-
Proof of the upper bound of Stoimenow and Zagier for the numbers of Vassiliev knot invariants.
-/
import Canon.FiniteTypeBound.Statements
import Canon.Lemmas.FiniteTypeBound.QuotientDimension
import Canon.Lemmas.Fishburn.RegularCount

/-!
# The upper bound: proof

The quotient of the invariants of order at most `n` by those of order at most `n - 1` has the
dimension of the degree `n` part of the algebra of chord diagrams, which the regular linearised
chord diagrams span; their number is at most `C n! √n (6 / π²) ^ n`.
-/

open scoped Nat

namespace Vassiliev

/-- For `n ≥ 1` the rational Vassiliev invariants of knots of order at most `n` modulo those of
order at most `n - 1` form a space of the dimension of the chord diagrams with `n` chords modulo
the four-term and one-term relations, which is at most `C n! √n (6 / π²) ^ n`.

Route: the identification with chord diagrams is the fundamental theorem of Vassiliev and
Kontsevich (`Vassiliev.exists_linearEquiv_isSymbol`) with the weight systems as the dual space
(`ChordDiagram.dualEquivUnframedWeightSystem`).  Stoimenow's theorem that the regular linearised
chord diagrams span is `ChordDiagram.degree_eq_span_regular`; it is proved by an induction on
the total length and the squares of the lengths of the chords and uses the four-term relation
alone.  Zagier's asymptotic formula for the numbers of regular linearised diagrams is replaced by
the upper bound that the result needs, `LinearChordDiagram.exists_regularCount_le`: regular
matchings inject into Fishburn matrices, whose generating series is bounded at a saddle point.
Departure: the asymptotic equality and the identity with the Dedekind eta function behind it are
not used. -/
theorem exists_finrank_quotient_invariantsOfOrderLE_le_proved :
    (∀ n : ℕ, 1 ≤ n →
      Module.Finite ℚ (↥(invariantsOfOrderLE ℚ 1 n) ⧸
        (invariantsOfOrderLE ℚ 1 (n - 1)).submoduleOf (invariantsOfOrderLE ℚ 1 n)) ∧
      Module.finrank ℚ (↥(invariantsOfOrderLE ℚ 1 n) ⧸
          (invariantsOfOrderLE ℚ 1 (n - 1)).submoduleOf (invariantsOfOrderLE ℚ 1 n))
        = Module.finrank ℚ (ChordDiagram.ReducedSpace.degree ℚ 1 n)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (Module.finrank ℚ (↥(invariantsOfOrderLE ℚ 1 n) ⧸
        (invariantsOfOrderLE ℚ 1 (n - 1)).submoduleOf (invariantsOfOrderLE ℚ 1 n)) : ℝ)
        ≤ C * n ! * Real.sqrt n * (6 / Real.pi ^ 2) ^ n := by
  refine ⟨finrank_quotient_eq_finrank_reducedDegree, ?_⟩
  obtain ⟨C, hC, hb⟩ := LinearChordDiagram.exists_regularCount_le
  exact ⟨C, hC, fun n hn =>
    (Nat.cast_le.2 (finrank_quotient_le_regularCount n hn)).trans (hb n hn)⟩

end Vassiliev
