import Canon.JonesApproximation.Statements
import Canon.Lemmas.JonesApproximation.Circuit.Membership
import Canon.Lemmas.JonesApproximation.Hardness
import Canon.Lemmas.JonesApproximation.HardnessComplete

/-!
# The approximation of the Jones polynomial of a plat closure and BQP

The proofs of the three statements of `Canon/JonesApproximation/Statements.lean` from the lemmas
of `Canon/Lemmas/JonesApproximation`: the theorem of Aharonov, Jones and Landau on the hardness
of the additive approximation of the Jones polynomial of a plat closure, the theorem of Rowell
and Wang that the approximation of the normalised Jones polynomial is in BQP, and its
strengthening to BQP-completeness.
-/

/- The statements are read with the norm of the complex numbers as a normed field, as in the file
of the statements: the lemmas below import C⋆-algebras, whose norm would be found first. -/
attribute [local instance 50] CStarAlgebra.toNormedRing CommCStarAlgebra.toNormedCommRing

namespace JonesApproximation

/-- Aharonov, Jones and Landau, Theorem 1.3: for `k > 0` other than `1, 2, 3, 4, 6` the additive
approximation of the Jones polynomial of the plat closure of a braid word at `e^{2πi/k}`, within the
window `ε |d| ^ (3n) / N` of their Theorem 1.2 for some inverse polynomial `ε`, is BQP-hard.

Route: the source gives no proof: it states the theorem as adapted from Freedman, Larsen and Wang,
and the proof here is their argument, a quantum circuit written as a braid whose plat closure has
the acceptance probability in its Jones polynomial. Their density theorem, that the braid generators
in the path model at `e^{2πi/k}` generate a dense subgroup of the special unitary group, is
`JonesRep.jointDense`, used as `JonesRep.mem_closure_range_wordMatrix_singleton`. The value of the
Jones polynomial of a plat closure as an entry of the path model representation (the source's
Theorem 3.2 with Claim 3.8, which it proves by the Markov trace) is
`JonesApproximation.eval₂_jones_platClosure`, here in the form
`JonesApproximation.exists_eval₂_jones_platClosure_eq`, proved directly from the state sum. The
theorem is `JonesApproximation.isBQPHard_window`, with the constant polynomial of
`JonesApproximation.exists_window_constant`; its parts are: the reduction
`JonesApproximation.reduction`, computed in polynomial time (`JonesApproximation.polyFun_reduction`)
and with values codes of braid words (`JonesApproximation.exists_wordCode_eq_reduction`); short
answers (`JonesApproximation.exists_polynomial_short_answer`, with
`JonesApproximation.wordCode_eq_wordCode`); and `JonesApproximation.postProcess_of_window`: every
answer in the window of the question decides the circuit. Departures: the Solovay–Kitaev theorem is
not used: a braid word within `1 / m` of a gate is found in time polynomial in `m` by a greedy
descent along commutators (`UnitaryApprox.exists_halving_scheme_of_base`,
`UnitaryApprox.exists_polyTime_word`, for braids `JonesApproximation.exists_polyTime_blockWord`),
which suffices because the accuracy needed is inverse polynomial; a qubit is encoded in four strands
and a gate on `j` qubits acts on a block of `j + 2` qubits (`JonesApproximation.Uhat`,
`JonesApproximation.blockMatrix_Uhat_mulVec_codeVec`); the input is written by NOT gates added to
the gate set (`JonesApproximation.measureProb_reductionSteps`); the acceptance probability `p` is
read from the word `P⁻¹ L P`, `P` the word of the circuit and `L` the word of a phase gate on the
first qubit, whose entry at the zigzag walk is close to `(1 - p) + e p` for a number `e` of absolute
value one with rational coordinates (`JonesApproximation.norm_star_wordMatrix_zigzag_sub_le`); the
reduction asks this one question and takes the sign of the real part of the `4k`-th power of the
answer, which removes the unknown root of unity in front of the Jones polynomial
(`JonesApproximation.postProcess`, `JonesApproximation.postProcess_of_norm_sub_le`,
`JonesApproximation.norm_sub_le_of_norm_sub_lt_window_of_le`); a reduction by one question with
polynomial-time post-processing is a polynomial-time Turing reduction by
`Complexity.polyTimeTuringReducibleRel_shortAnswers_of_karp_post`; the polynomial `p` is constant;
the hypothesis that the gate set is universal is not used. -/
theorem isBQPHard_jones_plat_window_proved (k : ℕ) (hk : 0 < k)
    (hk' : k ∉ ({1, 2, 3, 4, 6} : Finset ℕ)) :
    ∃ p : MvPolynomial (Fin 2) ℕ, (∀ n m : ℕ, 0 < MvPolynomial.eval ![n, m] p) ∧
      ∀ (orient : ∀ (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)),
          (Braid.platClosure n w).Orientation)
        {K : ℕ} (G : Fin K → Σ j : ℕ, Matrix.unitaryGroup (Fin j → Bool) ℂ),
        Quantum.IsUniversalGateSet G →
        (∀ i a b, Complexity.IsEfficientlyComputable ((G i).2.1 a b)) →
        Complexity.IsBQPHard G fun (x y : List Bool) =>
          ∀ (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)), 1 ≤ n → x = wordCode n w →
            ‖dyadicOfBits y -
                LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                  ((Units.mk0 (JonesRep.kauffmanA k)
                    (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)))⁻¹ ^ 2)
                  (LinkPoly.jones (Braid.platClosure n w) (orient n w))‖ <
              1 / (MvPolynomial.eval ![2 * n, w.length] p : ℝ) *
                  ‖-JonesRep.kauffmanA k ^ 2 - (JonesRep.kauffmanA k)⁻¹ ^ 2‖ ^ (3 * n) /
                JonesRep.normFactor k (2 * n) := by
  have h5 : 5 ≤ k := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk'
    omega
  have h6 : k ≠ 6 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk'
    omega
  obtain ⟨c₀, hc₀, hc⟩ := exists_window_constant (k := k) (by omega)
  refine ⟨MvPolynomial.C c₀, fun n m => by simpa using hc₀, fun orient K G _ hE => ?_⟩
  simp only [MvPolynomial.eval_C]
  exact isBQPHard_window h5 h6 hc₀ hc orient G hE

/-- Rowell and Wang, Theorem 3.4: for `r ≥ 3` the approximation of the normalised Jones polynomial
`V / d ^ (n - 1)` of an oriented plat closure at `e^{2πi/r}`, within `1 / M` for `M` in unary, is in
BQP.

Route: the source gives no proof: it cites Freedman, Kitaev and Wang, and Freedman, Kitaev, Larsen
and Wang, who simulate the representations of a topological quantum field theory. The proof here is
the algorithm of Aharonov, Jones and Landau for plat closures, written as an explicit uniform family
of circuits. The value: `JonesApproximation.eval₂_jones_platClosure_exp` writes `V / d ^ (n - 1)` as
a sign and phases of the crossings times the complex conjugate of the entry, at the zigzag walk, of
the matrix of the word in the path model representation. The circuit
`JonesApproximation.idealCircuit` over the eight gates `JonesApproximation.algGate r`: a reversible
program of controlled negations reads the instance off the input qubits
(`JonesApproximation.runOps_parseOps`, `JonesApproximation.preState`); then `2 (2 ^ e - 1)` Hadamard
tests, with `2 ^ e` between `256 L ^ 2` and `1024 L ^ 2 + 256` for inputs of `L` bits, each on its
own register that writes a walk with one qubit in `r` per vertex, apply the gates of the crossings
and the phases under the control of the flags of the parser (`JonesApproximation.pathGate`,
`JonesApproximation.prod_reverse_opAt_pathGate_zigzag`), so that the control qubit of a test gives
`false` with probability `(1 + Re z) / 2`, and `(1 + Im z) / 2` in the second half of the tests, for
`z = V / d ^ (n - 1)` (`Quantum.Wire.sum_normSq_hadamardTest`,
`JonesApproximation.testMatrix_instrs`); the outcomes are independent
(`Quantum.Wire.measureProb_samplingSteps`), so by Chebyshev's inequality both frequencies are within
`1 / (4 L)` of their means with probability at least `7/8` (`Quantum.sum_mul_prod_two_parts_ge`,
`JonesApproximation.le_measureProb_idealCircuit`); a last program counts the outcomes and looks the
answer up in a table that the machine writing the circuit computes
(`JonesApproximation.runOps_scaledOps`, `JonesApproximation.exists_scaledTable_of_isAlgebraic`,
`JonesApproximation.norm_dyadicOfBits_answerOps_sub_lt`). The gates act on qubits that are far
apart: exchanges of neighbouring qubits bring them to a bench at the end of the register
(`Quantum.Wire.measureProb_route_idle`). The family is uniform by
`JonesApproximation.inFP_idealCircuit`. Together: `JonesApproximation.solvedWith_of_postProgram` and
`JonesApproximation.solvedWith_algGate_scaled` at the scale `1`. Transfer to the gate set `G`
(`JonesApproximation.inBQP_jones_normalized`): the gates of `algGate r` are special unitary with
entries approximated in polynomial time, and `Complexity.InBQP.SolvedWith.of_universal` replaces
each of them by a circuit over `G` computed in polynomial time (`Quantum.exists_polyTime_circuit`,
by the greedy descent `UnitaryApprox.exists_polyTime_word_of_base` in place of the Solovay–Kitaev
theorem), which lowers the probability from `7/8` to `3/4`. Departures: the accuracy `1 / M` is met
because `M` is less than the length `L` of the input, so the number of tests depends on `L` only;
the answer is not computed by arithmetic in the circuit but read from a table indexed by `n` and by
the counts; the orientation enters through the phases of the crossings only. -/
theorem inBQP_normalized_jones_plat_proved (r : ℕ) (hr : 3 ≤ r) {K : ℕ}
    (G : Fin K → Σ k : ℕ, Matrix.unitaryGroup (Fin k → Bool) ℂ)
    (hU : Quantum.IsUniversalGateSet G)
    (hE : ∀ i a b, Complexity.IsEfficientlyComputable ((G i).2.1 a b)) :
    Complexity.InBQP G fun x y =>
      ∀ (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)) (o : (Braid.platClosure n w).Orientation)
        (M : ℕ), 1 ≤ n → 1 ≤ M → x = instanceCode n w o M →
          ‖dyadicOfBits y -
              LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                  (Circle.toUnits (Circle.exp (Real.pi / r)))
                  (LinkPoly.jones (Braid.platClosure n w) o) /
                ((2 * Real.cos (Real.pi / r) : ℝ) : ℂ) ^ (n - 1)‖ < 1 / (M : ℝ) :=
  inBQP_jones_normalized r hr hU hE

/-- Rowell and Wang, the remark after Theorem 5.1: for `r ≥ 5`, `r ≠ 6`, the approximation of the
Jones polynomial of an oriented plat closure at `e^{2πi/r}` within `(1 / M) * d ^ (n - 1)`, for `M`
in unary, is BQP-complete.

Route: the source gives no proof: it says that its Theorem 3.4 can be strengthened to BQP-complete
by the density of the Jones representation (its Theorem 5.1). Membership
(`JonesApproximation.inBQP_jones_scaled`): the circuits of Theorem 3.4, the second theorem of this
file, with the table of the scale `d = 2 cos(π / r)` in place of the table of the scale `1`:
`JonesApproximation.solvedWith_algGate_scaled` for `κ = d`, an algebraic number
(`JonesApproximation.isAlgebraic_two_mul_cos`), then `Complexity.InBQP.SolvedWith.of_universal`.
Hardness (`JonesApproximation.isBQPHard_instance`): the reduction of the first theorem of this file,
the argument of Freedman, Larsen and Wang with the density theorem `JonesRep.jointDense`, with three
changes. The instance carries an orientation of the plat closure, which the reduction must write:
the block word of the phase gate is replaced by a power whose strands come back to their positions
(`JonesApproximation.exists_polyTime_blockWord_phaseGate_pure`), so do the strands of the query word
`P⁻¹ L P` (`JonesApproximation.platPerm_reductionWordNat`), and then the strands that start at the
even positions can point down and the others up (`Braid.platOrientation`); the numbers of this
orientation are computed by one pass over the word (`JonesApproximation.orientNumbersNat`,
`JonesApproximation.orientationNumbers_platOrientation`,
`JonesApproximation.polyTime_orientNumbersNat`). The reduction `JonesApproximation.reductionScaled`
asks for the accuracy `M = 80 r` (`JonesApproximation.polyFun_reductionScaled`,
`JonesApproximation.exists_instanceCode_eq_reductionScaled`). Every answer within
`(1 / M) d ^ (n - 1)` of the value at `e^{πi/r}` decides the circuit
(`JonesApproximation.postProcess_of_window_exp`, from
`JonesApproximation.exists_eval₂_jones_platClosure_exp_eq`), and short answers exist
(`JonesApproximation.exists_short_answer_instanceCode`,
`JonesApproximation.instanceCode_eq_instanceCode`); the reduction is assembled in
`JonesApproximation.polyTimeTuringReducibleRel_instance_of_reduction`. Departures: as for the two
other theorems of this file; the universality of the gate set is used for the membership only. -/
theorem isBQPComplete_jones_plat_proved (r : ℕ) (hr : 5 ≤ r) (hr6 : r ≠ 6) {K : ℕ}
    (G : Fin K → Σ k : ℕ, Matrix.unitaryGroup (Fin k → Bool) ℂ)
    (hU : Quantum.IsUniversalGateSet G)
    (hE : ∀ i a b, Complexity.IsEfficientlyComputable ((G i).2.1 a b)) :
    Complexity.IsBQPComplete G fun x y =>
      ∀ (n : ℕ) (w : List (Fin (2 * n - 1) × Bool)) (o : (Braid.platClosure n w).Orientation)
        (M : ℕ), 1 ≤ n → 1 ≤ M → x = instanceCode n w o M →
          ‖dyadicOfBits y -
              LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                (Circle.toUnits (Circle.exp (Real.pi / r)))
                (LinkPoly.jones (Braid.platClosure n w) o)‖ <
            1 / (M : ℝ) * (2 * Real.cos (Real.pi / r)) ^ (n - 1) :=
  And.intro (inBQP_jones_scaled r (by omega) hU hE) (isBQPHard_instance hr hr6 G hE)

end JonesApproximation
