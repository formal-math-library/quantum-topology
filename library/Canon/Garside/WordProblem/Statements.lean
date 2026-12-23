import Canon.Braid.Positive
import Canon.Computability.RAM
import Canon.GroupTheory.Biautomatic
import Mathlib.Data.Nat.Log
import Mathlib.Order.Lattice

/-!
# A quadratic-time solution of the word problem of the braid groups

One program for a random access machine decides, for every number `n ≥ 2` of strands and every
non-empty word `W` in the Artin generators and their inverses, whether `W` represents the
trivial braid, within a number of steps bounded by a constant times `|W|² · n · log n`. The
algorithm of Thurston behind this bound rests on two facts that are part of the statement: the
braid group is biautomatic, and it is a lattice for the order in which `a ≤ b` when `a⁻¹ * b`
is a positive braid.
-/

namespace Braid

/-- **Polynomial-time solution of the word problem** (Epstein et al., Proposition 9.5.1, as
quoted by Birman, Ko and Lee). There are one program `P` for a random access machine and one
constant `C` such that, for every `n ≥ 2` and every non-empty word `W` in the Artin generators
of the braid group on `n` strands and their inverses, the following holds. Started on the
memory that holds `n` in the cell 0, the length of `W` in the cell 1, the letters of `W` in the
cells from 2 on (the letter `σ i` as the number `i + 1` and its inverse as `-(i + 1)`) and zero
elsewhere, the program halts after at most `C · |W|² · n · log₂ n` instructions; at no moment
of the run does a cell hold a number larger than `(n + |W|) ^ C` in absolute value, so that the
machine works on words of `O(log (n + |W|))` bits; and the program leaves in the cell 0 the
number 1 if `W` represents the trivial braid and the number 0 if it does not. Moreover, for
every `n ≥ 2` the braid group on `n` strands is biautomatic, and it is a lattice for the order
in which `a ≤ b` means that `a⁻¹ * b` is a positive braid.

Catalogue: qt-lem-polynomial-time-word-problem-algorithm-using-the-lattice-bia
Convention: the input is `n` in the cell 0, the length of `W` in the cell 1 and its letters from the cell 2 on, `σ i` as `i + 1` and its inverse as `-(i + 1)`; `log n` is the integer part of the logarithm in base 2; the order is by left division, `a ≤ b` when `a⁻¹ * b` is a positive braid.
First proved or stated (we believe): Thurston (1992), in Epstein et al., Word Processing in Groups, Chapter 9. -/
theorem word_problem_quadratic_time :
    (∃ (P : List (Σ f, RAM.Instruction f)) (C : ℕ), ∀ (n : ℕ), 2 ≤ n →
        ∀ W : List (Fin (n - 1) × Bool), W ≠ [] →
          ∃ (t : ℕ) (m' : ℕ → ℤ),
            RAM.HaltsIn P
                (fun a => ((n : ℤ) :: (W.length : ℤ) ::
                  W.map fun x => cond x.2 ((x.1.val : ℤ) + 1) (-((x.1.val : ℤ) + 1))).getD a 0)
                t m' ∧
              t ≤ C * (W.length ^ 2 * n * Nat.log 2 n) ∧
              (∀ (k : ℕ) (s : ℕ × (ℕ → ℤ)),
                RAM.exec P
                    (fun a => ((n : ℤ) :: (W.length : ℤ) ::
                      W.map fun x => cond x.2 ((x.1.val : ℤ) + 1) (-((x.1.val : ℤ) + 1))).getD
                        a 0)
                    k = some s →
                  ∀ a : ℕ, (s.2 a).natAbs ≤ (n + W.length) ^ C) ∧
              (m' 0 = 1 ∨ m' 0 = 0) ∧
              (m' 0 = 1 ↔ BraidGroup.mk n (FreeGroup.mk W) = 1)) ∧
      ∀ n : ℕ, 2 ≤ n →
        Group.IsBiautomatic (BraidGroup n) ∧
          ∃ L : Lattice (BraidGroup n), ∀ a b : BraidGroup n,
            L.le a b ↔ a⁻¹ * b ∈ positiveSubmonoid n := sorry

end Braid
