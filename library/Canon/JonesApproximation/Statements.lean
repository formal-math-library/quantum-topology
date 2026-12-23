import Canon.JonesApproximation
import Canon.Complexity.BQP
import Canon.JonesRep.PathModel
import Canon.LinkPoly.Jones
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Additive approximation of the Jones polynomial of a plat closure and BQP

Three statements on additive approximations of Jones polynomial values at roots of unity, for
links drawn as plat closures of braid words: polynomial-size quantum circuits find such
approximations, and finding them is hard for bounded-error quantum polynomial time.

In each statement the problem is a relation between strings of bits: `x` is related to `y` when,
if `x` is the code of an instance, the number written by `y` lies in the window of that instance.
-/

namespace JonesApproximation

/-- Rowell and Wang, Theorem 3.4. Let `r ≥ 3`. An instance is a braid word `w` on `2n` strands
with `n ≥ 1`, an orientation `o` of its plat closure, and an integer `M ≥ 1` in unary; a valid
answer is a string writing a complex number at distance less than `1 / M` from
`V(e^{2πi/r}) / d ^ (n - 1)`, where `V` is the Jones polynomial of the oriented plat closure,
evaluated with `e^{πi/r}` as the square root of the variable, and `d = 2 cos(π/r)`. For every
finite universal gate set with efficiently computable matrix entries, this problem is solved with
probability at least `3/4` by a polynomial-time uniform family of quantum circuits over the gate
set.

Catalogue: qt-thm-quantum-algorithm-for-approximating-the-jones-polynomial
First proved or stated (we believe): Freedman, Kitaev, Wang (2002), Simulation of topological field theories by quantum computers; Freedman, Kitaev, Larsen, Wang (2003), Topological quantum computation; Aharonov, Jones, Landau (2005), A polynomial quantum algorithm for approximating the Jones polynomial. -/
theorem inBQP_normalized_jones_plat (r : ℕ) (hr : 3 ≤ r) {K : ℕ}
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
  sorry

/-- Rowell and Wang, the remark after Theorem 5.1. Let `r ≥ 5`, `r ≠ 6`. An instance is a braid
word `w` on `2n` strands with `n ≥ 1`, an orientation `o` of its plat closure, and an integer
`M ≥ 1` in unary; a valid answer is a string writing a complex number at distance less than
`(1 / M) * d ^ (n - 1)` from `V(e^{2πi/r})`, with `V` and `d = 2 cos(π/r)` as in Theorem 3.4. For
every finite universal gate set with efficiently computable matrix entries, this problem is
BQP-complete: it is solved with probability at least `3/4` by a polynomial-time uniform family of
quantum circuits, and every promise problem in BQP is polynomial-time Turing reducible to it.

Catalogue: qt-cor-bqp-completeness-strengthening-of-theorem-3-4
First proved or stated (we believe): Freedman, Kitaev, Wang (2002), Simulation of topological field theories by quantum computers; Freedman, Larsen, Wang (2002), A modular functor which is universal for quantum computation [fifth root of unity]; Freedman, Larsen, Wang (2002), The two-eigenvalue problem and density of Jones representation of braid groups [other orders]. -/
theorem isBQPComplete_jones_plat (r : ℕ) (hr : 5 ≤ r) (hr6 : r ≠ 6) {K : ℕ}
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
  sorry

/-- Aharonov, Jones and Landau, Theorem 1.3. Let `k > 0` be none of `1, 2, 3, 4, 6`, let
`A = i e^{-πi/(2k)}` and `d = -A² - A⁻²`. For some polynomial `p` in two variables with positive
values, the following problem is BQP-hard, whatever orientation is given to each plat closure
and for every finite universal gate set with efficiently computable matrix entries. An instance
is a braid word `w` of `m` letters on `2n` strands, `n ≥ 1`; a valid answer is a string writing a
complex number at distance less than `ε |d| ^ (3n) / N` from the Jones polynomial of the plat
closure of `w`, evaluated with `A⁻²` as the square root of the variable, where
`ε = 1 / p(2n, m)` and `N` is the renormalisation of the path model on `2n` strands.

Catalogue: qt-thm-approximating-the-jones-polynomial-of-a-plat-is-bqp-hard
First proved or stated (we believe): Freedman, Larsen, Wang (2002), A modular functor which is universal for quantum computation (fifth root of unity); Freedman, Larsen, Wang (2002), The two-eigenvalue problem and density of Jones representation of braid groups (other orders). -/
theorem isBQPHard_jones_plat_window (k : ℕ) (hk : 0 < k) (hk' : k ∉ ({1, 2, 3, 4, 6} : Finset ℕ)) :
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
                JonesRep.normFactor k (2 * n) :=
  sorry

end JonesApproximation
