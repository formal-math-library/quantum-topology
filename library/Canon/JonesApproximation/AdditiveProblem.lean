import Canon.Braid.ClosureDiagram
import Canon.Braid.Plat
import Canon.JonesRep.PathModel
import Canon.LinkPoly.Jones
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The additive approximation problem for the Jones polynomial of a closed braid

A braid word is closed to a link diagram in two ways: by the trace closure, and, when the number
of strands is even, by the plat closure.  For an integer `k ≥ 3` the Jones polynomial of the
closure is evaluated at `t = e^{2πi/k}`, and the additive approximation problem asks for a complex
number in a disc around this value, whose radius is fixed by the number of strands, the number of
crossings and `k`, and not by the value itself.

## Main definitions

* `JonesApproximation.jonesValue k D o`: the value at `t = e^{2πi/k}` of the Jones polynomial of
  an oriented diagram, with `A⁻²` as the square root of `t`, where `A = i e^{-πi/(2k)}`.
* `JonesApproximation.additiveJonesProblem p k B r`: the number `r` is a valid output of the
  additive approximation problem on the input `B`, a braid word with one of the two ways of
  closing it.
-/

namespace JonesApproximation

/-- The value `V(e^{2πi/k})` of the Jones polynomial `V` of an oriented link diagram, where the
square root of the variable is given the value `A⁻²` for the number `A = i e^{-πi/(2k)}` of
`JonesRep.kauffmanA`.  Then `A⁻² = -e^{πi/k}`, whose square is `e^{2πi/k}`. -/
noncomputable def jonesValue (k : ℕ) (D : Diagram.PD) (o : D.Orientation) : ℂ :=
  LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
    ((Units.mk0 (JonesRep.kauffmanA k)
      (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)))⁻¹ ^ 2)
    (LinkPoly.jones D o)

/-- The additive approximation problem for the Jones polynomial of a closed braid, as the
relation between an input and its valid outputs.  The input is an integer `k ≥ 3` and a braid
word `w` with `m` letters, each a crossing of two adjacent strands, closed in one of two ways:
either a pair `(n, w)` with `w` on `n` strands, for the trace closure, or a triple `(n, w, o)`
with `w` on `2n` strands and `o` an orientation of its plat closure.  The polynomial `p` in three
variables is a parameter of the problem.  Write `V` for the Jones polynomial of the closure,
evaluated at `t = e^{2πi/k}` with `A⁻²` as the square root of `t`, where `A = i e^{-πi/(2k)}`,
and put `d = -A² - A⁻² = 2 cos(π/k)`.

* Trace closure of a word on `n` strands: the `i`-th end at the top is joined to the `i`-th end
  at the bottom by parallel arcs outside the braid, and the link is oriented along the braid.  A
  complex number `r` is a valid output when `|r - V| < ε d ^ (n - 1)`, where
  `ε = 1 / p(n, k, m)`.
* Plat closure of a word on `2n` strands, with an orientation that is part of the input: the ends
  at the top are joined in pairs by small arcs, the first with the second, the third with the
  fourth and so on, and likewise the ends at the bottom.  A complex number `r` is a valid output
  when `|r - V| < ε d ^ (3n) / N`, where `ε = 1 / p(2n, k, m)` and `N` is the renormalisation
  `JonesRep.normFactor k (2n)` of the path model on `2n` strands.

With `k` held fixed this is the problem for a constant `k`, whose input is the closed braid
alone; with `k` free, `k` is a part of the input.

See more: aharonov-jones-landau p.3
See more: aharonov-jones-landau p.3
Convention: the plat closure has `2n` strands, so the source's `d ^ (3n/2)` is `d ^ (3n)` here; no output is valid for `k < 3`, nor, the radius being then zero or negative, where the value of `p` is not positive; a trace closure on no strand is the empty diagram, with `V = 1`. -/
def additiveJonesProblem (p : MvPolynomial (Fin 3) ℝ) (k : ℕ) :
    (Σ n : ℕ, List (Fin (n - 1) × Bool)) ⊕
      (Σ n : ℕ, Σ w : List (Fin (2 * n - 1) × Bool), (Braid.platClosure n w).Orientation) →
    ℂ → Prop
  | .inl ⟨n, w⟩, r =>
    3 ≤ k ∧
      ‖r - jonesValue k (Braid.closureDiagram w) (Braid.closureOrientation w)‖ <
        1 / MvPolynomial.eval ![(n : ℝ), (k : ℝ), (w.length : ℝ)] p *
          (2 * Real.cos (Real.pi / k)) ^ ((n : ℤ) - 1)
  | .inr ⟨n, w, o⟩, r =>
    3 ≤ k ∧
      ‖r - jonesValue k (Braid.platClosure n w) o‖ <
        1 / MvPolynomial.eval ![(2 * n : ℝ), (k : ℝ), (w.length : ℝ)] p *
          (2 * Real.cos (Real.pi / k)) ^ (3 * n) / JonesRep.normFactor k (2 * n)

end JonesApproximation
