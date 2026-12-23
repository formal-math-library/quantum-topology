/-
The even colours of quantum sl₂ on a closed braid sum to the even Kirby bracket.
-/
import Canon.Braid.ClosureDiagram
import Canon.Braid.Perm
import Canon.ColoredJones.StateSum
import Canon.Export.Invariant.EvenKirbyColouring
import Canon.LinkPoly.MultiBracket
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Even colours on a closed braid

The coloured quantum `sl₂` invariants of a closed braid in the even weights of a level, weighted
by the quantum dimensions, sum to the bracket of the closure cabled by the even Kirby colouring.
-/

open scoped LaurentPolynomial

namespace Export

/-- Let `k` be odd, `w` a word on `n ≥ 1` strands in which every strand is touched and whose
generators ascend: each letter is the first generator, or at most one above an earlier letter. Let
`J` index the components of the closure through the surjection `component`. Let `ζ = s²` be
nonzero and `x b` the coloured invariant at `ζ` of the closed braid with the module of highest
weight `2 b j`, of dimension `2 b j + 1`, on the component `j`. The sum over `b : J → {0, …, k/2}`
of `∏ j, [2 b j + 1]_ζ` times `x b` is the bracket at `A = s` of the closure diagram with every
component cabled by `ω'_(k+2)`.

Catalogue: qt-thm-w-export-sum-colorweight-mul-eq-bracketeval-evenkirbybracket
Convention: the coloured invariant is the quantum trace of the framed braid at the value `s⁻¹` of its variable `T = v^(1/2)`, so `v^(1/2) = A⁻¹`; the quantum dimension `[m+1]_ζ` is written as the Chebyshev polynomial `S_m` at `ζ + ζ⁻¹`; the ascending order is meant in the sense said above. -/
theorem sum_colorWeight_mul_eq_bracketEval_evenKirbyBracket (k : ℕ) (hk : Odd k) (n : ℕ)
    (hn : 1 ≤ n) (w : List (Fin (n - 1) × Bool))
    (htouched : ∀ p : Fin n, ∃ a ∈ w, p.val = a.1.val ∨ p.val = a.1.val + 1)
    (hasc : ∀ u x v, w = u ++ x :: v → x.1.val = 0 ∨ ∃ y ∈ u, x.1.val ≤ y.1.val + 1)
    (J : Type) [Fintype J] [DecidableEq J] (component : Fin n → J)
    (hsurj : Function.Surjective component)
    (hcomp : ∀ p q, component p = component q ↔
      (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w))).SameCycle p q)
    (s ζ : ℂˣ) (hs : s ^ 2 = ζ) :
    ∑ b : J → Fin (k / 2 + 1),
        (∏ j, (Polynomial.Chebyshev.S ℂ (2 * ((b j : ℕ) : ℤ))).eval
          ((ζ : ℂ) + ((ζ⁻¹ : ℂˣ) : ℂ))) *
          LaurentPolynomial.eval₂ (Int.castRingHom ℂ) s⁻¹
            (ColoredJones.quantumTraceB w fun p => 2 * (b (component p) : ℕ) + 1) =
      LaurentPolynomial.eval₂ (Int.castRingHom ℂ) s
        (LinkPoly.multiBracket (Braid.closureDiagram w)
          fun _ => evenKirbyColouring (k + 2)) :=
  sorry

end Export
