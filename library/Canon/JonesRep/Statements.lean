import Canon.BraidRep.UniversalAnyons
import Canon.QuantumSl2.SpinHalf
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Density of the Jones representations

The theorem of Freedman, Larsen and Wang: away from the levels `r = 1, 2, 3, 4, 6` the closure
of the image of the braid group on each space of states of `n` anyons of spin `1/2` of
`SU(2)_{r-2}` with a given total charge contains the special unitary group, and the anyon of
spin `1/2` is braiding universal.
-/

namespace JonesRep

/-- **Density theorem of Freedman, Larsen and Wang** (Rowell–Wang, Theorem 5.1). Let `r` be a
positive integer other than `1, 2, 3, 4, 6`, and `k = r - 2`. The category `SU(2)_k` at the
root of unity `q = e^{2πi/r}` is the Verlinde category `VerlindeCat s` of quantum `sl₂`, for a
complex number `s` with `s⁴ = e^{2πi/r}`, any of the four; its simple objects are the labels.
The anyon of type `1/2` is the object `X = spinHalf s`, and the space `V_{n,1/2;t}` of `n`
anyons of type `1/2` with total charge `t` is the space `Hom(Y, X^{⊗n})` of morphisms from the
simple object `Y` of label `t` to the `n`-th tensor power of `X`. The braid group `B_n` acts on
it through the braiding: this is the Jones representation.

1. For every `n ≥ 1`, with `n ≥ 5` when `r = 10`, and every simple object `Y`, the closure of
   the image of `B_n` in the unitary group of `Hom(Y, X^{⊗n})` contains the special unitary
   group. At `r = 10` with `n = 4`, for four anyons with trivial total
   charge, the claim, as we formalise it, fails in Lean (`QuantumSl2.VerlindeCat.not_closureContainsSU_homRep_unit_four`).
2. The anyon `X` of type `1/2` is braiding universal.

Catalogue: qt-thm-density-of-jones-representations-and-braiding-universality-o
Convention: `n ≥ 5` at `r = 10`, since the claim, as we formalise it, fails in Lean at `n = 4`. The source's `q = e^{2πi/r}`, the variable of the Jones representation, is `s⁴`, for each of the four `s`: the anyon's braiding with itself is `s + s⁻¹ U`, `U` a Temperley–Lieb generator of loop value `-s² - s⁻²`.
First proved or stated (we believe): Freedman, Larsen, Wang (2002), The two-eigenvalue problem and density of Jones representation of braid groups. -/
theorem closureContainsSU_homRep_and_isBraidingUniversal (r : ℕ) (hr : 0 < r) (h1 : r ≠ 1)
    (h2 : r ≠ 2) (h3 : r ≠ 3) (h4 : r ≠ 4) (h6 : r ≠ 6) (s : ℂˣ)
    (hs : (s : ℂ) ^ 4 = Complex.exp (2 * Real.pi * Complex.I / r)) :
    (∀ n : ℕ, 0 < n → (r = 10 → 5 ≤ n) → ∀ Y : QuantumSl2.VerlindeCat s,
      CategoryTheory.Simple Y →
        ClosureContainsSU (BraidRep.homRep ℂ Y (QuantumSl2.VerlindeCat.spinHalf s) n)) ∧
      BraidRep.IsBraidingUniversal (QuantumSl2.VerlindeCat.spinHalf s) :=
  sorry

end JonesRep
