/-
HOMFLY-PT invariants of links coloured by partitions, in the normalisation of Liu and Peng.
-/
import Canon.Homfly.TwoVariableField
import Canon.Knot.LinkingNumber
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.QuantumInvariant.LinkValue
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Coloured HOMFLY-PT invariants

With `a = t^(1/2)` and `q` standing for `q^(1/2)`, the invariant of a link coloured by partitions
is the element of `ℚ(a, q)` that at `a = q ^ N` is the invariant of `sl_N` of the link with
framing zero on every component, times the power of `q ^ (1/N)` given by the linking numbers.

## Main definitions

* `Homfly.IsColouredHomfly L W`: `W A` is the invariant of `L` coloured by the tuple `A`.
-/

noncomputable section

namespace Homfly

open QuantumGroup MvPolynomial
open scoped Manifold

/-- The substitution `a ↦ s ^ (N * N)`, `q ↦ s ^ N` with values in `ℚ(s)`, so that `a = q ^ N`. -/
def atRank (N : ℕ) : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] RatFunc ℚ :=
  aeval ![RatFunc.X ^ (N * N), RatFunc.X ^ N]

/-- The element `x` of `ℚ(a, q)` has the value `y` at `a = s ^ (N * N)`, `q = s ^ N`. -/
def HasValueAtRank (N : ℕ) (x : AQField) (y : RatFunc ℚ) : Prop :=
  ∃ p d : MvPolynomial (Fin 2) ℚ, atRank N d ≠ 0 ∧
    x * algebraMap (MvPolynomial (Fin 2) ℚ) AQField d = algebraMap _ AQField p ∧
      atRank N p = y * atRank N d

/-- The exponent of `s = q ^ (1/N)` that cancels the fractional powers in the invariant of
`sl_N`: twice the sum over the pairs of components of linking number times the sizes of the two
colours. -/
def linkingCorrection {k : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (A : Fin k → YoungDiagram) : ℤ :=
  2 * ∑ i, ∑ j, if i < j then L.linkingNumber i j * (A i).card * (A j).card else 0

/-- The function `W` gives, for every tuple `A` of partitions, one for each component, the
unreduced framing-independent HOMFLY-PT invariant `W_A(L; q, t) ∈ ℚ(q^(1/2), t^(1/2))` of the
link `L` coloured by `A`, in the normalisation of Liu and Peng: the element that, at `t = q ^ N`
for every sufficiently large `N`, is the quantum invariant of `sl_N` of `L` with framing zero on
every component, the component `α` coloured by the irreducible module of highest weight `A α`,
times `q ^ ((1/N) ∑ lk(K_α, K_β) |A α| |A β|)`, the sum over the pairs `α < β`; this is the
invariant of `gl_N` corrected by the twists of the writhes.

See more: liu-peng-proof-labastida-marino p.9
See more: liu-peng-proof-labastida-marino p.10
Convention: `a` is `t^(1/2)` and `q` of `ℚ(a, q)` is the source's `q^(1/2)`; at rank `N` the variable `s` of `ℚ(s)` is the source's `q^(1/(2N))`; the writhe factor of the source is the change to framing zero; links lie in `ℝ³`, and `N` is large, which determines `W`. -/
def IsColouredHomfly {k : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (W : (Fin k → YoungDiagram) → AQField) : Prop :=
  ∀ A : Fin k → YoungDiagram, ∀ᶠ n : ℕ in Filter.atTop, ∃ y : RatFunc ℚ,
    QuantumInvariant.IsLinkValue (CartanDatum.typeA n)
        (Units.mk0 RatFunc.X RatFunc.X_ne_zero) ⟨L.toSphere, fun _ => 0⟩
        (fun i j => ((A i).rowLen j : ℤ) - (A i).rowLen ((j : ℕ) + 1)) y ∧
      HasValueAtRank (n + 1) (W A) (RatFunc.X ^ linkingCorrection L A * y)

end Homfly
