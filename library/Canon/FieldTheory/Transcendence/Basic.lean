import Canon.FieldTheory.Extension.Elementary
import Canon.Algebra.Polynomial.Elementary
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Separable
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.PowerSeries.Basic

noncomputable section

open scoped RatFunc

universe u v w

/-- **Rational function field `k(t_σ)`.** For a field `k` and a type `σ` of indeterminates, the
field of fractions of the polynomial ring `k[t_σ]`; `MvRatFunc (Fin n) k` is
`k(t_1,…,t_n) = Frac k[t_1,…,t_n]`. With `σ` empty it is `Frac k = k`. Mathlib's one-variable
`RatFunc k` is a different, isomorphic model of `MvRatFunc Unit k`.
Original citation: Poonen (2017), Rational points on varieties.
See more: Wikipedia, Rational function; Sharifi, Abstract Algebra, Terminology 6.9.2.
See more: shoup-computational-intro, §16.2, unnumbered (p. 429–430, prose, 'Function fields').
Catalogue: nt-def-field-of-rational-functions. -/
abbrev MvRatFunc (σ : Type u) (k : Type v) [Field k] : Type (max u v) :=
  FractionRing (MvPolynomial σ k)

namespace Algebra

variable (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]

/-- **Separably generated field extension.** A field extension `K/k`, not necessarily algebraic,
is separable (separably generated) if there is an algebraically independent subset `S ⊆ K` such
that `K` is a separable algebraic extension of `k(S)`; `S` is then a separating transcendence
basis. `S` may be infinite (a standard treatment writes `T_1,…,T_m`). An
algebraic extension is separably generated iff it is separable, with `S = ∅`.
Original citation: Milne (2013), Lectures on Étale Cohomology, §15.
See more: Stacks Project, Tag 030O.
Catalogue: nt-def-separably-generated-field-extension. -/
def IsSeparablyGenerated : Prop :=
  ∃ S : Set K, AlgebraicIndependent k ((↑) : S → K) ∧
    Algebra.IsSeparable (IntermediateField.adjoin k S) K

/-- **Function field in `n` variables.** `K` is a function field in `n` variables over `k` if `K`
is finitely generated as a field over `k` (`Algebra.EssFiniteType k K`, Mathlib's form of
`(⊤ : IntermediateField k K).FG`, see `IntermediateField.fg_top_iff`) and has transcendence
degree `n` over `k`. For `n = 0` these are exactly the finite extensions of `k`.
Original citation: Milne (2013), Lectures on Étale Cohomology, §13.
See more: Wikipedia, Algebraic function field; Clark, Algebraic Curves: An Algebraic Approach.
Original citation: Milne (2017), Modular Functions and Modular Forms (Elliptic Modular Curves), p. 94.
See more: Wikipedia, Algebraic function field; Clark, Algebraic Curves: An Algebraic Approach.
Catalogue: nt-def-function-field-of-transcendence-degree-n. -/
def IsFunctionFieldOfTrdeg (n : ℕ) : Prop :=
  Algebra.EssFiniteType k K ∧ Algebra.trdeg k K = n

end Algebra

/-- **Global function field.** A field `K` is a global function field if it is a finite extension
of `𝔽_p(t)` for some prime `p`: there are a prime `p` and an embedding `𝔽_p(t) → K` (an
`Algebra (RatFunc (ZMod p)) K`) making `K` a function field over `𝔽_p` in Mathlib's sense
(`FunctionField (ZMod p) K`, i.e. `FiniteDimensional 𝔽_p(t) K`). Finite fields and fields of
characteristic `0` are not global function fields.
Original citation: Poonen (2017), Rational points on varieties, §1.1.3.
See more: Sharifi, Algebraic Number Theory, Definition 5.1.1.
See more: sutherland-18785, §1.1, unnumbered.
Catalogue: nt-def-global-function-field. -/
def GlobalFunctionField (K : Type w) [Field K] : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Algebra (RatFunc (ZMod p)) K), FunctionField (ZMod p) K

end
