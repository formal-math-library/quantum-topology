import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.Separable

universe u

open Polynomial

/-- A field `k` is *Hilbertian* if for every finite collection of irreducible polynomials
`f₁, …, fₙ ∈ k[t, x]` that are separable in `x` (of positive degree in `x`, and separable as
polynomials in `x` over `k(t)`), there are infinitely many `a ∈ k` such that the specialisations
`f₁(a, x), …, fₙ(a, x) ∈ k[x]` are all irreducible.

Here `k[t, x]` is `k[X][X]` (inner variable `t`, outer variable `x`) and the specialisation at
`t = a` is `f.map (Polynomial.evalRingHom a)`. Global fields are Hilbertian.

Original citation: Poonen, Rational Points on Varieties.
See more: Fehm and Javanpeykar, Hilbert properties of varieties, arXiv:2511.18431, Definition 1.8;
Proposition 1.11; Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group (2019 draft).
Catalogue: nt-def-hilbertian-field. -/
class IsHilbertian (k : Type u) [Field k] : Prop where
  /-- For every finite set `s` of irreducible polynomials in `k[t, x]`, each of positive
  `x`-degree and separable in `x` over `k(t)`, the set of `a ∈ k` at which every specialisation
  `f(a, x)` is irreducible in `k[x]` is infinite.

  Original citation: Poonen, Rational Points on Varieties.
  See more: Fehm and Javanpeykar, Hilbert properties of varieties, arXiv:2511.18431, Definition 1.8;
  Proposition 1.11; Colliot-Thélène and Skorobogatov, The Brauer–Grothendieck group (2019 draft).
  Catalogue: nt-def-hilbertian-field. -/
  infinite_setOf_irreducible_map : ∀ s : Finset k[X][X],
    (∀ f ∈ s, Irreducible f ∧ 0 < f.natDegree ∧
      (f.map (algebraMap k[X] (RatFunc k))).Separable) →
    {a : k | ∀ f ∈ s, Irreducible (f.map (evalRingHom a))}.Infinite
