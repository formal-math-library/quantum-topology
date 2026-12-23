import Canon.Analysis.BorelSummation
import Canon.ColoredJones.KnotFunction
import Canon.EulerStructure.ChargeChernClass
import Canon.EulerStructure.Opposite
import Canon.EulerStructure.Smooth
import Canon.GukovManolescu.Expansion
import Canon.GukovManolescu.QSeries
import Canon.Knot.Hyperbolic
import Canon.Knot.Torus
import Canon.Manifold.LinkingForm
import Canon.MelvinMorton.RozanskyExpansion
import Canon.QHolonomic.RecurrencePolynomial
import Canon.WRT.Invariant
import Mathlib.Algebra.Squarefree.Basic

/-!
# The two-variable series of a knot

Gukov and Manolescu expect a two-variable series `F_K(x, q)` for every knot `K` of the 3-sphere.  It
has no definition in general and is described by properties, which are collected here.

## Main definitions

* `FurtherTheorems.KnotSurgeryConjecture.IsTwoVariableSeries K F`: the series `F` has the properties
  of `F_K`.
-/

open AlgebraicTopology Asymptotics Filter GukovManolescu LaurentPolynomial
open scoped ContDiff LaurentPolynomial Manifold Topology

namespace FurtherTheorems.KnotSurgeryConjecture

/-- The series `f` has at `q = e^h` the asymptotic expansion `∑ a_j h^j` as `h → 0` from below, **up
to half-odd powers** of `-h`, of which finitely many may be negative: `f` converges at `q = e^h` for
all negative `h` near `0`, and there are real numbers `b_i`, `i ≥ -l`, such that with `h = -s²`,
`s > 0`, for every `n` the difference of `f(e^h)` and `∑_{j<n} a_j h^j + ∑_{i<n} b_i s^{2i+1}` is
`O(hⁿ)`. -/
def HasHalfPowerExpansion (f : HahnSeries ℚ ℚ) (a : ℕ → ℝ) : Prop :=
  (∀ᶠ h in 𝓝[<] (0 : ℝ), Summable fun e : ℚ => (f.coeff e : ℝ) * Real.exp ((e : ℝ) * h)) ∧
    ∃ (l : ℕ) (b : ℕ → ℝ), ∀ n : ℕ,
      (fun s : ℝ => evalExp f (-s ^ 2) - ∑ j ∈ Finset.range n, a j * (-s ^ 2) ^ j -
        ∑ j ∈ Finset.range (n + l), b j * s ^ (2 * (j - l : ℤ) + 1)) =O[𝓝[>] 0] fun s => s ^ (2 * n)

/-- The series `f` is the **resummation** of `∑ a_j h^j` at `q = e^h`: it has this asymptotic
expansion as `h → 0` from below, and it is the Borel sum whenever a series in `q` is.  That is, if
the values at `q = e^h` of a series `g` that converges for `0 < |q| < 1` are the Borel sums at `h`,
for all negative `h` near `0`, then `f = g`. -/
def IsResummation (f : HahnSeries ℚ ℚ) (a : ℕ → ℝ) : Prop :=
  HasExpExpansion f a ∧ ∀ g, ConvergesInUnitDisc g →
    (∀ᶠ h : ℝ in 𝓝[<] 0, (PowerSeries.mk fun j => (a j : ℂ)).HasBorelSum h (evalExp g h)) → f = g

/-- The series `F = ∑_k F_k(q) x^{k/2}` has the properties that Gukov and Manolescu expect of the
**two-variable series `F_K(x, q)`** of the knot `K`:

* it is `½ ∑ f_m(q) (x^{m/2} - x^{-m/2})`, the sum over the odd `m ≥ 1`, where the `f_m` are Laurent
  series with integer coefficients, up to one power of `2` and one rational power of `q`;
* the recurrence polynomial of the coloured Jones polynomials of `K`, the quantum A-polynomial,
  kills it;
* for torus knots and hyperbolic knots it is, coefficient by coefficient in `x`, the Borel
  resummation of the expansion of Melvin, Morton and Rozansky, which is
  `(x^{1/2} - x^{-1/2}) ∑ P_j(x) Δ(x)^{-(2j+1)} h^j`, where each rational function of `x` is
  replaced by its balanced expansion; so as `q → 1` it tends to the balanced expansion of
  `(x^{1/2} - x^{-1/2}) / Δ(x)`;
* for the other knots, the satellites, it has this expansion up to half-odd powers of `-h`; with
  powers of `h` alone the surgery formula fails for the sum of two positive trefoils, for series whose coefficients have limits as `q → 1`, see
  `GukovManolescu.TrefoilSum.surgery_formula_false`.

See more: gukov-manolescu-two-variable-series p.6; gukov-manolescu-two-variable-series p.5
See more: gukov-manolescu-two-variable-series p.41
Convention: the source defines `F_K` where the complement is plumbed, and conjectures it for every knot. These are the properties that it then expects; the series of the plumbing is `PlumbedSurgery.knotSeries`, and for the trefoil it is the only one that has them (proved). For satellites the expansion is asked only up to half-odd powers of `-h`: with powers of `h` alone the source's surgery formula, as we read and formalise it, fails in Lean, for the sum of two positive trefoils, for series whose coefficients have limits as `q → 1` (proved). `F` is the Borel sum whenever a series in `q` is; for some knots none is (proved). Expansions are asymptotic, from `h < 0`; the properties are those of the source's conjectures and need not determine the series. -/
structure IsTwoVariableSeries
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (F : ℤ → HahnSeries ℚ ℚ) : Prop where
  /-- The series is made of integral series `f_m`, `m ≥ 1` odd, up to one monomial. -/
  integral : ∃ (c : ℕ) (δ : ℚ) (f : ℤ → HahnSeries ℚ ℚ), F = antisymmetrization f ∧
    ∀ m, Odd m → 0 < m → IsTwoPowerIntegral c δ (f m)
  /-- Every recurrence polynomial of the coloured Jones polynomials kills the series. -/
  killed : ∀ (t : ℚ[T;T⁻¹]ˣ) (J : ℤ → ℚ[T;T⁻¹]) (α : Polynomial (Polynomial ℚ[T;T⁻¹])),
    (t : ℚ[T;T⁻¹]) = T 1 →
    ColoredJones.IsJonesFunction K (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n)) →
    QHolonomic.IsRecurrencePolynomial t J α → ∀ k, operatorAction α F k = 0
  /-- The series of a torus knot or a hyperbolic knot is the Borel resummation of the expansion of
  Melvin, Morton and Rozansky. -/
  resummation : ((∃ p q h, (Knot.torusKnot p q h).IsotopicB K) ∨ K.IsHyperbolic) →
    ∀ (Δ : ℤ[T;T⁻¹]) (P : ℕ → ℚ[T;T⁻¹]), MelvinMorton.IsRozanskyExpansion K Δ P →
      ∀ k, IsResummation (F k) fun j => boundaryCoeff Δ P j k
  /-- The series of any knot has this expansion up to half-odd powers. -/
  expansion : ∀ (Δ : ℤ[T;T⁻¹]) (P : ℕ → ℚ[T;T⁻¹]), MelvinMorton.IsRozanskyExpansion K Δ P →
    ∀ k, HasHalfPowerExpansion (F k) fun j => boundaryCoeff Δ P j k

/-- The series `f` has the **radial limit** `z` at the root of unity `q = e^{2πi/k}`: it converges
for `0 < |q| < 1`, and its value at `q = e^{2πi/k - t}` tends to `z` as `t → 0` from above. -/
def HasRadialLimit (f : HahnSeries ℚ ℚ) (k : ℕ) (z : ℂ) : Prop :=
  ConvergesInUnitDisc f ∧
    Tendsto (fun t : ℝ => evalExp f (2 * Real.pi * Complex.I / k - t : ℂ)) (𝓝[>] 0) (𝓝 z)

/-- The number that Gukov, Pei, Putrov and Vafa form from values `R b` at `q = e^{2πi/k}`, for
`k ≥ 2`: the sum of `e^{2πi k lk(x, x)} e^{2πi lk(x, c b)} R b` over all `x` in the finite group `H`
and all `b` in the finite set `S`, divided by `2 (q^{1/2} - q^{-1/2}) |H|^{1/2}`. -/
noncomputable def radialSum {H S : Type} (lk : H → H → ℚ) (c : S → H) (k : ℕ) (R : S → ℂ) : ℂ :=
  (∑ᶠ (x) (b), Complex.exp (2 * Real.pi * Complex.I * (k * lk x x + lk x (c b) : ℚ)) * R b) /
    (2 * (Complex.exp (Real.pi * Complex.I / k) - Complex.exp (-(Real.pi * Complex.I / k))) *
      (√(Nat.card H : ℝ) : ℝ))

open Manifold in
/-- The series `Z a`, one for each class `a` of spinᶜ structures under conjugation of the oriented
rational homology sphere `(M, o)`, have the properties that Gukov, Pei, Putrov and Vafa expect of
the **q-series `Ẑ_a(q)`** of `M`, also called homological blocks:

* each lies in `2^{-c} q^Δ ℤ[[q]]`, with one `c ≥ 0` for all and a rational `Δ` for each;
* they converge for `|q| < 1`, and for infinitely many `k` all of them have radial limits `Ẑ_σ` at
  `q = e^{2πi/k}` that recover the invariant `τ_k` of Witten, Reshetikhin and Turaev: it is
  `∑ e^{2πi k lk(x, x)} e^{2πi lk(x, c₁(σ))} Ẑ_σ / (2 (q^{1/2} - q^{-1/2}) |H|^{1/2})`, the sum over
  all `x` in `H = H₁(M; ℤ)` and all spinᶜ structures `σ`, where `lk` is the linking form.

The spinᶜ structures enter as smooth Euler structures.  These are the isomorphism classes of
Hermitian rank two bundles with Clifford multiplication, by
`Checks.SeibergWitten.SpincStructure.existsUnique_equiv_smoothEulerStructure`, and
conjugation is that of bundles, by
`Checks.SeibergWitten.SpincStructure.eulerStructure_eq_conj_iff`.

See more: gukov-manolescu-two-variable-series p.10; gukov-manolescu-two-variable-series p.3; murakami-proof-conjecture-gukov p.3
Convention: spinᶜ structures are smooth Euler structures; the source's double sum over the orbits of conjugation, weighted by the orders of the stabilisers, is written as the sum over all elements, half of which it is; its `lk(a, b)` is `lk(a, c₁(b))`, and `τ_k(S³) = 1`; the properties are those of a conjecture and do not determine the series. -/
structure IsHomologicalBlocks {M : Type} [TopologicalSpace M] [TopologicalSpace.MetrizableSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M)
    (Z : Quot (fun σ σ' : SmoothEulerStructure (𝓡 3) M => ∃ v w,
      Quotient.mk (SmoothEulerStructure.relativeVectorFieldSetoid (𝓡 3) M) v = σ ∧
      Quotient.mk (SmoothEulerStructure.relativeVectorFieldSetoid (𝓡 3) M) w = σ' ∧
      ∀ x : M, w.1 x = -v.1 x) → HahnSeries ℚ ℚ) :
    Prop where
  /-- The coefficients are integral up to one power of `2` and a power of `q`. -/
  integral : ∃ c : ℕ, ∀ a, ∃ Δ : ℚ, IsTwoPowerIntegral c Δ (Z a)
  /-- Radial limits recover the invariant of Witten, Reshetikhin and Turaev. -/
  radialLimit :
    ∃ (lk : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M) →
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M) → ℚ)
      (c : SmoothEulerStructure (𝓡 3) M → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)),
      (∀ x y, Manifold.IsLinkingValue o x y (lk x y : AddCircle (1 : ℚ))) ∧
      (∀ σ, FurtherTheory.IsEulerChernClass o σ (c σ)) ∧
      {k : ℕ | ∃ (u : ℂˣ) (R : SmoothEulerStructure (𝓡 3) M → ℂ),
        (u : ℂ) = -Complex.exp (Real.pi * Complex.I / (2 * k)) ∧
        (∀ σ, HasRadialLimit (Z (Quot.mk _ σ)) k (R σ)) ∧
        WRT.IsValue k u M o (radialSum lk c k R)}.Infinite

end FurtherTheorems.KnotSurgeryConjecture
