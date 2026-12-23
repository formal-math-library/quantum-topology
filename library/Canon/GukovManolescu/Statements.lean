import Canon.Analysis.BorelSummation
import Canon.Braid.Homogeneous
import Canon.ChernSimons.UnitaryPlumbing
import Canon.ColoredJones.KnotFunction
import Canon.EulerStructure.Charge
import Canon.FoamCategories.Kirby.FramedTube
import Canon.GukovManolescu.Expansion
import Canon.GukovManolescu.KnotSurgery
import Canon.GukovManolescu.PlumbedComplement
import Canon.GukovManolescu.QSeries
import Canon.GukovManolescu.Zhat
import Canon.Knot.Torus
import Canon.MelvinMorton.RozanskyExpansion
import Canon.QHolonomic.RecurrencePolynomial

/-!
# Gukov–Manolescu series of knots: statements

Gukov and Manolescu conjectured a two-variable series `F_K(x, q)` for every knot `K` of the
3-sphere, equal at `q = e^h` to the large colour expansion of the coloured Jones polynomials and
killed by the quantum A-polynomial, and conjectured that its Laplace transforms give the
q-series of the surgeries on `K`; they proved this for negative definite plumbed knots, and Park
constructed the series for homogeneous braid knots.

Throughout, the series is `½ ∑_{m ≥ 1 odd} f_m(q) (x^{m/2} - x^{-m/2})`, given by
`GukovManolescu.antisymmetrization f` at each power `x^{k/2}`; each `f_m` is a series in rational
powers of `q`; `P` is the sequence of Melvin–Morton–Rozansky polynomials, whose value at a power
of `x` is `GukovManolescu.boundaryCoeff`; and the coloured Jones function and its recurrence
polynomial are written in `T = q^{1/2}`, with `n ↦ q^n` for multiplication by `x`.
-/

open scoped Manifold ContDiff LaurentPolynomial Topology

open LaurentPolynomial

namespace GukovManolescu

/-- **The integral two-variable series of a knot** (conjecture of Gukov and Manolescu).  Where the
large colour expansion of a knot has a Borel resummation that is a series in `q`, this is the claim
of the source, that the resummation has integral coefficients up to a monomial:
`AdditionalLemmas.KnotSeries.exists_isBorelResummation_iff`.  The source claims that every knot has such
a resummation.  That fails in Lean for the mirror image of `5₂`, whatever the rays:
`GukovManolescu.not_forall_exists_borelResummation` shows this for the claim as we read it, and
`FurtherNotions.BorelRay.not_exists_series_ray` for the same claim with the series `f_m` used here.

In detail, a knot `K` of the 3-sphere has exactly one normalised Alexander polynomial `Δ` and
exactly one sequence of Melvin–Morton–Rozansky polynomials `P`.  The conjecture: there are an
integer `c ≥ 0`, a rational number `d` and, for every odd `m ≥ 1`, a series
`f_m ∈ 2^{-c} q^d ℤ((q))` that converges for `0 < |q| < 1`, such that the coefficient `f_m / 2` of
`½ ∑ f_m (x^{m/2} - x^{-m/2})` at `x^{m/2}` has at `q = e^h`, `h → 0` from below, the asymptotic
expansion `a_m(h)` given by the coefficient of `x^{m/2}` in the balanced expansion of
`(x^{1/2} - x^{-1/2}) ∑ P_k(x) Δ(x)^{-(2k+1)} h^k`; and such that `f_m / 2` is the Borel resummation
of `a_m(h)` whenever a series in `q` is: if the values at `q = e^h`, for small `h < 0`, of a series
`g` that converges for `0 < |q| < 1` are the means of the Borel sums of `a_m(h)` along the
directions on either side of `h`, then `f_m / 2 = g`.

Torus knots have such a `g` for every `m`, namely a monomial or `0`
(`FurtherNotions.BorelRay.torusKnot_lateralBorelSum`), and the knot `5₂` has a partial theta series for
`m = 1` (`FurtherNotions.BorelRay.exists_knot_lateralBorelSum`).  The expansion alone leaves each `f_m`
free: the series `∑ (-1)^n q^(n²)`, `n ∈ ℤ`, vanishes to all orders at `h = 0`
(`FurtherTheorems.KnotSurgeryConjecture.hasExpExpansion_flatSeries`).

Catalogue: qt-thm-w-gukovmanolescu-conjecture-existence-of-an-integr
First proved or stated (we believe): Gukov, Manolescu (2019), A two-variable series for knot complements.
See more: gukov-manolescu-two-variable-series p.6
Convention: the last clause is the Borel resummation of the cited page, in the form that holds: `f_m / 2` is the mean of the Borel sums on either side of `h < 0` whenever some series in `q` is. No ray serves every knot (proved), so in general only the asymptotic expansion is left. The source resums the series in `h` by Borel's method and names no ray; the asymptotic expansions of the values at `q = e^h` from `h < 0` leave every `f_m` free up to series that vanish to all orders at `h = 0`; `q^d` is `e^{d h}`. -/
theorem exists_series_hasExpExpansion
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃! Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) ∧
    ∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ →
      (∃! P : ℕ → ℚ[T;T⁻¹], MelvinMorton.IsRozanskyExpansion K Δ P) ∧
      ∀ P : ℕ → ℚ[T;T⁻¹], MelvinMorton.IsRozanskyExpansion K Δ P →
        ∃ (c : ℕ) (d : ℚ) (f : ℤ → HahnSeries ℚ ℚ), ∀ m : ℤ, Odd m → 0 < m →
          IsTwoPowerIntegral c d (f m) ∧ ConvergesInUnitDisc (f m) ∧
          HasExpExpansion (antisymmetrization f m) (fun k => boundaryCoeff Δ P k m) ∧
          ∀ g : HahnSeries ℚ ℚ, ConvergesInUnitDisc g →
            (∀ᶠ h : ℝ in 𝓝[<] 0, ∃ s₁ s₂ : ℂ,
              (PowerSeries.mk fun k => (boundaryCoeff Δ P k m : ℂ)).HasUpperLateralBorelSum h s₁ ∧
              (PowerSeries.mk fun k => (boundaryCoeff Δ P k m : ℂ)).HasLowerLateralBorelSum h s₂ ∧
              (evalExp g h : ℂ) = (s₁ + s₂) / 2) →
            antisymmetrization f m = g :=
  sorry

/-- **The quantum A-polynomial conjecture of Gukov and Manolescu.**  A knot `K` of the 3-sphere has
a series `½ ∑ f_m (x^{m/2} - x^{-m/2})`, `m ≥ 1` odd, with the large colour expansion of `K`, that
is killed by every recurrence polynomial of its coloured Jones function.

In detail, `K` has exactly one normalised Alexander polynomial, exactly one sequence of
Melvin–Morton–Rozansky polynomials, a coloured Jones function with value `[n]` on the unknot, and
that function has a recurrence polynomial.  There are `f_m ∈ 2^{-c} q^d ℤ((q))`, with one `c` and
one `d`, such that `f_m(e^h) / 2` has the asymptotic expansion given by the coefficient at `x^{m/2}`
of the balanced expansion of `(x^{1/2} - x^{-1/2}) ∑ P_r(x) Δ(x)^{-(2r+1)} h^r`, and such that every
recurrence polynomial kills `½ ∑ f_m (x^{m/2} - x^{-m/2})`.  All the recurrence polynomials of one
function kill the same series (`GukovManolescu.operatorAction_eq_zero_iff`), and the quantum
A-polynomial with integral coefficients is one of them
(`QHolonomic.IsIntegralRecurrencePolynomial.map_laurent`).

For the mirror image of `5₂` no series in `q` is the Borel resummation, whatever the rays
(`FurtherNotions.BorelRay.not_exists_series_ray`).  The expansion alone leaves each `f_m` free: the
series `∑ (-1)^n q^(n²)`, `n ∈ ℤ`, vanishes to all orders at `h = 0`
(`FurtherTheorems.KnotSurgeryConjecture.hasExpExpansion_flatSeries`).

Catalogue: qt-thm-w-gukovmanolescu-series-is-killed-by-the-quantum-a
First proved or stated (we believe): Gukov, Manolescu (2019), A two-variable series for knot complements.
See more: gukov-manolescu-two-variable-series p.6
Convention: `t = T = q^{1/2}`; the recurrence polynomial has coefficients in `ℚ[T, T⁻¹]` and is unique up to units, which do not affect annihilation; the expansion is taken from `h < 0`, where series in `q` converge; for some knots no series in `q` is a Borel sum (proved), so any series with the expansion serves, which leaves each `f_m` free up to series that vanish to all orders at `h = 0`. -/
theorem exists_series_operatorAction_eq_zero
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (t : ℚ[T;T⁻¹]ˣ) (ht : (t : ℚ[T;T⁻¹]) = T 1) :
    (∃! Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) ∧
    (∃ J : ℤ → ℚ[T;T⁻¹],
      ColoredJones.IsJonesFunction K (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n))) ∧
    (∀ J : ℤ → ℚ[T;T⁻¹],
      ColoredJones.IsJonesFunction K (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n)) →
      ∃ α : Polynomial (Polynomial ℚ[T;T⁻¹]), QHolonomic.IsRecurrencePolynomial t J α) ∧
    ∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ →
      (∃! P : ℕ → ℚ[T;T⁻¹], MelvinMorton.IsRozanskyExpansion K Δ P) ∧
      ∀ P : ℕ → ℚ[T;T⁻¹], MelvinMorton.IsRozanskyExpansion K Δ P →
        ∃ (c : ℕ) (d : ℚ) (f : ℤ → HahnSeries ℚ ℚ),
          (∀ m : ℤ, Odd m → 0 < m →
            IsTwoPowerIntegral c d (f m) ∧
            HasExpExpansion ((1 / 2 : ℚ) • f m) (fun r => boundaryCoeff Δ P r m)) ∧
          ∀ (J : ℤ → ℚ[T;T⁻¹]) (α : Polynomial (Polynomial ℚ[T;T⁻¹])),
            ColoredJones.IsJonesFunction K
              (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n)) →
            QHolonomic.IsRecurrencePolynomial t J α →
              ∀ k : ℤ, operatorAction α (antisymmetrization f) k = 0 :=
  sorry

/-- **`F_K` recovers the Melvin–Morton–Rozansky expansion** (conjecture of Gukov and Manolescu).
A knot `K` of the 3-sphere has a series `F = ½ ∑ f_m (x^{m/2} - x^{-m/2})`, `m ≥ 1` odd, that is
killed by every recurrence polynomial of its coloured Jones function and has the large colour
expansion of `K` at `q = e^h`.  This `F` is the Borel resummation of the expansion whenever that is
a series in `q` with integral coefficients, as the source conjectures it to be.

In detail, `K` has exactly one normalised Alexander polynomial, exactly one sequence of
Melvin–Morton–Rozansky polynomials, and a coloured Jones function, which is a constant times
`(q^{n/2} - q^{-n/2}) J_K(n; q)`, see `FurtherNotions.ColouredJones.isJonesFunction_iff_forall_mul_eq`,
with a recurrence polynomial, which is, up to a factor in `x̂`, an operator of least order that
kills it, see `QHolonomic.isRecurrencePolynomial_iff_forall_eval`.  There are
`f_m ∈ 2^{-c} q^d ℤ((q))`, with one `c` and one `d`, converging for `0 < |q| < 1`, such that every
recurrence polynomial kills `F`; such that, for every integer `k`, the coefficient of `F` at
`x^{k/2}` has at `q = e^h`, `h → 0` from below, the asymptotic expansion `a_k(h)` given by the
balanced expansion of `(x^{1/2} - x^{-1/2}) ∑ P_r(x) Δ(x)^{-(2r+1)} h^r`; and such that `F = G` if
`G = ½ ∑ g_m (x^{m/2} - x^{-m/2})` is a series of this form, with its own `c` and `d`, and for small
`h < 0` the value of `g_m / 2` at `q = e^h` is the mean of the Borel sums of `a_m(h)` along the
directions on either side of `h`.

The series `G` exists for the knot just when every `a_m(h)` has a Borel resummation that is a series
in `q` and the claim of `GukovManolescu.exists_series_hasExpExpansion` is true for it, see
`AdditionalLemmas.KnotSeries.exists_isBorelResummation_iff`.  For the mirror image of `5₂` there is no
such `G`, whatever the rays (`FurtherNotions.BorelRay.not_exists_series_ray`).  All the recurrence
polynomials of the coloured Jones function kill the same series
(`GukovManolescu.operatorAction_eq_zero_iff`).

Catalogue: qt-thm-w-gukovmanolescu-conjecture-f-k-recovers-the-melvi
First proved or stated (we believe): Gukov, Manolescu (2019), A two-variable series for knot complements.
See more: gukov-manolescu-two-variable-series p.6
Convention: `t = T = q^{1/2}`; the recurrence polynomial has coefficients in `ℚ[T, T⁻¹]` and is unique up to units, which do not affect annihilation; the expansion in `h` is asymptotic, from `h < 0`; for some knots no series in `q` is a Borel sum (proved), so this is asked where one is, with one `c` and one `d`; elsewhere any series with the expansion serves, which leaves each `f_m` free up to series that vanish to all orders at `h = 0`. -/
theorem exists_series_recovers_expansion
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (t : ℚ[T;T⁻¹]ˣ) (ht : (t : ℚ[T;T⁻¹]) = T 1) :
    (∃! Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) ∧
    (∃ J : ℤ → ℚ[T;T⁻¹],
      ColoredJones.IsJonesFunction K (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n))) ∧
    (∀ J : ℤ → ℚ[T;T⁻¹],
      ColoredJones.IsJonesFunction K (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n)) →
      ∃ α : Polynomial (Polynomial ℚ[T;T⁻¹]), QHolonomic.IsRecurrencePolynomial t J α) ∧
    ∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ →
      (∃! P : ℕ → ℚ[T;T⁻¹], MelvinMorton.IsRozanskyExpansion K Δ P) ∧
      ∀ P : ℕ → ℚ[T;T⁻¹], MelvinMorton.IsRozanskyExpansion K Δ P →
        ∃ (c : ℕ) (d : ℚ) (f : ℤ → HahnSeries ℚ ℚ),
          (∀ m : ℤ, Odd m → 0 < m →
            IsTwoPowerIntegral c d (f m) ∧ ConvergesInUnitDisc (f m)) ∧
          (∀ (J : ℤ → ℚ[T;T⁻¹]) (α : Polynomial (Polynomial ℚ[T;T⁻¹])),
            ColoredJones.IsJonesFunction K
              (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n)) →
            QHolonomic.IsRecurrencePolynomial t J α →
              ∀ k : ℤ, operatorAction α (antisymmetrization f) k = 0) ∧
          (∀ k : ℤ, HasExpExpansion (antisymmetrization f k) (fun r => boundaryCoeff Δ P r k)) ∧
          ∀ (c' : ℕ) (d' : ℚ) (g : ℤ → HahnSeries ℚ ℚ),
            (∀ m : ℤ, Odd m → 0 < m →
              IsTwoPowerIntegral c' d' (g m) ∧ ConvergesInUnitDisc (g m) ∧
              ∀ᶠ h : ℝ in 𝓝[<] 0, ∃ s₁ s₂ : ℂ,
                (PowerSeries.mk fun r => (boundaryCoeff Δ P r m : ℂ)).HasUpperLateralBorelSum h s₁ ∧
                (PowerSeries.mk fun r => (boundaryCoeff Δ P r m : ℂ)).HasLowerLateralBorelSum h s₂ ∧
                (evalExp (antisymmetrization g m) h : ℂ) = (s₁ + s₂) / 2) →
            antisymmetrization f = antisymmetrization g :=
  sorry

/-- **The series of a homogeneous braid knot** (Park).  Let a knot `K` of the 3-sphere be
isotopic to a closure `K₀` of the braid of a homogeneous word `w`.  It has exactly one normalised
Alexander polynomial, exactly one sequence of Melvin–Morton–Rozansky polynomials and a coloured
Jones function, with a recurrence polynomial; and there are `f_m ∈ 2^{-c} q^d ℤ[q, q⁻¹]`, `m ≥ 1`
odd, with one `c` and one `d`, such that `F = ½ ∑ f_m (x^{m/2} - x^{-m/2})` agrees at `q = e^h`
with the balanced expansion of `(x^{1/2} - x^{-1/2}) ∑ P_r(x) Δ(x)^{-(2r+1)} h^r`, coefficient by
coefficient in `x`, and is killed by every recurrence polynomial of the coloured Jones function.

As in Park's proof each `f_m` has finitely many terms, so `q = e^h` can be substituted in it term by
term, `FurtherNotions.GukovManolescu.expansion_eq_sum`, and the expansion in `h` determines `f_m`,
`FurtherNotions.GukovManolescu.eq_of_hasExpExpansion`.  With infinitely many terms it would leave `f_m`
free up to series that vanish to all orders at `h = 0`, such as that of
`FurtherTheorems.KnotSurgeryConjecture.hasExpExpansion_flatSeries`, and every knot would have such
`f_m`, by `GukovManolescu.exists_series_recovers_expansion`.  Recurrence polynomials of one function
differ by units, `QHolonomic.IsRecurrencePolynomial.exists_unit_mul_laurent`, and kill the same
series, `GukovManolescu.operatorAction_eq_zero_iff`.

Park's theorem is the expansion alone, for positive braid knots.  The claim here goes further in two
ways: the word need only be homogeneous, and the annihilation, in his paper a conjecture apart, is
asserted as well.

Catalogue: qt-thm-w-gukovmanolescu-series-for-homogeneous-braid-knot
Convention: `q = e^h` is substituted for `h < 0` and read as an asymptotic expansion at `0`, which for finitely many terms is the Taylor series; `t = T = q^{1/2}`, the recurrence polynomial has coefficients in `ℚ[T, T⁻¹]` and is unique up to units, which do not affect annihilation.
First proved or stated (we believe): Park (2021), Inverted state sums, inverted Habiro series, and indefinite theta functions. -/
theorem exists_series_of_isHomogeneous
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (m : ℕ) (w : List (Fin (m - 1) × Bool))
    (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (hw : Braid.IsHomogeneous w)
    (hK₀ : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K₀)
    (hK : K₀.toSphere.IsotopicB K)
    (t : ℚ[T;T⁻¹]ˣ) (ht : (t : ℚ[T;T⁻¹]) = T 1) :
    (∃! Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) ∧
    (∃ J : ℤ → ℚ[T;T⁻¹],
      ColoredJones.IsJonesFunction K (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n))) ∧
    (∀ J : ℤ → ℚ[T;T⁻¹],
      ColoredJones.IsJonesFunction K (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n)) →
      ∃ α : Polynomial (Polynomial ℚ[T;T⁻¹]), QHolonomic.IsRecurrencePolynomial t J α) ∧
    ∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ →
      (∃! P : ℕ → ℚ[T;T⁻¹], MelvinMorton.IsRozanskyExpansion K Δ P) ∧
      ∀ P : ℕ → ℚ[T;T⁻¹], MelvinMorton.IsRozanskyExpansion K Δ P →
        ∃ (c : ℕ) (d : ℚ) (f : ℤ → HahnSeries ℚ ℚ),
          (∀ j : ℤ, Odd j → 0 < j → IsTwoPowerIntegral c d (f j) ∧ (f j).support.Finite) ∧
          (∀ k : ℤ, HasExpExpansion (antisymmetrization f k) (fun r => boundaryCoeff Δ P r k)) ∧
          ∀ (J : ℤ → ℚ[T;T⁻¹]) (α : Polynomial (Polynomial ℚ[T;T⁻¹])),
            ColoredJones.IsJonesFunction K
              (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n)) →
            QHolonomic.IsRecurrencePolynomial t J α →
              ∀ k : ℤ, operatorAction α (antisymmetrization f) k = 0 :=
  sorry

/-- **The series of a negative definite plumbed knot** (Gukov–Manolescu).  Let `K` be the plumbed
knot of a negative definite tree `Γ` at a vertex `v`: the plumbing of `Γ` is the 3-sphere, and `K`
is the fibre over `v`, that is, the knot of a distinguished leaf of weight `0` joined to `v`, with
its graph framing as framing number.  There are `f_m ∈ 2^{-c} q^d ℤ((q))`, `m ≥ 1` odd, with one
`c` and one `d`, such that `F = ½ ∑ f_m (x^{m/2} - x^{-m/2})` gives the q-series of surgeries: if a
chain attached at `v` keeps the tree negative definite and expands `p / r` less the framing number,
so that its tree is a plumbing of `S³_{p/r}(K)`, then the labels of the spinᶜ structures correspond
to the residues `b ∈ ℤ + (r-1)/2` modulo `p` in such a way that the q-series of a label is
`ε q^{e₀}` times the well defined transform `L^{(b)}_{p/r}` of `(x^{1/(2r)} - x^{-1/(2r)}) F`.  For
coprime `a, b ≥ 2` the positive torus knot `T(a, b)` is the plumbed knot of the centre of its
negative definite star-shaped graph, with graph framing `a b`; it has exactly one normalised
Alexander polynomial, exactly one sequence of Melvin–Morton–Rozansky polynomials and a coloured
Jones function with a recurrence polynomial, and one such series for this graph is moreover killed
by every recurrence polynomial and has at `q = e^h` the expansion given by the balanced expansion
of `(x^{1/2} - x^{-1/2}) ∑ P_j(x) Δ(x)^{-(2j+1)} h^j`.

That the tree with the chain is a plumbing of the surgery is proved in
`FurtherTheorems.PlumbedSurgery.exists_isPlumbingPresentation_attachChain`.  The conjectured recovery
is asserted for the torus knots with their graphs only, since, by an argument no one has checked, it can fail for some plumbed knot, on
paper the (5,36)-cable of `T(2,3)`: by `Checks.CableSeries.exists_plumbedKnot_not_hasExpExpansion` a
series that gives its surgeries has an `f_1` that diverges as `q` tends to `1` from below, and none
has expansions at `q = e^h` in all its coefficients.

Catalogue: qt-thm-w-gukovmanolescu-series-for-negative-definite-plum

Convention: `P j` is the source's `P_j / j!`; `t = T = q^(1/2)`; `p / r` is read from the Seifert framing, `S³_{p/r}(K)` being the tree with the chain; one `ε`, `e₀` for all labels; (2), (3), only conjectures, are for torus knots: else (3) may fail by an unchecked argument, `f₁` diverging for the `(5,36)`-cable of `T(2,3)`.
First proved or stated (we believe): Gukov, Manolescu (2019), A two-variable series for knot complements; Park (2021), Inverted state sums, inverted Habiro series, and indefinite theta functions. -/
theorem exists_series_of_isPlumbedKnot (t : ℚ[T;T⁻¹]ˣ) (ht : (t : ℚ[T;T⁻¹]) = T 1) :
    (∀ (s : ℕ) (Γ : Plumbing.Graph s) (v : Fin s)
      (K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (U : Knot.Tube K.toLink), Γ.IsNegativeDefinite → K.IsFramedBy U →
      FurtherTheory.IsPlumbedKnotComplement (Γ.attachChain v ![0]) (Fin.last s)
        (Manifold.sphereOrientation 3) U →
      ∃ (c : ℕ) (d : ℚ) (f : ℤ → HahnSeries ℚ ℚ),
        (∀ m : ℤ, Odd m → 0 < m → IsTwoPowerIntegral c d (f m)) ∧
        ∀ (p : ℤ) (r : ℕ), p ≠ 0 → 0 < r → IsCoprime p (r : ℤ) →
          ∀ (n : ℕ) (w : Fin (n + 1) → ℤ), (Γ.attachChain v w).IsNegativeDefinite →
            ChernSimons.IsSurgeryChain (p - r * K.framing 0) r (List.ofFn w) →
            ∃ (β : (Fin (s + (n + 1)) → ℤ) → ℚ) (ε : ℤˣ) (e₀ : ℚ),
              (∀ a, (Γ.attachChain v w).IsSpinCLabel a →
                ∃ i : ℤ, β a = i + ((r : ℚ) - 1) / 2) ∧
              (∀ a a', (Γ.attachChain v w).IsSpinCLabel a →
                (Γ.attachChain v w).IsSpinCLabel a' →
                ((∃ i : ℤ, β a - β a' = p * i) ↔ (Γ.attachChain v w).SameSpinCLabel a a')) ∧
              (∀ i : ℤ, ∃ a, (Γ.attachChain v w).IsSpinCLabel a ∧
                ∃ j : ℤ, β a = i + ((r : ℚ) - 1) / 2 + p * j) ∧
              ∀ a, (Γ.attachChain v w).IsSpinCLabel a →
                IsLaplaceDefined p r (β a) (surgerySeries r (antisymmetrization f)) ∧
                ∀ e : ℚ, (Γ.attachChain v w).zhatCoeff a e = ((ε : ℤ) : ℚ) *
                  laplaceCoeff p r (β a) (surgerySeries r (antisymmetrization f)) (e - e₀)) ∧
    ∀ (a b : ℕ), 2 ≤ a → 2 ≤ b → ∀ hab : Int.gcd (a : ℤ) (b : ℤ) = 1,
      ∃ (l₁ l₂ : ℕ) (k₁ : Fin (l₁ + 1) → ℤ) (k₂ : Fin (l₂ + 1) → ℤ)
        (Γ : Plumbing.Graph (1 + (l₁ + 1) + (l₂ + 1))) (v : Fin (1 + (l₁ + 1) + (l₂ + 1))),
        (∃ hlegs : Plumbing.IsTorusKnotLegs a b k₁ k₂,
          Γ.attachChain v ![-((a : ℤ) * b)] = Plumbing.twoLegGraph hlegs) ∧
        v = Fin.castAdd (l₂ + 1) (Fin.castAdd (l₁ + 1) (0 : Fin 1)) ∧
        Γ.IsNegativeDefinite ∧
        (∃ U : Knot.Tube (Knot.torusKnot a b hab),
          Knot.IntFramedLink.IsFramedBy ⟨Knot.torusKnot a b hab, fun _ => a * b⟩ U ∧
          FurtherTheory.IsPlumbedKnotComplement (Γ.attachChain v ![0])
            (Fin.last (1 + (l₁ + 1) + (l₂ + 1))) (Manifold.sphereOrientation 3) U) ∧
        (∃! Δ : ℤ[T;T⁻¹],
          Alexander.IsNormalizedAlexanderPolynomial (Knot.torusKnot a b hab).complement Δ) ∧
        (∃ J : ℤ → ℚ[T;T⁻¹], ColoredJones.IsJonesFunction (Knot.torusKnot a b hab)
          (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n))) ∧
        (∀ J : ℤ → ℚ[T;T⁻¹], ColoredJones.IsJonesFunction (Knot.torusKnot a b hab)
            (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n)) →
          ∃ α : Polynomial (Polynomial ℚ[T;T⁻¹]), QHolonomic.IsRecurrencePolynomial t J α) ∧
        ∀ Δ : ℤ[T;T⁻¹],
          Alexander.IsNormalizedAlexanderPolynomial (Knot.torusKnot a b hab).complement Δ →
          (∃! P : ℕ → ℚ[T;T⁻¹], MelvinMorton.IsRozanskyExpansion (Knot.torusKnot a b hab) Δ P) ∧
          ∀ P : ℕ → ℚ[T;T⁻¹],
            MelvinMorton.IsRozanskyExpansion (Knot.torusKnot a b hab) Δ P →
            ∃ (c : ℕ) (d : ℚ) (f : ℤ → HahnSeries ℚ ℚ),
              (∀ m : ℤ, Odd m → 0 < m → IsTwoPowerIntegral c d (f m)) ∧
              (∀ (J : ℤ → ℚ[T;T⁻¹]) (α : Polynomial (Polynomial ℚ[T;T⁻¹])),
                ColoredJones.IsJonesFunction (Knot.torusKnot a b hab)
                  (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n)) →
                QHolonomic.IsRecurrencePolynomial t J α →
                  ∀ k : ℤ, operatorAction α (antisymmetrization f) k = 0) ∧
              (∀ k : ℤ,
                HasExpExpansion (antisymmetrization f k) (fun j => boundaryCoeff Δ P j k)) ∧
              ∀ (p : ℤ) (r : ℕ), p ≠ 0 → 0 < r → IsCoprime p (r : ℤ) →
                ∀ (n : ℕ) (w : Fin (n + 1) → ℤ), (Γ.attachChain v w).IsNegativeDefinite →
                  ChernSimons.IsSurgeryChain (p - r * (a * b)) r (List.ofFn w) →
                  ∃ (β : (Fin ((1 + (l₁ + 1) + (l₂ + 1)) + (n + 1)) → ℤ) → ℚ) (ε : ℤˣ) (e₀ : ℚ),
                    (∀ a, (Γ.attachChain v w).IsSpinCLabel a →
                      ∃ i : ℤ, β a = i + ((r : ℚ) - 1) / 2) ∧
                    (∀ a a', (Γ.attachChain v w).IsSpinCLabel a →
                      (Γ.attachChain v w).IsSpinCLabel a' →
                      ((∃ i : ℤ, β a - β a' = p * i) ↔
                        (Γ.attachChain v w).SameSpinCLabel a a')) ∧
                    (∀ i : ℤ, ∃ a, (Γ.attachChain v w).IsSpinCLabel a ∧
                      ∃ j : ℤ, β a = i + ((r : ℚ) - 1) / 2 + p * j) ∧
                    ∀ a, (Γ.attachChain v w).IsSpinCLabel a →
                      IsLaplaceDefined p r (β a) (surgerySeries r (antisymmetrization f)) ∧
                      ∀ e : ℚ, (Γ.attachChain v w).zhatCoeff a e = ((ε : ℤ) : ℚ) *
                        laplaceCoeff p r (β a) (surgerySeries r (antisymmetrization f)) (e - e₀) :=
  sorry

/-- **The Laplace transform surgery formula** (conjecture of Gukov and Manolescu).  A knot `K` of
the 3-sphere has exactly one normalised Alexander polynomial, exactly one sequence of
Melvin–Morton–Rozansky polynomials, and a coloured Jones function, with a recurrence polynomial.
The conjecture, for every bound `N ≤ ∞` on the number of nodes: there are series
`f_m ∈ 2^{-c} q^{δ_m} ℤ((q))`, `m ≥ 1` odd, with one `c`, such that every recurrence polynomial
kills `F = ½ ∑ f_m (x^{m/2} - x^{-m/2})`; such that for `N ≤ 1` the series `F` has at `q = e^h`,
coefficient by coefficient in `x`, the expansion given by the balanced expansion of
`(x^{1/2} - x^{-1/2}) ∑ P_j(x) Δ(x)^{-(2j+1)} h^j`; and such that the following holds for coprime
`p ≠ 0`, `r ≥ 1`.  Let the oriented manifold `M` be the `p/r` surgery on `K` and also the plumbed
manifold of a weakly negative definite tree `Γ` with at most `N` vertices of degree at least three,
and let every transform `L^{(b)}_{p/r}` of `(x^{1/(2r)} - x^{-1/(2r)}) F`, `b ∈ ℤ + (r-1)/2`, be
well defined.  Then the labels of `Γ` correspond to these `b` modulo `p`, negation to negation, so
that for one sign `ε` and one rational `e₀` the q-series of a label is `ε q^{e₀}` times the
transform; and for `r = 1` the label and `b` stand for the same spinᶜ structure of `M`.  For every
`N` the series `f_m` converge, and `F` has the balanced expansion up to half-odd powers of `-h`.

With several nodes such powers do occur: for the sum of two positive trefoils no series whose
coefficients have expansions in powers of `h` has the formula, whatever these expansions are, see
`GukovManolescu.TrefoilSum.surgery_formula_false`; the coefficient
`¼ ∑ q^{3n² + n + 2}` at `x^{1/2}` that one expects for this knot has a term in `(-h)^{-1/2}`, see
`FurtherNotions.GukovManolescu.exists_isBigO_trefoilSum_one`.  The coefficients of the powers of `h`
are determined all the same, see `FurtherNotions.GukovManolescu.evenPart_unique`.

Catalogue: qt-thm-w-gukovmanolescu-laplace-transform-surgery-formula
First proved or stated (we believe): Gukov, Mariño, Putrov (2016), Resurgence in complex Chern–Simons theory; Gukov, Manolescu (2019), A two-variable series for knot complements.
See more: gukov-manolescu-two-variable-series p.6; gukov-manolescu-two-variable-series p.7
Convention: any number `N` of nodes is allowed, as in the source. The expansion in `h` is an asymptotic one from `h < 0`; with several nodes it holds up to half-odd powers of `-h`, as with powers of `h` alone the formula is false for the sum of two positive trefoils (proved). It leaves every `f_m` free up to series that vanish to all orders at `h = 0` and could make every transform undefined: then nothing is compared; `t = T = q^{1/2}`; spinᶜ structures are smooth Euler structures: a label `a` is the charge `a + 1` on the plumbing link, `b` for `r = 1` the charge `2 b + 1` on `K` framed `p`, extending over the trace with `⟨c₁, F⟩ + p ≡ 2 b mod 2p`; conjugation negates labels; the q-series exists when such a tree presents `M`. -/
theorem exists_series_laplaceTransform_surgery
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (t : ℚ[T;T⁻¹]ˣ) (ht : (t : ℚ[T;T⁻¹]) = T 1) :
    (∃! Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) ∧
    (∃ J : ℤ → ℚ[T;T⁻¹],
      ColoredJones.IsJonesFunction K (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n))) ∧
    (∀ J : ℤ → ℚ[T;T⁻¹],
      ColoredJones.IsJonesFunction K (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n)) →
      ∃ α : Polynomial (Polynomial ℚ[T;T⁻¹]), QHolonomic.IsRecurrencePolynomial t J α) ∧
    ∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ →
      (∃! P : ℕ → ℚ[T;T⁻¹], MelvinMorton.IsRozanskyExpansion K Δ P) ∧
      ∀ P : ℕ → ℚ[T;T⁻¹], MelvinMorton.IsRozanskyExpansion K Δ P → ∀ N : ℕ∞,
        ∃ (c : ℕ) (f : ℤ → HahnSeries ℚ ℚ),
          (∀ m : ℤ, Odd m → 0 < m → ∃ δ : ℚ, IsTwoPowerIntegral c δ (f m)) ∧
          (∀ (J : ℤ → ℚ[T;T⁻¹]) (α : Polynomial (Polynomial ℚ[T;T⁻¹])),
            ColoredJones.IsJonesFunction K
              (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n)) →
            QHolonomic.IsRecurrencePolynomial t J α →
              ∀ k : ℤ, operatorAction α (antisymmetrization f) k = 0) ∧
          (N ≤ 1 → ∀ k : ℤ,
            HasExpExpansion (antisymmetrization f k) (fun j => boundaryCoeff Δ P j k)) ∧
          (∀ (p : ℤ) (r : ℕ), p ≠ 0 → 0 < r → IsCoprime p (r : ℤ) →
          ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
            [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
            (ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
            IsKnotSurgery K p r o ψ →
          ∀ (s : ℕ) (Γ : Plumbing.Graph s)
            (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) s)
            (V : Knot.Tube L) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
            Γ.IsWeaklyNegativeDefinite → Γ.IsPlumbingPresentation V o φ →
            {v | 3 ≤ (Γ.graph.neighborSet v).ncard}.encard ≤ N →
            (∀ i : ℤ, IsLaplaceDefined p r (i + ((r : ℚ) - 1) / 2)
              (surgerySeries r (antisymmetrization f))) →
            ∃ (β : (Fin s → ℤ) → ℚ) (ε : ℤˣ) (e₀ : ℚ),
              (∀ a, Γ.IsSpinCLabel a → ∃ i : ℤ, β a = i + ((r : ℚ) - 1) / 2) ∧
              (∀ a a', Γ.IsSpinCLabel a → Γ.IsSpinCLabel a' →
                ((∃ i : ℤ, β a - β a' = p * i) ↔ Γ.SameSpinCLabel a a')) ∧
              (∀ i : ℤ, ∃ a, Γ.IsSpinCLabel a ∧
                ∃ j : ℤ, β a = i + ((r : ℚ) - 1) / 2 + p * j) ∧
              (∀ a, Γ.IsSpinCLabel a → ∃ j : ℤ, β (-a) = -β a + p * j) ∧
              (∀ a, Γ.IsSpinCLabel a → ∀ e : ℚ, Γ.zhatCoeff a e = ((ε : ℤ) : ℚ) *
                laplaceCoeff p r (β a) (surgerySeries r (antisymmetrization f)) (e - e₀)) ∧
              (r = 1 → ∀ (a : Fin s → ℤ) (b : ℤ) (σ : SmoothEulerStructure (𝓡 3) M),
                Γ.IsSpinCLabel a → β a = b →
                (Manifold3.IsChargeStructure o V φ (fun i => a i + 1) σ ↔
                  ∃ U : Knot.Tube K,
                    Manifold3.IsChargeStructure o U ψ (fun _ => 2 * b + 1) σ))) ∧
          (∀ m : ℤ, Odd m → 0 < m → ConvergesInUnitDisc (f m)) ∧
          ∀ k : ℤ, ∃ (l : ℕ) (b : ℕ → ℝ), ∀ n : ℕ,
            (fun s : ℝ => evalExp (antisymmetrization f k) (-s ^ 2) -
              ∑ j ∈ Finset.range n, boundaryCoeff Δ P j k * (-s ^ 2) ^ j -
              ∑ j ∈ Finset.range (n + l), b j * s ^ (2 * (j - l : ℤ) + 1))
                =O[𝓝[>] 0] fun s => s ^ (2 * n) :=
  sorry

end GukovManolescu
