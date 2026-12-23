/-
The tail and the stability of the coloured Jones polynomials.
-/
import Canon.ColoredJones.Tail.NahmSum
import Canon.ColoredJones.Tail.Normalisation
import Canon.ColoredJones.Tail.Stable
import Canon.Diagram.Reduced
import Canon.Knot.AAdequate
import Canon.Knot.Alternating
import Canon.Knot.SplitLink
import Canon.LinkPoly.ColoredJones
import Canon.LinkPoly.ColoredJonesRatio

/-!
# The tail of the coloured Jones polynomials

Armond's theorem on the tail of an `A`-adequate link, the theorem of Garoufalidis and Lê on the
stability of the coloured Jones polynomials of an alternating link, and their formula for the
first limit as a Nahm sum.  Links lie in `ℝ³`, which stands for the 3-sphere, and `q = A ^ (-4)`.
-/

open scoped Manifold LaurentSeries
open Filter

namespace ColoredJones

/-- Let `L` be a link.  The normalised bracket `Ĵ_N` of the decorated `N`-parallel of a diagram
of `L` depends only on `L` and `N`, and its leading coefficient is positive.  If `L` is
`A`-adequate, there is a power series `t` in `A⁻¹`, the tail, such that for every diagram of `L`
the normalisation `Ĵ_N` agrees with `t` in the first `N + 1` coefficients in `q = A ^ (-4)`, that
is modulo `A ^ (-4 (N + 1))`; so, for every `n`, they agree with `t` modulo `A ^ (-n)` for all
sufficiently large `N`, and every coefficient of `Ĵ_N` is eventually constant in `N`.

Catalogue: qt-thm-w-armond-s-tail-theorem-for-a-adequate-links
First proved or stated (we believe): Armond (2013), The head and tail conjecture for alternating knots. -/
theorem exists_tail_of_isAAdequate {k : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k) :
    (∀ (D D' : Diagram.PD) (o : D.Orientation) (o' : D'.Orientation),
      D.IsDiagramOf o L → D'.IsDiagramOf o' L → ∀ N : ℕ, 1 ≤ N →
        LinkPoly.topNormalised (LinkPoly.decoratedBracket D N) =
          LinkPoly.topNormalised (LinkPoly.decoratedBracket D' N)) ∧
      (∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L → ∀ N : ℕ, 1 ≤ N →
        0 < PowerSeries.coeff 0 (LinkPoly.topNormalised (LinkPoly.decoratedBracket D N))) ∧
      (L.IsAAdequate → ∃ t : PowerSeries ℤ, ∀ (D : Diagram.PD) (o : D.Orientation),
        D.IsDiagramOf o L →
          (∀ N : ℕ, 1 ≤ N → ∀ j < 4 * (N + 1),
            PowerSeries.coeff j (LinkPoly.topNormalised (LinkPoly.decoratedBracket D N)) =
              PowerSeries.coeff j t) ∧
          ∀ n : ℕ, ∀ᶠ N in atTop, ∀ j < n,
            PowerSeries.coeff j (LinkPoly.topNormalised (LinkPoly.decoratedBracket D N)) =
              PowerSeries.coeff j t) :=
  sorry

/-- Let `L` be an alternating link with at least one component.  For every `n ≥ 0`, dividing the
coloured Jones polynomial of colour `n + 1` by its monomial of lowest degree in `q` gives, for all
diagrams of `L` alike, a polynomial with constant coefficient `1`: `J₀ n` for the unnormalised
invariant, `J n` for the invariant with the value `1` on the unknot.  Both sequences are `k`-stable
for every `k`.  For `J` there is exactly one sequence of Laurent series `Φ` that works for all `k`
at once, its terms `Φ 0, …, Φ k` are the only ones that work for a given `k`, and `Φ k` is the
limit of `q ^ (-k * (n + 1)) * (J n - ∑_{j < k} Φ j * q ^ (j * (n + 1)))`.  With `Φ₀` the limits
of `J₀`, the series `∑ Φ k x ^ k` is `(1 - q) / (1 - x)` times `∑ Φ₀ k x ^ k`.

Catalogue: qt-thm-w-garoufalidisle-stability-of-coloured-jones-polyn
First proved or stated (we believe): Garoufalidis, Lê (2015), Nahm sums, stability and the colored Jones polynomial. -/
theorem stable_of_isAlternating {k : ℕ} [NeZero k]
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (hL : L.IsAlternating) :
    ∃ J₀ J : ℕ → Polynomial ℤ,
      (∀ (D : Diagram.PD) (o : D.Orientation), D.IsDiagramOf o L → ∀ n : ℕ,
        LinkPoly.IsLowestNormalisation
            (LinkPoly.toRatFunc (LinkPoly.coloredJones D o (n + 1))) (J₀ n) ∧
          LinkPoly.IsLowestNormalisation (LinkPoly.coloredJonesRatio D o (n + 1)) (J n)) ∧
      QSeries.IsStable (fun n => ((J₀ n : PowerSeries ℤ) : ℤ⸨X⸩)) ∧
      QSeries.IsStable (fun n => ((J n : PowerSeries ℤ) : ℤ⸨X⸩)) ∧
      (∃! Φ : ℕ → ℤ⸨X⸩,
        QSeries.IsStableWith (fun n => ((J n : PowerSeries ℤ) : ℤ⸨X⸩)) Φ) ∧
      (∃ Φ₀ : ℕ → ℤ⸨X⸩, QSeries.IsStableWith (fun n => ((J₀ n : PowerSeries ℤ) : ℤ⸨X⸩)) Φ₀ ∧
        ∀ Φ : ℕ → ℤ⸨X⸩, QSeries.IsStableWith (fun n => ((J n : PowerSeries ℤ) : ℤ⸨X⸩)) Φ →
          (1 - PowerSeries.X) * PowerSeries.mk Φ =
            PowerSeries.C (1 - HahnSeries.single 1 1) * PowerSeries.mk Φ₀) ∧
      ∀ Φ : ℕ → ℤ⸨X⸩, QSeries.IsStableWith (fun n => ((J n : PowerSeries ℤ) : ℤ⸨X⸩)) Φ →
        ∀ i : ℕ,
          (∀ Ψ : ℕ → ℤ⸨X⸩, QSeries.QTendsto
            (QSeries.stabilityRemainder (fun n => ((J n : PowerSeries ℤ) : ℤ⸨X⸩)) Ψ i) 0 →
              ∀ j ≤ i, Ψ j = Φ j) ∧
          QSeries.QTendsto (fun n => HahnSeries.single (-((i * (n + 1) : ℕ) : ℤ)) 1 *
            (((J n : PowerSeries ℤ) : ℤ⸨X⸩) -
              ∑ j ∈ Finset.range i, Φ j * HahnSeries.single ((j * (n + 1) : ℕ) : ℤ) 1)) (Φ i) :=
  sorry

/-- Let `L` be a non-split link and `D` a reduced alternating diagram of `L` with `c ≥ 1`
crossings.  Let `J n` be the unnormalised coloured Jones polynomial of colour `n + 1` of `L`
divided by its monomial of lowest degree in `q`.  Then there is exactly one power series `Φ` with
`J n ≡ Φ` modulo `q ^ (n + 1)` for all `n`.  The Tait graph has a face, and for every choice
`p₀` of one the exponents `A / 2 + B` on `Λ` are integers, the Nahm sum is regular, and `Φ` is its
product with `(q; q)_∞ ^ c`, which has no negative powers of `q`.

Catalogue: qt-thm-w-garoufalidisle-the-tail-of-an-alternating-link-a
First proved or stated (we believe): Garoufalidis, Lê (2015), Nahm sums, stability and the colored Jones polynomial. -/
theorem tail_eq_nahmSum {k : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (hns : ¬ L.IsSplitLink) (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOf o L)
    (ha : D.IsAlternating) (hr : D.IsReduced) (hc : 1 ≤ D.numCrossings) :
    ∃ (J : ℕ → Polynomial ℤ) (Φ : PowerSeries ℤ),
      (∀ (D' : Diagram.PD) (o' : D'.Orientation), D'.IsDiagramOf o' L → ∀ n : ℕ,
        LinkPoly.IsLowestNormalisation
          (LinkPoly.toRatFunc (LinkPoly.coloredJones D' o' (n + 1))) (J n)) ∧
      (∀ n : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ (n + 1) ∣ (J n : PowerSeries ℤ) - Φ) ∧
      (∀ Φ' : PowerSeries ℤ,
        (∀ n : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ (n + 1) ∣ (J n : PowerSeries ℤ) - Φ') →
          Φ' = Φ) ∧
      Nonempty D.TaitFace ∧
      ∀ p₀ : D.TaitFace,
        (∀ l ∈ D.nahmLattice p₀, 2 ∣ D.nahmA l + D.nahmTwiceB l) ∧
        (∀ N : ℤ, {l | l ∈ D.nahmLattice p₀ ∧ D.nahmA l + D.nahmTwiceB l ≤ 2 * N}.Finite) ∧
        (∀ d : ℕ, D.nahmSumCoeff p₀ d = PowerSeries.coeff d Φ) ∧
        ∀ d : ℤ, d < 0 → D.nahmSumCoeff p₀ d = 0 :=
  sorry

end ColoredJones
