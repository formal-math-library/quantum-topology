/-
Instanton knot homology, the Alexander polynomial, the genus and fibred knots: statements.
-/
import Mathlib.RingTheory.TensorProduct.Basic
import Canon.Alexander.NormalizedPolynomial
import Canon.Grid.Link
import Canon.InstantonFloer.Admissible.KnotHomology
import Canon.Knot.Complement
import Canon.Knot.Fibred
import Canon.KnotFloer.HatHomology

/-!
# Instanton knot homology: statements

For a knot `K` in the 3-sphere the data from which `KHI(K)` is computed exist, and each statement
is made for all of them.

## Main statements

* `InstantonFloer.Admissible.KnotData.khi_linearEquiv_hatHomology`: the conjecture that instanton
  knot homology is knot Floer homology with complex coefficients in each Alexander grading.
* `InstantonFloer.Admissible.KnotData.khiEuler_eq_alexander`: the graded Euler characteristic is
  the Alexander polynomial up to one sign, which is `-1` on the preferred closure.
* `InstantonFloer.Admissible.KnotData.khi_genus`: the summands live in degrees `-g` to `g`, and
  the one in degree `g` is not zero.
* `InstantonFloer.Admissible.KnotData.isFibred_iff`: the top summand detects fibred knots.
-/

open scoped Manifold DirectSum TensorProduct LaurentPolynomial
open Module

noncomputable section

namespace InstantonFloer.Admissible.KnotData

/-- **The conjecture of Kronheimer and Mrowka.**  Let `K` be an oriented knot in the 3-sphere. Data
for its instanton knot homology exist, and for each of them `KHI(K)` is the direct sum of the
summands `KHI(K, i)`.  Grid diagrams presenting `K` exist and have sign assignments, and for
each of them and each `i` the complex vector spaces `KHI(K, i)` and `HFK-hat(K, i) ⊗ ℂ` are
isomorphic, the Maslov gradings being summed.

Catalogue: qt-thm-w-kronheimermrowka-conjecture-instanton-knot-homol
Convention: any Seifert surface grades, all giving the same summands; `HFK-hat_d(K,i)` is `KnotFloer.hatHomology` of every grid diagram, sign assignment and column; the data have charts with convex domains, over which every bundle is framed.
First proved or stated (we believe): Kronheimer, Mrowka (2008), Knots, sutures and excision. -/
theorem khi_linearEquiv_hatHomology
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Nonempty (KnotData K) ∧
      (∃ (n : ℕ) (G : Grid.Diagram n), G.Presents K ∧ Nonempty (Grid.SignAssignment n)) ∧
      ∀ D : KnotData K,
        FiniteDimensional ℂ ↥D.knotHomology ∧ (⨆ i, D.khi i) = D.knotHomology ∧ iSupIndep D.khi ∧
          ∀ (n : ℕ) (G : Grid.Diagram n), G.Presents K →
            ∀ (S : Grid.SignAssignment n)
              (u : {u : G.Component → Fin n // ∀ c, G.comp (u c) = c}) (i : ℤ),
              Nonempty (↥(D.khi i) ≃ₗ[ℂ]
                (ℂ ⊗[ℤ] (⨁ d : ℤ, KnotFloer.hatHomology G S u (d : ℚ) i))) :=
  sorry

/-- **The graded Euler characteristic of instanton knot homology.**  Let `K` be a knot in the
3-sphere with normalised Alexander polynomial `Δ`.  For all data of `K` the homology is
finite-dimensional and the direct sum of the summands `KHI(K, i)`.  The generators have exactly one
canonical grading modulo two, and the even and the odd part of the homology are the classes of the
cycles on the generators of that degree.  Each summand is the direct sum of its even and its odd
part, and the Euler characteristics of the summands are the coefficients of `Δ` times one sign.
There are data on the preferred closure with a standard curve, and for these the sign is `-1`.

The homology of a sutured manifold has a grading modulo two only up to a shift, which replaces the
sign by its negative.  So the canonical grading of an arbitrary closure decides nothing but the
sign.

Catalogue: qt-thm-w-graded-euler-characteristic-of-instanton-knot-ho
Convention: even and odd are taken in the canonical grading of the closure, and any closure may be used; the only other grading is its shift, which changes the one sign; `-1` is claimed on the preferred closure only, as in the source; the data have charts with convex domains, over which every bundle is framed.
First proved or stated (we believe): Kronheimer, Mrowka (2009), Instanton Floer homology and the Alexander polynomial; Lim (2009), Instanton homology and the Alexander polynomial [independently]. -/
theorem khiEuler_eq_alexander
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ D : KnotData K, GaugeAnalysis.IsPreferredClosure D.geometry ∧
        IsStandardCurve D.geometry.closure D.curve) ∧
      ∃ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ ∧
        ∀ D : KnotData K,
          FiniteDimensional ℂ ↥D.knotHomology ∧ (⨆ i, D.khi i) = D.knotHomology ∧
            iSupIndep D.khi ∧
            (∃! ε, GaugeAnalysis.IsCanonicalParity D.orientations ε) ∧
            (∀ ε, GaugeAnalysis.IsCanonicalParity D.orientations ε → ∀ p c,
              c ∈ D.orientations.parityPart p ↔
                ∃ z : LinearMap.ker D.orientations.differential,
                  (∀ x ∈ z.1.support, ε x = p) ∧ Submodule.Quotient.mk z = c) ∧
            (∀ i, Disjoint (D.khi i ⊓ D.orientations.parityPart 0)
                (D.khi i ⊓ D.orientations.parityPart 1) ∧
              D.khi i ⊓ D.orientations.parityPart 0 ⊔ D.khi i ⊓ D.orientations.parityPart 1 =
                D.khi i) ∧
            (∃ s : ℤ, IsUnit s ∧ ∀ i, D.orientations.euler (D.khi i) = s * Δ.coeff i) ∧
            (GaugeAnalysis.IsPreferredClosure D.geometry →
              IsStandardCurve D.geometry.closure D.curve →
                ∀ i, D.orientations.euler (D.khi i) = -Δ.coeff i) :=
  sorry

/-- **Instanton knot homology detects the Seifert genus.**  Let `K` be a knot in the 3-sphere of
genus `g`.  Data for its instanton knot homology exist, any two give isomorphic summands, and for
each of them the homology is a finite-dimensional direct sum of the summands `KHI(K, i)`, which
vanish outside the degrees from `-g` to `g`, and the summand in degree `g` is not zero.

Catalogue: qt-thm-w-instanton-knot-homology-detects-the-seifert-genu
Convention: the data have charts with convex domains, over which every bundle is framed.
First proved or stated (we believe): Kronheimer, Mrowka (2008), Knots, sutures and excision. -/
theorem khi_genus
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Nonempty (KnotData K) ∧
      (∀ (D D' : KnotData K) (i : ℤ), Nonempty (↥(D.khi i) ≃ₗ[ℂ] ↥(D'.khi i))) ∧
      ∀ D : KnotData K,
        FiniteDimensional ℂ ↥D.knotHomology ∧ (⨆ i, D.khi i) = D.knotHomology ∧ iSupIndep D.khi ∧
          D.khi (Knot.genus K : ℤ) ≠ ⊥ ∧
          ∀ i : ℤ, (Knot.genus K : ℤ) < i ∨ i < -(Knot.genus K : ℤ) → D.khi i = ⊥ :=
  sorry

/-- **Instanton knot homology detects fibred knots.**  Let `K` be a knot in the 3-sphere.  Data for
its instanton knot homology exist, any two give isomorphic summands, and for each of them the
homology is a finite-dimensional direct sum of the summands, and `K` is fibred if and only if
for some integer `d` the summand `KHI(K, d)` has dimension one and those above it are zero.

Catalogue: qt-thm-w-instanton-knot-homology-detects-fibred-knots
Convention: fibred is `Knot.IsFibred`: locally trivial bundles whose fibres close up to smooth Seifert surfaces; the data have charts with convex domains, over which every bundle is framed.
First proved or stated (we believe): Kronheimer, Mrowka (2009), Instanton Floer homology and the Alexander polynomial [completes the proof]; Kronheimer, Mrowka (2008), Knots, sutures and excision [earlier part of the proof]. -/
theorem isFibred_iff
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    Nonempty (KnotData K) ∧
      (∀ (D D' : KnotData K) (i : ℤ), Nonempty (↥(D.khi i) ≃ₗ[ℂ] ↥(D'.khi i))) ∧
      ∀ D : KnotData K,
        FiniteDimensional ℂ ↥D.knotHomology ∧ (⨆ i, D.khi i) = D.knotHomology ∧ iSupIndep D.khi ∧
          (Knot.IsFibred K ↔
            ∃ d : ℤ, finrank ℂ ↥(D.khi d) = 1 ∧ ∀ i : ℤ, d < i → D.khi i = ⊥) :=
  sorry

end InstantonFloer.Admissible.KnotData
