/-
The loop expansion of the Kontsevich integral of a knot: statements.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.Jacobi.WheelDiagram
import Canon.Kontsevich.LoopExpansion
import Canon.Knot.Complement
import Canon.Knot.ConnectedSum
import Canon.Knot.SphereConnectedSum
import Canon.Knot.SphereSeifertMatrix
import Canon.LinearAlgebra.Matrix.SEquivalence
import Canon.Manifold.Orientation.Sphere
import Canon.FurtherNotions.LoopFiniteType
import Canon.RingTheory.PowerSeries.ExpExpansion
import Canon.StatementNotions.SphereLogIntegral
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# The loop expansion of the Kontsevich integral

Knots have framing zero.  The logarithm, for the disjoint union, of the Kontsevich integral among
open Jacobi diagrams is split into the parts with `n` loops by `Jacobi.loopPart`; for a Laurent
polynomial `p`, the series `p (e ^ x)` is Mathlib's evaluation at the unit `exp`; for an integral
one it is also `LaurentPolynomial.expSubstB p`, whose logarithm is taken by `PowerSeries.logOf`.

The integral is read over the complex numbers and has rational coefficients: it comes from exactly
one series of open diagrams over the rational numbers
(`Kontsevich.existsUnique_rational_openIntegral`), and so do the parts of its logarithm.

## Main statements

* `Kontsevich.exists_loopExpansion`: the loop expansion exists.
* `Kontsevich.loopPart_one_eq_wheels_alexander`: the one-loop part is given by the Alexander
  polynomial.
* `Kontsevich.exists_rational_loopPart`: the higher loop parts have labels with the Alexander
  polynomial as denominator.
* `Kontsevich.loopPart_additive_nullType`: the loop parts are additive and of finite null-type.
* `Kontsevich.loopPart_one_eq_of_isSEquivalent`: the one-loop part depends only on the
  S-equivalence class and is additive.
-/

open scoped Manifold
open Metric Jacobi

noncomputable section

namespace Kontsevich

/-- **The loop expansion of the Kontsevich integral exists.** For a knot `K` with framing zero,
`χ⁻¹ I^fr(K)` has constant term `1` and its logarithm `L` is the sum of its loop parts.  The part
without loops vanishes, the part with one loop is a circle marked by a rational series without
constant term, that is, a series of wheels, and for every `n ≥ 2` the part with `n` loops is a
finite sum of connected trivalent graphs with `n` loops whose edges are marked by rational
functions regular at `1`, expanded at `t = e ^ x`.  So `χ⁻¹ I^fr(K)` is the exponential of the sum
of these parts (`GradedCompletion.exp_log`).

A knot of the 3-sphere is isotopic to a knot of `ℝ³` (`Knot.Link.exists_isotopic_toSphere`), and
all such knots of `ℝ³` have the same series (`Knot.Link.isotopic_of_isotopic_toSphere_both`,
`Kontsevich.openIntegral_congr`).  The series and the loop parts of its logarithm have rational
coefficients (`Kontsevich.existsUnique_rational_openIntegral`,
`SkeinStructure.LoopExpansion.component_loopPart_log_eq_baseChange`).

Catalogue: qt-thm-w-existence-of-the-loop-expansion-of-the-kontsevic
Convention: a knot of the sphere is represented by a knot of `ℝ³`; the coefficients of the integral are complex, those of the marks rational.
First proved or stated (we believe): Kricker (2000), The lines of the Kontsevich integral and Rozansky's rationality conjecture. -/
theorem exists_loopExpansion
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    GradedCompletion.component _ 0 (openIntegral K) = 1 ∧
      (∀ d, GradedCompletion.component _ d (GradedCompletion.log (openIntegral K)) =
        ∑ n ∈ Finset.range (d + 1),
          GradedCompletion.component _ d
            (loopPart ℂ n (GradedCompletion.log (openIntegral K)))) ∧
      loopPart ℂ 0 (GradedCompletion.log (openIntegral K)) = 0 ∧
      (∃ g : PowerSeries ℚ, PowerSeries.constantCoeff g = 0 ∧ ∀ d,
        GradedCompletion.component _ d (loopPart ℂ 1 (GradedCompletion.log (openIntegral K))) =
          ((PowerSeries.coeff d g : ℚ) : ℂ) • wheel ℂ d) ∧
      ∀ n, 2 ≤ n → ∃ (r : ℕ) (M : Fin r → MarkedOpenDiagram ℂ),
        (∀ i, (M i).IsLoopGraph n) ∧
        (∀ i e, ∃ p q : Polynomial ℚ, q.eval 1 ≠ 0 ∧
          (M i).series e * Polynomial.aeval (PowerSeries.exp ℂ) q =
            Polynomial.aeval (PowerSeries.exp ℂ) p) ∧
        ∀ d, GradedCompletion.component _ d (loopPart ℂ n (GradedCompletion.log (openIntegral K))) =
          ∑ i, ((M i).expand.1 d : OpenSpace ℂ) :=
  sorry

/-- **The one-loop part of the Kontsevich integral is the Alexander polynomial.** Let `K` be a
knot with framing zero; it has a unique Alexander polynomial `A` with `A(t⁻¹) = A(t)` and
`A(1) = 1`.  Let `Λ` be the logarithm of `χ⁻¹ Z(K)`, `Z` being `1` on the unknot.  Then `χ⁻¹ Z(K)`
has constant term `1`, `Λ` is a series of connected diagrams, `A(e ^ h)` is an even series with
constant term `1`, and modulo diagrams with at least two loops `Λ` is `-1/2 ∑ c_d w_d`, where
`∑ c_d h ^ d` is the rational even series `log A(e ^ h)`, the series `log (1 + X)` at
`X = A(e ^ h) - 1`.  Equivalently, in the algebra of diagrams on the line, read on the circle that
closes it, `Z(K)` is the exponential, for the product of that algebra, of `χ` of a series of
connected diagrams that is the same series of wheels modulo diagrams with at least two loops.  The
integral of every long knot with framing zero that closes to `K` is this `Z(K)` on the line.
It is read over the complex numbers
and comes from exactly one series over the rational ones:
`Kontsevich.existsUnique_rational_normalizedOpenIntegral`.

Catalogue: qt-thm-w-one-loop-part-of-the-kontsevich-integral-is-the
Convention: a long knot is represented by the knot closing it; agreement modulo two or more loops is stated for the parts with no and with one loop; the wheels have their spokes pointing outwards, counterclockwise.
First proved or stated (we believe): Bar-Natan, Garoufalidis (1996), On the Melvin–Morton–Rozansky conjecture; Kricker, Spence, Aitchison (1997), Cabling the Vassiliev invariants; Kricker (1997), Alexander–Conway limits of many Vassiliev weight systems. -/
theorem loopPart_one_eq_wheels_alexander
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    GradedCompletion.component _ 0 (normalizedOpenIntegral K) = 1 ∧
      (∀ d, GradedCompletion.component _ d (GradedCompletion.log (normalizedOpenIntegral K)) =
        ∑ n ∈ Finset.range (d + 1),
          GradedCompletion.component _ d
            (loopPart ℂ n (GradedCompletion.log (normalizedOpenIntegral K)))) ∧
      loopPart ℂ 0 (GradedCompletion.log (normalizedOpenIntegral K)) = 0 ∧
      (∃! A : LaurentPolynomial ℤ,
        Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement A) ∧
      ∀ A : LaurentPolynomial ℤ,
        Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement A →
        PowerSeries.constantCoeff (LaurentPolynomial.expSubstB A) = 1 ∧
          (∀ d, Odd d → PowerSeries.coeff d (LaurentPolynomial.expSubstB A) = 0 ∧
            PowerSeries.coeff d (PowerSeries.logOf (LaurentPolynomial.expSubstB A)) = 0) ∧
          (∀ d, GradedCompletion.component _ d
              (loopPart ℂ 1 (GradedCompletion.log (normalizedOpenIntegral K))) =
            (-(1 / 2 : ℂ) *
              ((PowerSeries.coeff d (PowerSeries.logOf (LaurentPolynomial.expSubstB A)) : ℚ) :
                ℂ)) • wheel ℂ d) ∧
          ∃ X, GradedCompletion.exp (completedSymmetrization ℂ X) =
              completedSymmetrization ℂ (normalizedOpenIntegral K) ∧
            (∀ d, GradedCompletion.component _ d X =
              ∑ n ∈ Finset.range (d + 1), GradedCompletion.component _ d (loopPart ℂ n X)) ∧
            loopPart ℂ 0 X = 0 ∧
            ∀ d, GradedCompletion.component _ d (loopPart ℂ 1 X) =
              (-(1 / 2 : ℂ) *
                ((PowerSeries.coeff d (PowerSeries.logOf (LaurentPolynomial.expSubstB A)) : ℚ) :
                  ℂ)) • wheel ℂ d :=
  sorry

/-- **Rationality of the higher loop parts.** For a knot `K` with framing zero, `χ⁻¹ I^fr(K)` has
constant term `1` and its logarithm is a series of connected diagrams, the sum of its loop parts.
The knot has a unique Alexander polynomial `A` with `A(t⁻¹) = A(t)` and `A(1) = 1`, and for every
`n ≥ 2` the part with `n` loops of the logarithm is the sum of finitely many connected trivalent
graphs with `n` loops, every edge of which is marked by a series `p (e ^ x) / A (e ^ x)`, `p` a
rational Laurent polynomial.

A knot of the 3-sphere is isotopic to a knot of `ℝ³`, and all such knots of `ℝ³` have the same
series `χ⁻¹ I^fr(K)`: `Kontsevich.existsUnique_openIntegral_toSphere`.  Its coefficients are
rational (`Kontsevich.existsUnique_rational_openIntegral`), and that of the unknot is the wheels
element (`Kontsevich.openIntegral_eq_wheelsElement`).

Catalogue: qt-thm-w-rationality-of-the-higher-loop-parts-of-the-kont
Convention: a knot of the sphere is represented by a knot of `ℝ³`; the unknot goes to the wheels element.
First proved or stated (we believe): Kricker (2000), The lines of the Kontsevich integral and Rozansky's rationality conjecture. -/
theorem exists_rational_loopPart
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    GradedCompletion.component _ 0 (openIntegral K) = 1 ∧
      (∀ d, GradedCompletion.component _ d (GradedCompletion.log (openIntegral K)) =
        ∑ n ∈ Finset.range (d + 1),
          GradedCompletion.component _ d
            (loopPart ℂ n (GradedCompletion.log (openIntegral K)))) ∧
      (∃! A : LaurentPolynomial ℤ,
        Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement A) ∧
      ∀ A : LaurentPolynomial ℤ,
        Alexander.IsNormalizedAlexanderPolynomial K.toSphere.complement A →
        ∀ n, 2 ≤ n → ∃ (r : ℕ) (M : Fin r → MarkedOpenDiagram ℂ),
          (∀ i, (M i).IsLoopGraph n) ∧
          (∀ i e, ∃ p : LaurentPolynomial ℚ,
            (M i).series e * LaurentPolynomial.eval₂ (Int.castRingHom (PowerSeries ℂ))
                (PowerSeries.isUnit_exp ℂ).unit A =
              LaurentPolynomial.eval₂ (algebraMap ℚ (PowerSeries ℂ))
                (PowerSeries.isUnit_exp ℂ).unit p) ∧
          ∀ d, GradedCompletion.component _ d
              (loopPart ℂ n (GradedCompletion.log (openIntegral K))) =
            ∑ i, ((M i).expand.1 d : OpenSpace ℂ) :=
  sorry

/-- **Null-move behaviour of the loop parts (Garoufalidis–Rozansky).** For every `n`, the part of
loop degree `n + 1` of the logarithm `log Z(K)` of the Kontsevich integral of knots `K` in the
3-sphere is additive under connected sum, and it is a finite type invariant of null-type `2 n`: it
vanishes on the alternating sums of `2 n + 1` disjoint null Y-graphs.  For `n = 0` it is thus
unchanged by every null move from one knot in the 3-sphere to another
(`FurtherNotions.IsLoopFiniteType.eq_of_isNullSurgeryResult`).  Every knot of `ℝ³` that represents `K`
gives the same integral (`StatementNotions.sphereLogIntegral_eq_openLogIntegral`), and the leaves of a
Y-graph are null-homologous exactly when their linking numbers with the knot are zero
(`FurtherNotions.isNullYGraph_iff_isLinkingNumber`).

Catalogue: qt-thm-w-null-move-behaviour-of-the-loop-parts-of-the-kon
Convention: null claspers are Y-graphs whose leaves are null-homologous in the complement of the knot, that is, of linking number 0 with it; the integral of a knot of the sphere, such as the knots obtained by the surgeries, is read on a knot of `ℝ³` that represents it, any representatives being allowed.
First proved or stated (we believe): Garoufalidis, Rozansky (2000), The loop expansion of the Kontsevich integral, the null move and S-equivalence. -/
theorem loopPart_additive_nullType (n : ℕ) :
    (∀ K₁ K₂ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsSphereConnectedSum K₁ K₂ K →
        loopPart ℂ (n + 1) (StatementNotions.sphereLogIntegral K) =
          loopPart ℂ (n + 1) (StatementNotions.sphereLogIntegral K₁) +
            loopPart ℂ (n + 1) (StatementNotions.sphereLogIntegral K₂)) ∧
      FurtherNotions.IsLoopFiniteType (fun _ => Manifold.sphereOrientation 3)
        (fun K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 => K) (2 * n)
        fun K => loopPart ℂ (n + 1) (StatementNotions.sphereLogIntegral K) :=
  sorry

/-- **S-equivalence invariance of the one-loop part.** The symmetrization `χ` of the completed
spaces is an isomorphism of vector spaces.  For a knot with framing zero and either normalisation
of the integral `Z`, `log χ⁻¹ Z` is the sum of its parts of loop number `n ≥ 1`: it is made of
connected diagrams and has no trees.  If Seifert matrices of two oriented knots with framing zero
are S-equivalent, then the one-loop parts of `log χ⁻¹ Z` of the knots agree, in either
normalisation.  In the normalisation with value `1` on the unknot
this invariant is additive under connected sum.  In the other one it is not
(`Kontsevich.exists_isConnectedSum_loopPart_one_ne`).

A knot of the 3-sphere is isotopic to a knot of `ℝ³` (`Knot.Link.exists_isotopic_toSphere`), and all
such knots of `ℝ³` are isotopic (`Knot.Link.isotopic_of_isotopic_toSphere_both`) and have the same
series (`Kontsevich.openIntegral_congr`, `Kontsevich.normalizedOpenIntegral_congr`), with rational
coefficients (`Kontsevich.existsUnique_rational_openIntegral`,
`Kontsevich.existsUnique_rational_normalizedOpenIntegral`).

Catalogue: qt-thm-w-s-equivalence-invariance-of-the-loop-parts-of-th
Convention: a knot of the sphere is represented by a knot of `ℝ³`; additivity needs the value `1` on the unknot, so it is stated for that normalisation.
First proved or stated (we believe): Bar-Natan, Garoufalidis (1996), On the Melvin–Morton–Rozansky conjecture; Kricker, Spence, Aitchison (1997), Cabling the Vassiliev invariants; Kricker (1997), Alexander–Conway limits of many Vassiliev weight systems. -/
theorem loopPart_one_eq_of_isSEquivalent :
    Function.Bijective (completedSymmetrization ℂ) ∧
    (∀ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ((∀ d, GradedCompletion.component _ d (GradedCompletion.log (openIntegral K)) =
          ∑ n ∈ Finset.range (d + 1),
            GradedCompletion.component _ d
              (loopPart ℂ n (GradedCompletion.log (openIntegral K)))) ∧
        loopPart ℂ 0 (GradedCompletion.log (openIntegral K)) = 0) ∧
      (∀ d, GradedCompletion.component _ d (GradedCompletion.log (normalizedOpenIntegral K)) =
          ∑ n ∈ Finset.range (d + 1),
            GradedCompletion.component _ d
              (loopPart ℂ n (GradedCompletion.log (normalizedOpenIntegral K)))) ∧
        loopPart ℂ 0 (GradedCompletion.log (normalizedOpenIntegral K)) = 0) ∧
    (∀ (K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (r s : ℕ)
        (V : Matrix (Fin r) (Fin r) ℤ) (W : Matrix (Fin s) (Fin s) ℤ),
      Knot.IsSphereSeifertMatrix K.toSphere V → Knot.IsSphereSeifertMatrix K'.toSphere W →
      V.IsSEquivalent W →
        loopPart ℂ 1 (GradedCompletion.log (openIntegral K)) =
            loopPart ℂ 1 (GradedCompletion.log (openIntegral K')) ∧
          loopPart ℂ 1 (GradedCompletion.log (normalizedOpenIntegral K)) =
            loopPart ℂ 1 (GradedCompletion.log (normalizedOpenIntegral K'))) ∧
      ∀ K₁ K₂ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        Knot.IsConnectedSum K₁ K₂ K →
          loopPart ℂ 1 (GradedCompletion.log (normalizedOpenIntegral K)) =
            loopPart ℂ 1 (GradedCompletion.log (normalizedOpenIntegral K₁)) +
              loopPart ℂ 1 (GradedCompletion.log (normalizedOpenIntegral K₂)) :=
  sorry

end Kontsevich

end
