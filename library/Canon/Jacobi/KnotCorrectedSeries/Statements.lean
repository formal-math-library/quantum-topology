/-
Configuration space integrals of knots: statements.
-/
import Canon.Jacobi.KnotCorrectedSeries
import Canon.Jacobi.OneTermPart
import Canon.Vassiliev.Symbol

/-!
# Configuration space integrals of knots: statements

* `Jacobi.integrableOn_knotConfigurationDensity`: the convergence theorem of Bott and Taubes.
* `Jacobi.anomalyCorrectedSeries_eq_of_isotopicB`: the corrected series is an invariant of
  isotopy.
* `Jacobi.anomalyCorrectedSeries_universal`: it is a universal finite type invariant.
-/

open MeasureTheory
open scoped Manifold

namespace Jacobi

/-- **Convergence of configuration space integrals** (Bott and Taubes).  For a smooth knot `K` in
`ℝ³` and a uni-trivalent graph without small loop, with any choice of the direction of each edge,
the pulled-back product of area forms is absolutely integrable on the space of configurations,
so that its integral is a finite real number.

Catalogue: qt-thm-w-botttaubes-convergence-of-configuration-space-in
Convention: the graph has named vertices, the univalent ones `Fin s` in their cyclic order; absolute integrability is for Lebesgue measure in the coordinates of `(S¹)^U × (ℝ³)^T`, the circle cut at one point.
First proved or stated (we believe): Bott, Taubes (1994), On the self-linking of knots. -/
theorem integrableOn_knotConfigurationDensity
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {t s : ℕ}
    (D : Diagram (Fin t) (Fin s)) (hD : D.IsLoopFree)
    (T : Finset ((Fin t × Fin 3) ⊕ Fin s)) (hT : D.IsEdgeDirection T) :
    IntegrableOn (D.knotConfigurationDensity T (K 0)) (D.knotConfigurationDomain (K 0)) :=
  sorry

/-- **The anomaly-corrected Bott–Taubes series is an invariant of isotopy.**  The integrals of
the diagrams without small loop on a knot and on lines converge absolutely; the product of the
integral on a knot with the class of the diagram depends neither on the directions of the edges
nor on the orientations of the vertices; and `Z(K) = Z_CS(K) exp (-(I(K; θ)/2) α)` takes equal
values on knots isotopic through smooth embeddings.  In particular `Z_CS` does so on isotopic
knots of vanishing Gauss integral.

Catalogue: qt-thm-w-anomaly-corrected-botttaubes-series-is-a-knot-is
Convention: a knot is a parametrised smooth embedding of the circle and isotopy is through such embeddings; `A([0,1];ℝ)` is read in `A(S¹;ℝ)` by closing the line.
First proved or stated (we believe): Altschuler, Freidel (1997), Vassiliev knot invariants and Chern–Simons perturbation theory to all orders (invariance, for framed knots); D. Thurston (1995), Integral expressions for the Vassiliev knot invariants (similar results, independently); Bott, Taubes (1994), On the self-linking of knots (convergence of the integrals). -/
theorem anomalyCorrectedSeries_eq_of_isotopicB :
    (∀ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (t s : ℕ)
      (D : Diagram (Fin t) (Fin s)), D.IsLoopFree →
      (∀ T : Finset ((Fin t × Fin 3) ⊕ Fin s), D.IsEdgeDirection T →
        IntegrableOn (D.knotConfigurationDensity T (K 0)) (D.knotConfigurationDomain (K 0)) ∧
        ∫ c in D.knotConfigurationDomain (K 0), D.knotConfigurationDensity T (K 0) c =
          D.knotConfigurationIntegral (K 0)) ∧
      ∀ v : Fin t,
        (D.reverseVertex v).knotConfigurationIntegral (K 0) • (D.reverseVertex v).closedClass ℝ =
          D.knotConfigurationIntegral (K 0) • D.closedClass ℝ) ∧
    (∀ (t m : ℕ) (D : Diagram (Fin t) (Fin (m + 2))), D.IsLoopFree →
      IntegrableOn D.anomalyDensity D.anomalyDomain) ∧
    ∀ K₀ K₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K₀.IsotopicB K₁ →
        anomalyCorrectedSeries ℝ K₀ = anomalyCorrectedSeries ℝ K₁ ∧
        (gaussSelfLinking K₀ = 0 → gaussSelfLinking K₁ = 0 →
          knotConfigurationSeries ℝ K₀ = knotConfigurationSeries ℝ K₁) :=
  sorry

/-- **Universality of the anomaly-corrected series.**  The series `Z(K)` depends only on the
isotopy class of the knot and is `Z_CS(K)` when the Gauss integral vanishes.  For every `n`, the
part `Z_n` is an invariant of order at most `n`: its extension to singular knots by
`Z(K_×) = Z(K_+) - Z(K_-)` vanishes on those with more than `n` double points; and on those with
`n` double points its image modulo the one-term relation is the class of the chord diagram.
Hence every real invariant of order at most `n` is a linear function of the parts of degree at
most `n`.

Catalogue: qt-thm-w-universality-of-the-anomaly-corrected-botttaubes
Convention: "`Z_m = 0` on singular knots with `n > m` double points" is said as: `Z_m` has order at most `m`; the one-term quotient is by diagrams with an edge between neighbouring legs; a linear map on `A_0 ⊕ ⋯ ⊕ A_n` is given by its restrictions to the summands.
First proved or stated (we believe): Altschuler–Freidel (1997), Vassiliev knot invariants and Chern–Simons perturbation theory to all orders; D. Thurston (1995), Integral expressions for the Vassiliev knot invariants. -/
theorem anomalyCorrectedSeries_universal :
    (∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' → anomalyCorrectedSeries ℝ K = anomalyCorrectedSeries ℝ K') ∧
    (∀ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      gaussSelfLinking K = 0 → anomalyCorrectedSeries ℝ K = knotConfigurationSeries ℝ K) ∧
    (∀ n : ℕ,
      (Knot.Link.IsVassilievOfOrderLE n
        fun K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 =>
          GradedCompletion.component (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) n
            (anomalyCorrectedSeries ℝ K)) ∧
      Vassiliev.IsSymbol n (fun K => oneTermPart ℝ n (anomalyCorrectedSeries ℝ K))
        (oneTermChordClass ℝ n)) ∧
    ∀ (n : ℕ), ∀ v ∈ Vassiliev.invariantsOfOrderLE ℝ 1 n, ∃ w : ℕ → ClosedSpace ℝ →ₗ[ℝ] ℝ,
      ∀ K, v K = ∑ m ∈ Finset.range (n + 1), w m
        (GradedCompletion.component (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) m
          (anomalyCorrectedSeries ℝ K)) :=
  sorry

end Jacobi
