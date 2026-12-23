/-
The anomaly of Bott and Taubes and universality: statements.
-/
import Canon.Jacobi.KnotCorrectedSeries
import Canon.Jacobi.OneTermPart
import Canon.Jacobi.Primitive
import Canon.Vassiliev.Symbol

/-!
# The anomaly correction of configuration space integrals: statements

* `Jacobi.exists_anomaly_knotConfigurationSeries`: some series of connected diagrams makes the
  series of configuration space integrals an invariant of isotopy.
* `Jacobi.oneTermPart_anomalyCorrectedSeries_universal`: the corrected series modulo the one-term
  relation is universal among real invariants of finite type.
-/

open MeasureTheory
open scoped Manifold

namespace Jacobi

/-- **The anomaly correction makes the Bott–Taubes series an isotopy invariant.**  The integrals
converge absolutely, their products with the classes of the diagrams do not depend on the
auxiliary choices, and for some series `α` of connected diagrams without a term of degree zero
`Z_BT(K₁) = exp ((W(K₁) - W(K₀)) α) · Z_BT(K₀)` for isotopic knots, `W` the writhe; equivalently
`exp (-W(K) α) · Z_BT(K)` takes one value on each isotopy class.

Catalogue: qt-thm-w-anomaly-correction-makes-the-botttaubes-series-a
Convention: `Z_BT` is `Jacobi.knotConfigurationSeries`, `W` is `Jacobi.gaussSelfLinking`, both orders of a pair; a connected diagram of degree `n` has at most `2n` univalent vertices.
First proved or stated (we believe): Altschuler–Freidel (1996), Vassiliev knot invariants and Chern-Simons perturbation theory to all orders; D. Thurston (1995), Integral expressions for the Vassiliev knot invariants. -/
theorem exists_anomaly_knotConfigurationSeries :
    (∀ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (t s : ℕ)
      (D : Diagram (Fin t) (Fin s)), D.IsLoopFree →
      (∀ T : Finset ((Fin t × Fin 3) ⊕ Fin s), D.IsEdgeDirection T →
        IntegrableOn (D.knotConfigurationDensity T (K 0)) (D.knotConfigurationDomain (K 0)) ∧
        ∫ c in D.knotConfigurationDomain (K 0), D.knotConfigurationDensity T (K 0) c =
          D.knotConfigurationIntegral (K 0)) ∧
      ∀ v : Fin t,
        (D.reverseVertex v).knotConfigurationIntegral (K 0) • (D.reverseVertex v).closedClass ℝ =
          D.knotConfigurationIntegral (K 0) • D.closedClass ℝ) ∧
    ∃ α : GradedCompletion (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle),
      GradedCompletion.component (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) 0 α
        = 0 ∧
      (∀ n : ℕ,
        GradedCompletion.component (TangleSpace.degreePart ℝ fun _ : Unit => SiteKind.circle) n α ∈
          primitiveFiltration ℝ n (2 * n)) ∧
      ∀ K₀ K₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K₀.IsotopicB K₁ →
          knotConfigurationSeries ℝ K₁ =
            GradedCompletion.exp ((gaussSelfLinking K₁ - gaussSelfLinking K₀) • α) *
              knotConfigurationSeries ℝ K₀ ∧
          GradedCompletion.exp (-gaussSelfLinking K₁ • α) * knotConfigurationSeries ℝ K₁ =
            GradedCompletion.exp (-gaussSelfLinking K₀ • α) * knotConfigurationSeries ℝ K₀ :=
  sorry

/-- **Universality of the anomaly-corrected Chern–Simons series** (Altschuler and Freidel).  In
the completed algebra of diagrams on the circle modulo AS, IHX, STU and the one-term relation,
the corrected series is an invariant of isotopy, its part of degree `n` is an invariant of order
at most `n`, and every real invariant `v` of order at most `n` is `W (Z_CS(K))` for a linear map
`W` that does not see the degrees above `n` and agrees in degree `n` with the weight system
of `v`.

Catalogue: qt-thm-w-universality-of-the-anomaly-corrected-chernsimon
Convention: Altschuler and Freidel's anomaly `α` is half of `Jacobi.bottTaubesAnomaly`, so `exp (-I₁ α) Z_BT` is `Jacobi.anomalyCorrectedSeries`, read degree by degree modulo the one-term relation; chord diagrams are read in `A_n` by `Jacobi.oneTermChordClass`.
First proved or stated (we believe): Altschuler–Freidel (1996), Vassiliev knot invariants and Chern-Simons perturbation theory to all orders; D. Thurston (1995), Integral expressions for the Vassiliev knot invariants. -/
theorem oneTermPart_anomalyCorrectedSeries_universal :
    (∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB K' → ∀ n : ℕ,
        oneTermPart ℝ n (anomalyCorrectedSeries ℝ K) =
          oneTermPart ℝ n (anomalyCorrectedSeries ℝ K')) ∧
    (∀ n : ℕ, Knot.Link.IsVassilievOfOrderLE n
      fun K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 =>
        oneTermPart ℝ n (anomalyCorrectedSeries ℝ K)) ∧
    ∀ (n : ℕ), ∀ v ∈ Vassiliev.invariantsOfOrderLE ℝ 1 n,
      ∃ W : ((m : ℕ) → ClosedSpace.FIQuotient ℝ m) →ₗ[ℝ] ℝ,
        (∀ z, (∀ m ≤ n, z m = 0) → W z = 0) ∧
        Vassiliev.IsSymbol n v (fun D => W (Pi.single n (oneTermChordClass ℝ n D))) ∧
        ∀ K, v K = W fun m => oneTermPart ℝ m (anomalyCorrectedSeries ℝ K) :=
  sorry

end Jacobi
