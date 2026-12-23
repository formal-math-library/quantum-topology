/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Assembly
import Canon.Bridge.Proofs.MullerSkein.Main
import Canon.Cluster.Scattering.ThetaBasis.Statements

/-!
# Bracelets bases are theta bases: proof

The quantum bracelets of the localized skein algebra of a triangulated marked surface are the
quantum theta functions of the seed of the triangulation.
-/

open scoped Manifold ContDiff LaurentPolynomial

universe u z

namespace Skein.MullerSkein

/-- **Theorem of Mandel and Qin**: bracelets bases are theta bases.

Route: the theorem is carried along the isomorphism of the algebra of links with the skein algebra
of marked tangles, `Canon.IdealTriangulation.exists_bijective_algHom_liftValue`, which sends the
bracelets of laminations to the bracelet classes (`Canon.MarkedSurface.isBraceletClass_comparison`).
The skew field of fractions, the seed and Muller's embedding in its quantum torus are
`Canon.IdealTriangulation.exists_isSkewFieldOfFractions_and_seed`; the scattering diagram of the
seed is `Cluster.IsScalarCompatible.exists_isQuantumClusterDiagram`, and a theta function is the
finite theta series of the diagram by
`Cluster.QuantumSeed.finite_support_and_eq_of_isThetaFunction`.  The bracelet of a lamination is
pointed at the exponent of its colouring
(`Canon.MarkedSurface.IntegerLamination.exists_isKeySupport_quantumBracelet`) and so a theta
function (`Canon.MarkedSurface.IntegerLamination.isThetaFunction_quantumBracelet`); every
exponent is that of a lamination with weights of any sign on the boundary curves
(`Canon.MarkedSurface.exists_lamination_sum_colourExponent_eq`), so the theta functions are the
products of bracelets and frozen monomials
(`Canon.IdealTriangulation.IsTriangulationSeed.setOf_isThetaFunction_eq`).
Departure: there is no reduction to cutting along arcs or to annuli; that a bracelet is a theta
function is shown by the criterion of the key inequalities in the seeds of all triangulations. -/
theorem bracelets_eq_thetaFunctions_proved
    {S : Type u} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (U : TopologicalSpace.Opens S) (MS : Skein.MarkedSurface S ((U : Set S)ᶜ))
    (hb : ((𝓡∂ 2).boundary S).Nonempty)
    (h1 : ∀ s ∈ (𝓡∂ 2).boundary S,
      ((U : Set S)ᶜ ∩ connectedComponentIn ((𝓡∂ 2).boundary S) s).Nonempty)
    {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
    (Δ : Surface.IdealTriangulation U F E)
    (v : ℤ[T;T⁻¹]ˣ) (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hΔ : IsTriangulation MS.orientation Δ) :
    (∃ (K : Type u) (_ : DivisionRing K) (_ : Algebra ℤ[T;T⁻¹] K)
        (φ : mullerSkeinAlgebra MS.orientation ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2) →ₐ[ℤ[T;T⁻¹]] K),
        IsSkewFieldOfFractions φ.toRingHom) ∧
      ∀ {K : Type z} [DivisionRing K] [Algebra ℤ[T;T⁻¹] K]
        (φ : mullerSkeinAlgebra MS.orientation ((U : Set S)ᶜ) ℤ[T;T⁻¹] (v ^ 2) →ₐ[ℤ[T;T⁻¹]] K),
        IsSkewFieldOfFractions φ.toRingHom →
        ∃ (ex : Finset E) (Sd : Cluster.QuantumSeed v K ex) (L : Subalgebra ℤ[T;T⁻¹] K),
          IsTriangulationSeed MS.orientation v Δ φ Sd ∧
          IsLocalizedAlgebra MS.orientation v Δ φ L ∧ L ≤ Sd.upperClusterAlgebra ∧
          L ≤ Sd.quantumTorus ∧
          (∃ 𝔇 : Cluster.ScatteringDiagram Sd.B ℤ[T;T⁻¹],
            𝔇.IsQuantumClusterDiagram (v ^ 4)) ∧
          ∀ 𝔇 : Cluster.ScatteringDiagram Sd.B ℤ[T;T⁻¹], 𝔇.IsQuantumClusterDiagram (v ^ 4) →
            ∀ Q : E → ℝ, LinearIndependent ℚ Q →
              Q ∈ interior (Cluster.positiveChamber ex) →
              (∀ m : E → ℤ, (Function.support (𝔇.quantumTheta (v ^ 4) Q m)).Finite) ∧
              {y : Sd.quantumTorus | IsLocalizedBracelet MS.orientation v Δ φ L (y : K)} =
                {y : Sd.quantumTorus | ∃ m : E → ℤ,
                  (y : K) = ∑ᶠ a : E → ℤ, 𝔇.quantumTheta (v ^ 4) Q m a • Sd.M a} :=
  bracelets_eq_thetaFunctions_of_comparison U MS hb h1 Δ v hv hΔ fun _ hM T =>
    T.exists_bijective_algHom_liftValue hM v

end Skein.MullerSkein
