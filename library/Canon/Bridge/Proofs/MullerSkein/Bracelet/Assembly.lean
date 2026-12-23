/-
Bracelets bases are theta bases, given the comparison of the two algebras for the models.
-/
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Core
import Canon.Bridge.Proofs.MullerSkein.Bracelet.Reduction
import Canon.Skein.MarkedSurface

/-!
# Bracelets and theta functions from the comparison

A triangulated marked surface in any universe has a model, and for the model the isomorphism of
the algebra of links with the skein algebra carries the bases over. So the theorem on bracelets
and theta functions needs only this isomorphism for the models.

## Main results

* `Skein.MullerSkein.bracelets_eq_thetaFunctions_of_comparison`: the theorem from the comparison.
-/

open scoped Manifold ContDiff LaurentPolynomial

universe u z

noncomputable section

namespace Skein.MullerSkein

/-- The quantum bracelets are the quantum theta functions, given the comparison isomorphism for
the models. -/
theorem bracelets_eq_thetaFunctions_of_comparison
    {S : Type u} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (U : TopologicalSpace.Opens S) (MS : Skein.MarkedSurface S ((U : Set S)ᶜ))
    (hb : ((𝓡∂ 2).boundary S).Nonempty)
    (h1 : ∀ s ∈ (𝓡∂ 2).boundary S,
      ((U : Set S)ᶜ ∩ connectedComponentIn ((𝓡∂ 2).boundary S) s).Nonempty)
    {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]
    (Δ : Surface.IdealTriangulation U F E)
    (v : ℤ[T;T⁻¹]ˣ) (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hΔ : IsTriangulation MS.orientation Δ)
    (hcomp : ∀ (M : Canon.MarkedSurface) (hM : M.BoundaryMarked), Canon.IdealTriangulation M →
      ∃ ψ : Canon.MarkedSurface.MullerAlgebra M ℤ[T;T⁻¹] v →ₐ[ℤ[T;T⁻¹]] Skein.MullerSkein
          (Manifold.Orientation.ofOther M.orientation) (M.marked : Set M.carrier) ℤ[T;T⁻¹] (v ^ 2),
        Function.Bijective ψ ∧ ∀ L, ψ (Canon.MarkedSurface.MullerAlgebra.mk ℤ[T;T⁻¹] v L) =
          Canon.MarkedSurface.liftValue hM (Manifold.Orientation.ofOther M.orientation) v L) :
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
  bracelets_eq_thetaFunctions_of_model U MS hb h1 Δ v hΔ fun M hM _ Δ₀ hΔ₀ =>
    M.exists_seed_and_setOf_isLocalizedBracelet_eq hM Δ₀ hΔ₀ hv (hcomp M hM)

end Skein.MullerSkein
