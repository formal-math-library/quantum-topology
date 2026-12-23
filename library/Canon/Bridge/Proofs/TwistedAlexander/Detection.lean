/-
Twisted Alexander polynomials detect fibred 3-manifolds, given their inputs.
-/
import Canon.Bridge.Proofs.TwistedAlexander.FibredOfPolynomials
import Canon.Bridge.Proofs.TwistedAlexander.KernelOfMonic
import Canon.Bridge.Proofs.TwistedAlexander.PrimitiveReduction
import Canon.Bridge.Proofs.TwistedAlexander.SphereSide

/-!
# Detection of fibred classes

Let all twisted Alexander polynomials of a non-trivial class of a compact oriented 3-manifold
bounded by tori be monic of full breadth.  The class is a multiple of an epimorphism with the
same property, whose kernel is finitely generated when the group is residually finite (the
polynomials are symmetric by duality); spheres with a simply connected side bound balls by the Poincaré
conjecture, so the epimorphism fibres.

* `TwistedAlexanderB.fibersOverCircle_of_residuallyFinite`: the theorem from these inputs.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace TwistedAlexanderB

/-- **Twisted Alexander polynomials detect fibred 3-manifolds**, given residual finiteness of the
group and the Poincaré conjecture. -/
theorem fibersOverCircle_of_residuallyFinite
    (hpoinc : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
      Manifold.IsOrientableB (𝓡 3) M → ∀ x : M, Finite (FundamentalGroup M x) →
        Riemannian.IsSphericalSpaceForm 3 M ∧
          (SimplyConnectedSpace M →
            Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 3) N)
    {k : ℕ} (hbd : Nonempty (Manifold3.BoundaryTori N k))
    (x₀ : N) [Group.ResiduallyFinite (FundamentalGroup N x₀)]
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (hφ : φ ≠ 1)
    (h : ∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G),
      Surjective α →
      ∃ Δ : LaurentPolynomial ℤ,
        IsModuleOrder φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧ Δ.IsMonic ∧
        WithBot.map (Nat.cast : ℕ → ℕ∞) Δ.breadth =
          ((Nat.card G * Manifold3.thurstonNormOfHom φ +
            ((1 + (AlgebraicTopology.bettiNumber 3 N).toNat) *
              (φ.comp α.ker.subtype).divisibility : ℕ) : ℕ∞) : WithBot ℕ∞)) :
    Manifold3.FibersOverCircle φ := by
  obtain ⟨τ⟩ := hbd
  refine fibersOverCircle_of_forall_surjective o (fun ψ hψ hc => ?_) φ hφ h
  refine fibersOverCircle_of_fg_ker_of_ne_zero o hψ
    (fg_ker_of_isMonic_and_breadth o τ hψ hc) (fun G _ _ α hα => ?_)
    fun c p hc' hsep hside => boundsBall_of_nullhomotopic_side hpoinc o τ hc' hsep hside
  obtain ⟨Δ, hΔ, ⟨n, -, hn⟩, -⟩ := hc G α hα
  exact ⟨Δ, hΔ, fun h0 => hn.ne_zero (by simp [h0])⟩

end TwistedAlexanderB

end
