import Canon.Bridge.Proofs.Hyperbolic.MarkedBasis
import Canon.Bridge.Proofs.Hyperbolic.Truncation

/-!
# The truncation marked by the boundary tori

A compact orientable manifold with boundary tori whose interior has a complete structure of finite
volume gives a horoball truncation of the group with one cusp for each torus, whose meridians and
longitudes are those of the marked tori.

## Main results

* `Hyperbolic.CompleteStructure.exists_markedTruncation`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups Manifold ContDiff

namespace Hyperbolic.CompleteStructure

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- The truncation at height two in coordinates of the cusps, marked so that the curve with
exponents `(p, q)` on each torus has slope `(p, q)` at the cusp with the same index. -/
theorem exists_markedTruncation {k : ℕ} (T : Manifold3.BoundaryTori M k)
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M) (S : CompleteStructure ((𝓡∂ 3).interior M))
    (hS : S.volume < ⊤) :
    ∃ (c : S.CuspBasis k) (g : Fin k → SL(2, ℂ)) (a b : Fin k → ℂ)
      (M₀ : Set (MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3))
      (e : Fin k → Canon.Torus → M₀)
      (H : Canon.IsHoroballTruncationBy (otherGroup S.Γ) g (fun _ => 2) a b Subtype.val e),
      (∀ γ : otherGroup S.Γ, ∃ A : SL(2, ℂ), Canon.UpperHalfSpace3.toIsometryEquiv A = γ.1) ∧
      (∀ i, otherGroupEquiv S.Γ (c.meridian i) = H.translation i 0 1) ∧
      (∀ i, otherGroupEquiv S.Γ (c.longitude i) = H.translation i 1 0) ∧
      ∀ j p q, S.HasSlope Subtype.val (T.curve j p q) (c.meridian j) (c.longitude j) p q := by
  obtain ⟨hΓ, -⟩ := S.exists_cuspBasis_interior hor hS
  obtain ⟨c, hslope⟩ := S.exists_cuspBasis_boundaryTori T hor hS
  obtain ⟨g, a, b, M₀, e, H, -, h₁, h₂, -⟩ := c.exists_isHoroballTruncationBy
  exact ⟨c, g, a, b, M₀, e, H, S.exists_toIsometryEquiv_eq_of_le hΓ, h₁, h₂, hslope⟩

end Hyperbolic.CompleteStructure

end
