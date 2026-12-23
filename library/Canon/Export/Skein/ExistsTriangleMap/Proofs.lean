import Canon.Export.Skein.ExistsTriangleMap.Statements
import Canon.Lemmas.Export.Skein.TriangleMap
import Canon.Lemmas.Skein.EdgeStateSum
import Canon.Lemmas.Surface.IdealRealization.Hausdorff

/-!
# The quantum trace of the ideal triangle: proof
-/

open scoped Manifold ContDiff
open MulOpposite Skein

noncomputable section

namespace Export

/-- The stated skein algebra of an ideal triangle maps to the opposite of its Chekhov–Fock algebra
with the standard corner values and monomial values on stated tangles.

Route: `Export.exists_triangleMap_op`, which reads Lê's presentation of the stated skein algebra
of the triangle (`Skein.StatedSkein.exists_algEquiv_triangleAlgebra`) into the triangle trace of
the presented algebra and takes Bonahon–Wong's Lemma 25 for one triangle from
`Skein.StatedSkein.exists_cornerHom_op_symm_mk_of_isVerticalArc`. The exponents are read with
`Skein.StatedTangle.card_sub_card_eq_stateSum`. Departure: the older `exists_triangleMap`, by
values in a slab model, is not used. -/
theorem exists_triangleMap_proved {R : Type*} [CommRing R] (w : Rˣ) {D : Type*}
    [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
    {o : Manifold.Orientation (𝓡∂ 2) D} {τ : Surface.IdealTriangulation D Unit (Fin 3)}
    (hτ : Surface.IsIdealTriangle o τ) :
    ∃ g : StatedSkein o R w⁻¹ →ₐ[R] (ChekhovFock R w τ.side)ᵐᵒᵖ,
      (∀ (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ) (ε₁ ε₂ : ℤˣ) (k : Fin 3),
        K.IsVerticalArc p₁ p₂ ε₁ ε₂ → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
        p₂.1 ∈ τ.edgeSet (τ.side () k) →
        g (StatedSkein.mk o R w⁻¹ K) = op (triangleArcValue w τ.side () k ε₁ ε₂)) ∧
      ∀ K : StatedSurfaceTangle (𝓡∂ 2) D, ∃ c : R,
        g (StatedSkein.mk o R w⁻¹ K) =
          op (c • ChekhovFock.monomial w τ.side fun e => endStateSum K (τ.edgeSet e)) := by
  have := τ.t2Space
  obtain ⟨g, -, hcorner, hmon⟩ := exists_triangleMap_op (o := o) w hτ.2.2
  refine ⟨g, fun K p₁ p₂ ε₁ ε₂ k hK h₁ h₂ => unop_injective ?_, fun K => ?_⟩
  · rw [unop_op, hcorner k ε₁ ε₂ K p₁ p₂ hK h₁ h₂, triangleArcValue]
  · obtain ⟨c, hc⟩ := hmon K
    refine ⟨c, unop_injective ?_⟩
    rw [unop_op, hc]
    exact congrArg (c • ChekhovFock.monomial w τ.side ·)
      (funext fun e => (StatedTangle.card_sub_card_eq_stateSum K (τ.edgeSet e)).symm)

end Export

end
