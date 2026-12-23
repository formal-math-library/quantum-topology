/-
The cup product pairing of a disjoint union of surfaces.
-/
import Canon.Lemmas.Bordism.Lagrangian

/-!
# The cup product pairing of a disjoint union of surfaces
-/

open AlgebraicTopology Set

universe u w

namespace BordismB.ClosedOrientedManifold

variable {M N : ClosedOrientedManifold 2}

/-- The orthogonal sum of the cup product pairings of two closed oriented surfaces on their first
cohomologies, with coefficients in a commutative ring, is the cup product pairing of their
disjoint union. -/
theorem IsCupPairing.sumForm {R : Type*} [CommRing R]
    {β₁ : LinearMap.BilinForm R (singularCohomologyB R M.carrier R 1)}
    {β₂ : LinearMap.BilinForm R (singularCohomologyB R N.carrier R 1)}
    (h₁ : M.IsCupPairing (p := 1) (q := 1) R β₁) (h₂ : N.IsCupPairing (p := 1) (q := 1) R β₂) :
    (M.sum N).IsCupPairing (p := 1) (q := 1) R (singularCohomologyB.sumForm β₁ β₂) := by
  obtain ⟨z₁, hz₁, hβ₁⟩ := h₁
  obtain ⟨z₂, hz₂, hβ₂⟩ := h₂
  exact ⟨_, hz₁.sum hz₂, singularCohomologyB.sumForm_mk_mk hβ₁ hβ₂⟩

end BordismB.ClosedOrientedManifold
