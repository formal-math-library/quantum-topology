/-
Decorated cobordisms are diffeomorphic over their parametrised ends.
-/
import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.Lemmas.DefectTQFT.Collar.Diffeomorphic

/-!
# Diffeomorphic decorated cobordisms

An isomorphism of cobordisms is an orientation-preserving diffeomorphism that respects the
parametrisations of the two ends.  Collars do not matter.

## Main results

* `DefectTQFT.isDiffeomorphic_iff_exists`: diffeomorphic decorated cobordisms.
-/

open BordismB CategoryTheory DGGPR
open scoped Manifold ContDiff

universe v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C}

/-- **Diffeomorphic decorated cobordisms**: the weights agree, and there is an
orientation-preserving diffeomorphism that respects the parametrised ends and carries graph to
graph. -/
theorem isDiffeomorphic_iff_exists {M M' : DecoratedCobordism S T} :
    M.IsDiffeomorphic M' ↔ M.weight = M'.weight ∧
      ∃ ψ : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ M'.toBordismB.carrier,
        M.toBordismB.orientation.Preserves M'.toBordismB.orientation ψ ∧
          (∀ x, ψ (M.toBordismB.inEnd x) = M'.toBordismB.inEnd x) ∧
          (∀ x, ψ (M.toBordismB.outEnd x) = M'.toBordismB.outEnd x) ∧
            M.graph.figure.map ψ = M'.graph.figure :=
  ⟨fun ⟨ψ, h, hf, hw⟩ => ⟨hw, ψ, h.1, h.apply_inEnd, h.apply_outEnd, hf⟩,
    fun ⟨hw, ψ, h, hi, ho, hf⟩ => isDiffeomorphic_of_ends ψ h hi ho hf hw⟩

end DefectTQFT
