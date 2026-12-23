import Canon.Bridge.Proofs.Manifold.OrientedHomeomorph
import Canon.Bridge.Proofs.ReshetikhinTuraev.ClosedInvariant

/-!
# The invariant of closed oriented manifolds

For a modular category over `ℂ` and a square root of its dimension, every closed oriented
3-manifold has one invariant, which oriented homeomorphisms keep.

## Main results

* `ReshetikhinTuraev.existsUnique_isInvariant`: exactly one invariant.
* `ReshetikhinTuraev.isInvariant_iff_of_homeomorphPreserves`: invariance.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff MatrixGroups

universe u v

namespace ReshetikhinTuraev

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : ℂ}

/-- Every closed oriented 3-manifold has exactly one invariant. -/
theorem existsUnique_isInvariant (hmod : TensorCat.IsModular ℂ θ)
    (hD : D ^ 2 = TensorCat.premodularDim ℂ θ) (M : BordismB.ClosedOrientedManifold 3) :
    ∃! z : ℂ, IsInvariant ℂ θ D M.carrier M.orientation z := by
  obtain ⟨τ, hτ, -⟩ := exists_closedInvariant hmod hD
  exact ⟨τ M, (hτ M _).2 rfl, fun _ hz => (hτ M _).1 hz⟩

/-- An orientation-preserving homeomorphism keeps the invariant. -/
theorem isInvariant_iff_of_homeomorphPreserves (hmod : TensorCat.IsModular ℂ θ)
    (hD : D ^ 2 = TensorCat.premodularDim ℂ θ) {M N : BordismB.ClosedOrientedManifold 3}
    {h : M.carrier ≃ₜ N.carrier} (hh : M.orientation.HomeomorphPreserves N.orientation h) (z : ℂ) :
    IsInvariant ℂ θ D M.carrier M.orientation z ↔ IsInvariant ℂ θ D N.carrier N.orientation z := by
  obtain ⟨τ, hτ, hiso, -⟩ := exists_closedInvariant hmod hD
  rw [hτ, hτ, hiso M N ⟨h, (M.orientation.homeomorphPreserves_toOther_iff N.orientation h).2 hh⟩]

end ReshetikhinTuraev
