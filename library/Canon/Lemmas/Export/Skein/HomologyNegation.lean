/-
A map inverting the abelianised fundamental group negates first homology.
-/
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# From the abelianised fundamental group to first homology

For a path-connected space, a map that inverts the abelianised fundamental group along some path
back to the base point acts on first integral homology as minus the identity.

## Main results

* `Export.homologyMap_eq_neg_of_abelianization_eq_inv`
-/

universe u

open CategoryTheory

namespace Export

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] {B₀ : ModuleCat.{u} ℤ}

/-- If the endomorphism induced along a path inverts every class of the abelianised fundamental
group, the map on first homology is minus the identity. -/
theorem homologyMap_eq_neg_of_abelianization_eq_inv (ψ : B₀ ≃ₗ[ℤ] ℤ) (f : C(X, X)) {x : X}
    (p : Path (f x) x)
    (h : ∀ a : FundamentalGroup X x,
      Abelianization.of (FundamentalGroup.fundamentalGroupMulEquivOfPath p
        (FundamentalGroup.map f x a)) = (Abelianization.of a)⁻¹) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj B₀).map
      (TopCat.ofHom f)).hom = -LinearMap.id := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨a, rfl⟩ := Hurewicz.loopClass_surjective ψ x c
  rw [Hurewicz.loopClass_map, LinearMap.neg_apply, LinearMap.id_apply, ← map_neg,
    ← Hurewicz.loopClass_fundamentalGroupMulEquivOfPath ψ p]
  refine ((Hurewicz.loopClass_eq_iff ψ x _ (a.toMul)⁻¹).2 ?_)
  rw [map_inv]
  exact h a.toMul

end Export
