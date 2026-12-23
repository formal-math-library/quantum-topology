import Canon.HigherFusion.Condensation.Proofs.FullSub.Completeness

/-!
# Full subobjects of injectively fibrant spaces

A full subobject of an injectively fibrant n-uple simplicial space consists of components, so it
is injectively fibrant.

## Main results

* `HigherFusion.Condensation.isInjectivelyFibrant_fullSub`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

/-- **A full subobject of an injectively fibrant space is injectively fibrant.** -/
theorem isInjectivelyFibrant_fullSub {n : ℕ} {X : NUpleSimplicialSpace.{u} n}
    (hX : Canon.IsInjectivelyFibrant X) (S : Set (SSet.π₀ (X.obj (op (zeroIndex n))))) :
    Canon.IsInjectivelyFibrant (fullSub X S) := by
  intro A B i hi hw v
  have : IsIso (toFullSubComponents X S) := NatIso.isIso_of_isIso_app _
  obtain ⟨w, hv⟩ := (fullSubComponents X S).isInjectivelyFibrant_space hX i hi hw
    (v ≫ toFullSubComponents X S)
  exact ⟨w ≫ inv (toFullSubComponents X S), by
    rw [← Category.assoc, hv, Category.assoc, IsIso.hom_inv_id, Category.comp_id]⟩

end HigherFusion.Condensation
