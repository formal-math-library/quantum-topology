/-
Admissible decorated cobordisms have identities, composites and disjoint unions.
-/
import Canon.Lemmas.DGGPR.Operations.Cylinder
import Canon.Lemmas.DGGPR.Operations.Gluing
import Canon.Lemmas.DGGPR.Operations.Union

/-!
# Operations on admissible decorated cobordisms

Admissible decorated cobordisms coloured by a category have identities, composites and disjoint
unions.

## Main results

* `DGGPR.exists_admissible_operations`: the three operations.
-/

open scoped Manifold
open CategoryTheory MonoidalCategory BordismB

universe v u

namespace DGGPR

/-- **Admissible decorated cobordisms have identities, composites and disjoint unions.** -/
theorem exists_admissible_operations {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] :
    (∀ S : DecoratedSurface C, ∃ X : DecoratedCobordism S S, X.IsAdmissible ∧
        X.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _)) ∧
      (∀ {S S' S'' : DecoratedSurface C} (M : DecoratedCobordism S S')
        (M' : DecoratedCobordism S' S''), M.IsAdmissible → M'.IsAdmissible →
          ∃ X : DecoratedCobordism S S'', X.IsAdmissible ∧ M.IsGluing M' X) ∧
      ∀ {S S' T T' : DecoratedSurface C} (M : DecoratedCobordism S S')
        (M' : DecoratedCobordism T T'), M.IsAdmissible → M'.IsAdmissible →
          ∃ X : DecoratedCobordism (S.sum T) (S'.sum T'),
            X.IsAdmissible ∧ M.IsDisjointUnion M' X :=
  ⟨DecoratedCobordism.exists_isMappingCylinder_refl,
    fun M M' hM hM' =>
      let ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing M M'
      ⟨X, hX.isAdmissible hM hM', hX⟩,
    fun M M' hM hM' =>
      let ⟨X, hA, hX⟩ := DecoratedCobordism.exists_isDisjointUnion M M'
      ⟨X, hA hM hM', hX⟩⟩

end DGGPR
