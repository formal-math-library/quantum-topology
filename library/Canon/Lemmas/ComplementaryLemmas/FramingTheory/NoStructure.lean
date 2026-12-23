import Canon.FactorizationHomology.FramedExcision
import Canon.Lemmas.InfinityCat.MonoLocal

/-!
# Manifolds without structure

The structure without data is local: there is exactly one family of framings of any open balls.

## Main results

* `ComplementaryLemmas.hasLocalFramings_id`
-/

universe u

open CategoryTheory SSet InfinityCat FactorizationHomology

namespace ComplementaryLemmas

/-- The structure without data, the identity of the ∞-category of manifolds, is local. -/
theorem hasLocalFramings_id (n : ℕ) : HasLocalFramings n (MfldOp.proj.{u} n) (𝟙 (MfldOp.{u} n))
    (Category.id_comp _) := fun M => by
  have h : IsFramingTheory.forget n (MfldOp.proj.{u} n) (𝟙 (MfldOp.{u} n)) (Category.id_comp _) =
      𝟙 _ := by
    rw [← cancel_mono (underlying (MfldOp.proj.{u} n)).ι]
    rfl
  rw [h]
  have : Mono (Over.mk (𝟙 (underlying (MfldOp.proj.{u} n) : SSet.{u+1}))).hom :=
    inferInstanceAs (Mono (𝟙 _))
  exact SSet.isLocalAlong_of_mono _ (MorphismProperty.id_mem leftHornInclusions.rlp _)
    fun _ => ⟨Over.homMk (embeddedManifolds n M)⟩

end ComplementaryLemmas
