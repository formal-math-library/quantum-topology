import Canon.Lemmas.FurtherNotions.PositiveDelooping

/-!
# The one-object delooping of a braided fusion category

A braided fusion category `A` with Müger centre `sVect` has a one-object delooping: the monoidal
2-category with one object in which the endomorphisms of the unit are `A`.  Its completion is the
2-category of `A`-modules.

## Main definitions

* `HigherFusion.delooping k`: the one-object delooping, as a functor to contexts on one object.

## Main results

* `HigherFusion.exists_delooping`: what characterises the one-object delooping, and its existence.
-/

universe u

open CategoryTheory ShortProofs.HigherFusion.WittVertices

namespace HigherFusion

variable (k : Type u) [Field k]

/-- There is a functor `F`, the one-object delooping, from braided fusion categories with Müger
centre `sVect` to contexts on one object, such that the 2-category of `F A` has only one object and
`A` is the category of endomorphisms of its unit: by a braided equivalence over `sVect` that is
natural in `A` and universal among those to endomorphisms of the unit of a context. -/
theorem exists_delooping :
    ∃ (F : SVectNondegenerate k ⥤ WittContext.{u, u} k 0)
      (η : 𝟭 (SVectNondegenerate k) ⟶ F ⋙ WittContext.endUnitFunctor),
      ∀ A : SVectNondegenerate k,
        (∀ x y : (F.obj A).1.toGrayCat.hom 0 0, x = y) ∧
          ∀ (X : WittContext.{u, u} k 0) (f : A ⟶ WittContext.endUnitFunctor.obj X),
            ∃! Φ : F.obj A ⟶ X, η.app A ≫ WittContext.endUnitFunctor.map Φ = f :=
  ⟨positiveDelooping k, positiveUnit k,
    fun _ => ⟨fun _ _ => rfl, fun _ => bijective_compPositive.existsUnique⟩⟩

/-- The one-object delooping of a braided fusion category `A` with Müger centre `sVect`, as a
functor of `A` and compatible braided equivalences: the monoidal 2-category with one object in
which the endomorphisms of the unit are `A`, composed by the tensor product and interchanged by the
braiding.  It is a linear Gray monoid with the map from `sVect` that identifies the Müger centre.
It has one object, and `A` is the category of endomorphisms of its unit, universally
(`HigherFusion.exists_unit_delooping`); this property determines the delooping as a functor
(`HigherFusion.nonempty_iso_delooping_iff`).

See more: dhjnppry-classification-fusion-2 p.22
See more: douglas-reutter-fusion-2-categories-4-manifolds p.43
See more: johnson-freyd-reutter-minimal-nondegenerate-extensions p.6
Convention: in the setting of p.9, for categories nondegenerate over `sVect` and their equivalences; the one-object delooping before completion, given by its universal property as left adjoint of taking endomorphisms of the unit, which fixes it up to unique isomorphism. -/
noncomputable def delooping : SVectNondegenerate k ⥤ WittContext.{u, u} k 0 :=
  (exists_delooping k).choose

end HigherFusion
