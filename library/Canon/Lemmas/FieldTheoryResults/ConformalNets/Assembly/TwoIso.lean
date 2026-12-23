/-
Invertible 2-morphisms from their components.
-/
import Canon.FieldTheoryResults.ConcreteTwoCategory.SymmetricMonoidal

/-!
# Invertible 2-morphisms of symmetric monoidal categories

A family of isomorphisms at the objects between two symmetric monoidal functors is an invertible
2-morphism when it is natural and compatible with the comparisons of units and of tensor products.
An invertible 2-morphism followed by an automorphism of the identity is one.

## Main results

* `FieldTheoryResults.ConcreteTwoCategory.isTwoIso_smc`: the criterion.
* `FieldTheoryResults.ConcreteTwoCategory.IsTwoIso.trans_app`: the composite with an automorphism.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace FieldTheoryResults.ConcreteTwoCategory

/-- **A natural monoidal family of isomorphisms is an invertible 2-morphism.** -/
theorem isTwoIso_smc {X Y : smc.{u, v}.Obj} (f g : X ⟶ Y)
    (φ : ∀ x, Hom.obj f x ≅ Hom.obj g x)
    (natural : ∀ {x y : X.carrier} (m : x ⟶ y),
      Hom.map f m ≫ (φ y).hom = (φ x).hom ≫ Hom.map g m)
    (monoidal : @NatTrans.IsMonoidal _ _ X.str.monoidal _ _ Y.str.monoidal f.toFunctor g.toFunctor
      (NatIso.ofComponents φ natural).hom f.str.toLaxMonoidal g.str.toLaxMonoidal) :
    IsTwoIso f g φ :=
  ⟨NatIso.ofComponents φ natural, monoidal, fun _ => rfl⟩

/-- An invertible 2-morphism followed by an automorphism of the identity is one. -/
theorem IsTwoIso.trans_app {K : ConcreteTwoCategory.{u, v}} {X Y : K.Obj} {f g : X ⟶ Y}
    {φ : ∀ x, Hom.obj f x ≅ Hom.obj g x} (h : IsTwoIso f g φ) (α : 𝟭 Y.carrier ≅ 𝟭 Y.carrier)
    (hα : K.IsTwoCell (K.idStr Y.str) (K.idStr Y.str) α.hom) :
    IsTwoIso f g fun x => φ x ≪≫ α.app (Hom.obj g x) := by
  obtain ⟨a, ha, h⟩ := h
  have hw := K.twoCell_whiskerLeft g.str hα
  rw [K.compStr_id] at hw
  exact ⟨a ≪≫ Functor.isoWhiskerLeft g.toFunctor α, K.twoCell_comp ha hw, fun x =>
    Iso.ext (congrArg (· ≫ α.hom.app (Hom.obj g x)) (congrArg Iso.hom (h x)))⟩

end FieldTheoryResults.ConcreteTwoCategory
