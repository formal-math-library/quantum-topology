/-
Equivalences of 2-morphisms of `BrFus` are 3-morphisms of `BrFus`.
-/
import Canon.BraidedDualizability.SubEquivalence

/-!
# Equivalences between 2-morphisms of `BrFus`

An equivalence of categories preserves compact objects, so that both functors of an equivalence
between 2-morphisms of `BrFus` are 3-morphisms of it.

* `BraidedDualizability.three_of_equivalence`: both functors are 3-morphisms.
-/

universe u

namespace BraidedDualizability

open CategoryTheory PrTensor

variable {k : Type u} [Field k]

/-- An equivalence of categories preserves compact objects. -/
theorem preservesCompactObjects_of_isEquivalence {M N : Type (u + 1)} [Category.{u} M]
    [Category.{u} N] (F : M ⥤ N) [F.IsEquivalence] : PreservesCompactObjects F :=
  fun X hX => by
    have := Cardinal.fact_isRegular_aleph0
    exact (isCardinalPresentable_iff_of_isEquivalence X Cardinal.aleph0.{u} F).2 hX

/-- In a sub-4-category that is `BrFus`, both functors of an equivalence between two
2-morphisms are 3-morphisms. -/
theorem three_of_equivalence {S : SubBrTens k} (hS : S.IsBrFus) {X Y : S.Obj} {C D : S.One X Y}
    {M N : S.Two C D} (e : Bicategory.Equivalence M.1 N.1) : S.three e.hom ∧ S.three e.inv := by
  let E : M.1.carrier ≌ N.1.carrier :=
    CategoryTheory.Equivalence.mk e.hom.toHom.toBimoduleFunctor.toFunctor
      e.inv.toHom.toBimoduleFunctor.toFunctor
      { hom := e.unit.hom.1
        inv := e.unit.inv.1
        hom_inv_id := congrArg Subtype.val e.unit.hom_inv_id
        inv_hom_id := congrArg Subtype.val e.unit.inv_hom_id }
      { hom := e.counit.hom.1
        inv := e.counit.inv.1
        hom_inv_id := congrArg Subtype.val e.counit.hom_inv_id
        inv_hom_id := congrArg Subtype.val e.counit.inv_hom_id }
  have : e.hom.toHom.toBimoduleFunctor.toFunctor.IsEquivalence := E.isEquivalence_functor
  have : e.inv.toHom.toBimoduleFunctor.toFunctor.IsEquivalence := E.isEquivalence_inverse
  exact ⟨(hS.2.2.2.2 e.hom).2 (preservesCompactObjects_of_isEquivalence _),
    (hS.2.2.2.2 (M := N) (N := M) e.inv).2 (preservesCompactObjects_of_isEquivalence _)⟩

end BraidedDualizability
