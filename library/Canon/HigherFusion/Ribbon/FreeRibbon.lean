import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Free ribbon categories on an object

## Main definitions

* `HigherFusion.IsFreeRibbonOn θ P`: the ribbon category with the twist `θ` is free on `P`.
-/

open CategoryTheory MonoidalCategory

universe v u w₁ w₂

namespace HigherFusion

/-- A braided monoidal category with right duals, which by the braiding are left duals too, and a
twist `θ` is the free ribbon category on its object `P` when it is a ribbon category such that, in
every ribbon category, each object is up to isomorphism the image of `P` under a ribbon functor, and
an isomorphism between the images of `P` under two ribbon functors extends to exactly one monoidal
natural isomorphism of the functors. So evaluation at `P` is an equivalence from the groupoid of
ribbon functors onto that of objects. It is then the category of framed tangles, up to a braided
equivalence that preserves the twists and takes the strand to `P`:
`HigherFusion.isFreeRibbonOn_iff_exists_isEquivalence`.

See more: egno-tensor-categories p.233
Convention: the source's universal ribbon category; its ribbon functors are unique up to a unique monoidal isomorphism fixed at the generator, so values at P are taken up to given isomorphism; ribbon categories are braided monoidal categories with duals and a ribbon structure, with no linearity, of every size. -/
def IsFreeRibbonOn {C : Type w₂} [Category.{w₁} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (P : C) : Prop :=
  TensorCat.IsRibbon θ ∧
    ∀ (E : Type u) [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] [RigidCategory E]
      (θE : 𝟭 E ≅ 𝟭 E), TensorCat.IsRibbon θE →
      (∀ X : E, ∃ (F : C ⥤ E) (_ : F.Braided),
        TensorCat.IsRibbonFunctor F θ θE ∧ Nonempty (F.obj P ≅ X)) ∧
      ∀ (F G : C ⥤ E) [F.Braided] [G.Braided],
        TensorCat.IsRibbonFunctor F θ θE → TensorCat.IsRibbonFunctor G θ θE →
        ∀ e : F.obj P ≅ G.obj P,
          ∃! α : F ≅ G, NatTrans.IsMonoidal α.hom ∧ α.hom.app P = e.hom

end HigherFusion
