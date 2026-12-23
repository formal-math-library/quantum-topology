import Canon.CategoryTheory.Monoidal.Fusion.ProjectiveCentralizer.BalancedFunctor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

universe v u v₂ u₂

namespace CategoryTheory

open MonoidalCategory

namespace RibbonCategory

variable {R : Type u} [Category.{v} R] [MonoidalCategory R] [BraidedCategory R]
  [RightRigidCategory R] [RibbonCategory R]

/-- `(R, G)` is a *free ribbon category on one object* (the "universal ribbon category"),
relative to ribbon categories `D : Type u₂` with `Category.{v₂} D`: for every such `D` and every
object `X : D` there is a braided monoidal functor `F : R ⥤ D` preserving the twist with
`F G = X`, and any two such functors are related by a unique monoidal natural isomorphism that is
the identity on `G`.
EGNO (Remark 8.10.3) describes the universal ribbon category as the ribbon category determined
by this universal property. Reading the source's "uniquely determined" as uniqueness up to a
unique monoidal natural isomorphism is a choice made here
(`MonoidalSignature.Interpretation.IsFree`); the source does not say which uniqueness it means.
The source's "natural" gets no clause of its own.
Not claimed: that the category of framed tangles is free in this sense; that freeness relative to
one pair `u₂, v₂` gives freeness relative to another.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Remark 8.10.3, pdf p. 233.
See more: Lurie, On the classification of topological field theories, Example 4.4.14, pdf p. 110.
Catalogue: qt-def-free-ribbon-category-on-one-object. -/
def IsFreeOnObject (G : R) : Prop :=
  ∀ (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
    [RightRigidCategory D] [RibbonCategory D] (X : D),
    (∃ (F : R ⥤ D) (_ : F.Braided), F.IsBalanced ∧ F.obj G = X) ∧
    ∀ (F F' : R ⥤ D) (_ : F.Braided) (_ : F'.Braided), F.IsBalanced → F'.IsBalanced →
      ∀ (h : F.obj G = X) (h' : F'.obj G = X),
        ∃! θ : F ≅ F', NatTrans.IsMonoidal θ.hom ∧ θ.hom.app G = eqToHom (h.trans h'.symm)

end RibbonCategory

end CategoryTheory
