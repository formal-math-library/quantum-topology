import Canon.CategoryTheory.Monoidal.Fusion.Symmetric
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic
import Canon.CategoryTheory.Monoidal.Center.Unitary

universe w v u v₁ u₁

namespace CategoryTheory

open MonoidalCategory Limits

/-- A *fusion category over* `E`: a fusion category `C` equipped with a central functor
`E → C`, that is a braided functor `E → Z(C)` (`CentralFunctor E C`, `Z(C)` with the braiding of
DGNO), `E` a symmetric tensor category. The composite `E → Z(C) → C` is additive and `k`-linear.

This departs from the letter of Definition 4.15 in the following ways. Additivity and
`k`-linearity of the functor come from DGNO's `k`-linear setting (§1.1, pdf p. 2), which states
no convention on functors. They are imposed on the composite `E → C`, so no linear structure on
`Z(C)` is needed. `E` is a tensor category in the sense of §1.1: additive, `k`-linear, with `⊗`
bilinear on morphisms (the binders on `E`).

The source works over an algebraically closed field `k` of characteristic `0` (pdf p. 2). That
assumption is dropped here: `k` is any field, and the assumption is a hypothesis at use sites.
`IsFusionCategory k C` asks `End(𝟙) = k`, which under that assumption is equivalent to `𝟙` being
simple.

The central functor is not required to be full or faithful (DGNO Theorem 4.18(iii) treats full
faithfulness as a separate condition). Lan–Kong–Wen's notion (Definition 5.10, pdf p. 27) is
this structure with a full and faithful functor. `SuperVect k` (all `ℤ/2`-graded modules) is not
fusion and is not the finite-dimensional `sVec`, which is `PointedFusion.SVecFD` (over `ℂ`). The
braided notion of Definition 4.16 is `BraidedCategoryOver`; Remark 4.17 is
`BraidedCategoryOver.toFusionCategoryOverSymmetric`.
See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, Definition 4.16,
  pdf p. 39; Definition 4.15, pdf p. 38; §1.1, pdf p. 2; fusion, pdf p. 40.
Catalogue: qt-def-fusion-category-over-a-symmetric-tensor-category. -/
structure FusionCategoryOverSymmetric (k : Type w) [Field k] (E : Type u₁) [Category.{v₁} E]
    [Preadditive E] [HasFiniteBiproducts E] [Linear k E] [MonoidalCategory E]
    [MonoidalPreadditive E] [MonoidalLinear k E] [SymmetricCategory E]
    (C : Type u) [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsFusionCategory k C]
    extends CentralFunctor E C where
  /-- The composite `E → Z(C) → C` is additive. -/
  [additive : (toFunctor ⋙ Center.forget C).Additive]
  /-- The composite `E → Z(C) → C` is `k`-linear. -/
  [linear : (toFunctor ⋙ Center.forget C).Linear k]

attribute [instance] FusionCategoryOverSymmetric.additive FusionCategoryOverSymmetric.linear

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E]
  [Preadditive E] [HasFiniteBiproducts E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear k E] [SymmetricCategory E]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [IsFusionCategory k C]
  [BraidedCategory C]

/-- Remark 4.17: a braided fusion category `C` over `E` is a fusion category over `E`. The
central functor is the composite `E → C′ ↪ C → Z(C)` of the functor `T : E ⥤ C` of
`B : BraidedCategoryOver k E C` with `Φ : C → Z(C)`, `X ↦ (X, c_{-,X}⁻¹)` (the library's
`Center.ofReverseBraided`), braided for the braiding of DGNO on `Z(C)`. The composite
`E → Z(C) → C` is `T`, so it is additive and `k`-linear.
See more: Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, Remark 4.17 and
  Definition 4.16, pdf p. 39.
Catalogue: qt-def-fusion-category-over-a-symmetric-tensor-category. -/
noncomputable def BraidedCategoryOver.toFusionCategoryOverSymmetric
    (B : BraidedCategoryOver k E C) : FusionCategoryOverSymmetric k E C where
  toFunctor := B.toFunctor ⋙ Center.ofReverseBraided C
  braided :=
    letI : BraidedCategory (Center C) := reverseBraiding (Center C)
    have hβ : ∀ A B : Center C, (β_ A B).hom.f = (B.2.β A.1).inv := fun A B => by
      show inv (B.2.β A.1).hom = _
      simp
    letI : (Center.ofReverseBraided C).Braided :=
      { toMonoidal := inferInstance
        braided := fun X Y => by
          apply Center.ext
          simp only [Center.ofReverseBraided, Center.comp_f, Center.ofBraided_μ_f,
            Center.ofBraided_map_f, hβ]
          exact (Category.id_comp _).trans (Category.comp_id _).symm }
    inferInstance
  additive := ⟨fun {_ _ f g} => B.toFunctor.map_add (f := f) (g := g)⟩
  linear := ⟨fun f r => B.toFunctor.map_smul r f⟩

end CategoryTheory
