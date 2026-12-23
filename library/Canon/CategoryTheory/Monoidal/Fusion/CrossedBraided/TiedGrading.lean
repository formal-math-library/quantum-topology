import Canon.CategoryTheory.Monoidal.Fusion.CrossedBraided
import Mathlib.RepresentationTheory.Tannaka

universe v u v₂ u₂

namespace CategoryTheory

open MonoidalCategory Limits Functor.LaxMonoidal Functor.OplaxMonoidal
open TannakaDuality.FiniteGroup

namespace BraidedCategory.Deequivariantization

section Tie

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {G : Type} [Group G] [Finite G]

/-- The action `σ : G →* Aut A` is *tied to `ι` as the translation action*: there is an
isomorphism `e : A ≅ ι(Fun G)` of algebras (onto `Fun G = rightFDRep` with its pointwise product
`mulRepHom`) carrying each `σ_g` to `ι(L_g)`, where `L_g f = f(g⁻¹ ·)` is the left translation
(`leftRegularFDRepHom g`), the automorphism of `Fun G` in `Rep(G)` that corresponds to `g`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.24, formulas (8.109)-(8.110), prose
(auxiliary; not printed).
Catalogue: qt-con-g-grading-on-a-braided-fusion-category-containing-a-tannakia. -/
def IsTranslationTied (ι : FDRep ℂ G ⥤ C) [ι.Braided] (A : C) [MonObj A] (σ : G →* Aut A) :
    Prop :=
  ∃ e : A ≅ ι.obj (rightFDRep (k := ℂ) (G := G)),
    MonObj.mul ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ μ ι _ _ ≫ ι.map mulRepHom ∧
    ∀ g : G, (σ g).hom ≫ e.hom = e.hom ≫ ι.map (leftRegularFDRepHom g)

end Tie

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [BalancedCategory C] [Preadditive C] [Linear ℂ C] {G : Type} [Group G] [Finite G]
  {ι : FDRep ℂ G ⥤ C} [ι.Braided] {A : C} [MonObj A]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

variable (F : FunctionAlgebra ι A) (D : Type u₂) [Category.{v₂} D] [Preadditive D]
  [MonoidalCategory D] [MonoidalPreadditive D] [HasFiniteBiproducts D] [Linear ℂ D]

/-- The *`G`-grading of the de-equivariantization* `C_G` of a braided `C ⊃ Rep(G)` Tannakian:
a `TannakianGrading` of a model `D ≌ C_G` (component `D_g` the `X` whose
module `M = e(X)` has monodromy with `A` equal to `σ_g`, `γ_M ∘ c_{M,A} ∘ c_{A,M} = γ_M ∘
(σ_g ▷ M)`) whose translation action `σ` is tied to `ι` (`IsTranslationTied`): `σ_g` is, through
an algebra isomorphism `A ≅ ι(Fun G)`, the left translation by `g`.
Not claimed: that the monodromy condition on `e(X)` for simple `X` is EGNO's automorphism
(8.109) of `F(V) ⊗ X` equal to `g` rather than `g⁻¹`; no comparison with (8.109) is proved here.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.24, formulas (8.109)-(8.110), prose.
Catalogue: qt-con-g-grading-on-a-braided-fusion-category-containing-a-tannakia. -/
structure TiedTannakianGrading extends TannakianGrading F D where
  /-- `σ` is the translation action of `G` on `A ≅ ι(Fun G)`. -/
  tied : IsTranslationTied ι A F.σ

end BraidedCategory.Deequivariantization

end CategoryTheory
