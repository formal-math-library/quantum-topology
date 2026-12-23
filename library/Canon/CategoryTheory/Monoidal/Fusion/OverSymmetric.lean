import Canon.CategoryTheory.Monoidal.Fusion.Symmetric

universe w v u v₁ u₁

namespace CategoryTheory

open MonoidalCategory

/-- A *braided fusion category over* `E`, or a BFC_{/E}: a braided fusion category `C` over `k`
equipped with a braided full embedding `η : E ↪ C′` of the symmetric fusion category `E` into
the Müger centre `C′` of `C`. The embedding is recorded as data: a `BraidedCategoryOver k E C`
(a braided, additive, `k`-linear functor `E ⥤ C` with every `η X` transparent) which is full
and faithful.

The source works over `ℂ` (pdf p. 7); the definition takes any field `k`, and `ℂ` (or an
algebraically closed field of characteristic `0`) is imposed at the use sites. The
`k`-linearity of `η` and `η` as data are readings of this library, not of the source. The
unitary notion UBFC_{/E} (Definition 3.21) is not claimed.
See more: lan-kong-wen-modular-extensions, Definition 3.10, first sentence, pdf p. 12;
  the SFC `E`, pdf p. 11; the Müger centre, pdf p. 8.
Catalogue: qt-aux-bfc-e-braided-fusion-category-over-e. -/
structure BraidedFusionCatOver (k : Type w) [Field k] (E : Type u₁) [Category.{v₁} E]
    [Abelian E] [Linear k E] [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]
    [RigidCategory E] [IsFusionCategory k E] [SymmetricCategory E]
    extends FusionCat.{w, v, u} k where
  /-- The braiding of `C`. -/
  [braided : BraidedCategory carrier]
  η : BraidedCategoryOver k E carrier
  /-- `η` is full. -/
  [full : η.toFunctor.Full]
  /-- `η` is faithful. -/
  [faithful : η.toFunctor.Faithful]

attribute [instance] BraidedFusionCatOver.braided BraidedFusionCatOver.full
  BraidedFusionCatOver.faithful

/-- A *non-degenerate braided fusion category over* `E`, or an NBFC_{/E}:
a BFC_{/E} `C` with `C′ = E`. The equality `C′ = E` is read through `η`: every
transparent object of `C` is isomorphic to some `η X`; the other inclusion is the field
`obj_mem_mugerCenter` of `η`.

The source works over `ℂ` (pdf p. 7); the definition takes any field `k`, and `ℂ` (or an
algebraically closed field of characteristic `0`) is imposed at the use sites. The unitary
notion UMTC_{/E} (Definition 3.21) is not claimed.
See more: lan-kong-wen-modular-extensions, Definition 3.10, pdf p. 12; the SFC `E`, pdf p. 11;
  the Müger centre, pdf p. 8.
Catalogue: qt-aux-nbfc-e-nbfcover-non-degenerate-braided-fusion-category-o. -/
structure NondegenerateBraidedFusionCatOver (k : Type w) [Field k] (E : Type u₁)
    [Category.{v₁} E] [Abelian E] [Linear k E] [MonoidalCategory E] [MonoidalPreadditive E]
    [MonoidalLinear k E] [RigidCategory E] [IsFusionCategory k E] [SymmetricCategory E]
    extends BraidedFusionCatOver.{w, v, u, v₁, u₁} k E where
  /-- `C′ ⊆ η(E)`: a transparent object of `C` is isomorphic to one in the image of `η`. -/
  mugerCenter_le_essImage (X : carrier) :
    BraidedCategory.IsTransparent X → η.toFunctor.essImage X

end CategoryTheory
