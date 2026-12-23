import Canon.Lemmas.CategoryTheory.ConstMonoidal
import Canon.ModularExtension.Basic
import Canon.Published3.ModularExtension.GluingAlgebra
import Canon.StandardForms.GaloisSignature
import Canon.TensorCat.Condensable
import Canon.TensorCat.Deligne
import Canon.TensorCat.LocalModule.Braided
import Canon.TensorCat.ProdBraided
import Mathlib.Analysis.Complex.Basic

/-!
# The relative product of extensions over a symmetric category

Let `C` and `D` be braided fusion categories whose Müger centres are copies of one symmetric fusion
category `E`.  A minimal extension `M` of `C` and a minimal extension `N` of `D` have a relative
product over `E`: in the Deligne product `M ⊠ N` one condenses the algebra that identifies the copy
of `E` in `M` with the one in `N`.  It contains `C` and `D`, and with them their product `C ⊠_E D`.
For `D = E` it is again an extension of `C`: this is the multiplication of the extensions of `E`,
and their action on the extensions of `C`.

## Main definition

* `FurtherTheorems.IsRelativeProduct η θ ι κ j l`: the category `Z`, with the functors `j` from `C` and
  `l` from `D`, is a relative product over `E` of the extensions `(M, ι)` of `C` and `(N, κ)` of
  `D`.
-/

universe v u₀ u u' u₁ u₂ u₃

namespace FurtherTheorems

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat Published3
  StandardForms.GaloisSignature

/-- The category `Z`, with the functors `j : C ⥤ Z` and `l : D ⥤ Z`, is a **relative product** over
the symmetric fusion category `E` of the minimal extension `(M, ι)` of `C` and the minimal extension
`(N, κ)` of `D`.  Here `C` and `D` are braided fusion categories over `E`: the functors `η : E ⥤ C`
and `θ : E ⥤ D` embed `E` onto their Müger centres.  For `D = E` a relative product is, in any
Deligne product of `M` and `N`, the category of local modules over the gluing algebra of `E`, up to
equivalence of extensions: `FurtherTheorems.isRelativeProduct_iff_isEquivalentExtension_glue`.  For
general `D` a relative product is given by an embedding of `C ⊠_E D`, the local modules over the
gluing algebra in `C ⊠ D`, that is equivalent to the one in the local modules in `M ⊠ N`:
`FurtherTheorems.isRelativeProduct_iff_exists_embedding`.  A minimal extension of `C` and one of `E`
have exactly one relative product up to equivalence of extensions, and it is a minimal extension of
`C` again (`FurtherTheorems.exists_isRelativeProduct`,
`FurtherTheorems.IsRelativeProduct.isEquivalentExtension`).

Convention: Lemma 4.11, without unitarity. The embedding of `C ⊠_E D = (C ⊠ D)⁰` in `(M ⊠ N)⁰` is given by its restrictions `j` to `C` and `l` to `D`; for `D = E` it is `j`, and this is the action on p. 23. It is a relation, as products and local modules are fixed up to equivalence.

The relation says that there are

* a Deligne product `P` of `M` and `N`: a braided `ℂ`-linear monoidal category with a monoidal
  functor `T : M × N ⥤ P`, braided for the product braiding, that exhibits `P` as the Deligne
  product of the linear categories `M` and `N`;
* a condensable algebra `A` in `P` that is the gluing algebra of `E`, that is, the algebra
  `L_E = ⨁ ι (η i) ⊠ κ (θ i*)` over the simple objects `i` of `E`: morphisms
  `T (ι (η x), κ (θ y)) ⟶ A` correspond to morphisms `x ⊗ y ⟶ 𝟙` of `E`;
* a `ℂ`-linear braided equivalence `H` of `Z` with the category of local `A`-modules in `P` under
  which `j` and `l` become the free module functors `c ↦ T (ι c, 𝟙) ⊗ A` and
  `d ↦ T (𝟙, κ d) ⊗ A`: there is a monoidal natural transformation `u` from `c ↦ T (ι c, 𝟙)` to the
  underlying object of `H (j c)` such that the module map `T (ι c, 𝟙) ⊗ A ⟶ H (j c)` induced by `u`
  is an isomorphism for every `c`, and likewise for `l`.

See more: lan-kong-wen-modular-extensions p.15
See more: lan-kong-wen-modular-extensions p.23 -/
def IsRelativeProduct {E : Type u₀} [Category.{v} E] [Preadditive E] [Linear ℂ E]
    [MonoidalCategory E] [SymmetricCategory E]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C]
    {D : Type u'} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
    [BraidedCategory D]
    {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
    [BraidedCategory M]
    {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
    [BraidedCategory N]
    {Z : Type u₃} [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
    [BraidedCategory Z]
    (η : E ⥤ C) [η.Braided] (θ : E ⥤ D) [θ.Braided] (ι : C ⥤ M) [ι.Braided] (κ : D ⥤ N)
    [κ.Braided] (j : C ⥤ Z) [j.Braided] (l : D ⥤ Z) [l.Braided] : Prop :=
  IsBraidedFusionOver ℂ η ∧ IsBraidedFusionOver ℂ θ ∧
  IsMinimalExtension ι ∧ IsMinimalExtension κ ∧
  ∃ (P : Type (max 1 u₁ u₂)) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear ℂ P)
    (_ : MonoidalCategory P) (_ : BraidedCategory P) (_ : MonoidalPreadditive P)
    (_ : MonoidalLinear ℂ P) (_ : HasCoequalizers P)
    (_ : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
    (_ : ∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X))
    (T : M × N ⥤ P) (_ : T.Monoidal),
    IsDeligneProduct ℂ T ∧ IsProdBraided T ∧
    ∃ (A : P) (_ : MonObj A) (_ : IsCommMonObj A),
      IsCondensable ℂ A ∧ IsGluingAlgebra ((η ⋙ ι).prod (θ ⋙ κ) ⋙ T) A ∧
      ∃ (H : Z ⥤ LocalMod A) (_ : H.Braided),
        H.IsEquivalence ∧ H.Additive ∧ H.Linear ℂ ∧
        (letI := Functor.constUnitMonoidalB C (D := N)
         ∃ u : Functor.prod' ι ((Functor.const C).obj (𝟙_ N)) ⋙ T ⟶ j ⋙ H ⋙ LocalMod.forget A,
          NatTrans.IsMonoidal u ∧ ∀ c : C, IsIso (u.app c ▷ A ≫ ((j ⋙ H).obj c).act)) ∧
        letI := Functor.constUnitMonoidalB D (D := M)
        ∃ u : Functor.prod' ((Functor.const D).obj (𝟙_ M)) κ ⋙ T ⟶ l ⋙ H ⋙ LocalMod.forget A,
          NatTrans.IsMonoidal u ∧ ∀ d : D, IsIso (u.app d ▷ A ≫ ((l ⋙ H).obj d).act)

end FurtherTheorems
