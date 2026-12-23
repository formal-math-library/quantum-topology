import Canon.AlgebraicTopology.HomotopyColimit.Pushout
import Canon.AlgebraicTopology.ModelCategory.CosimplicialFrame
import Canon.AlgebraicTopology.SimplicialCategory.Functor
import Canon.CategoryTheory.Localization.Enriched.HomotopyCategory
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.CategoryTheory.Adjunction.Parametrized
/-!
# Quillen functors and bifunctors

Left and right Quillen functors and bifunctors, Quillen adjunctions of two variables, simplicial
model categories and framings.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃ v u

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra

namespace CategoryTheory.Functor

variable {C₁ : Type u₁} {C₂ : Type u₂} {C₃ : Type u₃} [Category.{v₁} C₁] [Category.{v₂} C₂]
  [Category.{v₃} C₃] [ModelCategory C₁] [ModelCategory C₂] [ModelCategory C₃]

/-- A left Quillen functor between model categories: a functor that preserves small colimits,
cofibrations and trivial cofibrations.
Original citation: Riehl, Categorical Homotopy Theory, p. 140.
See more: Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, §7, prose before
Proposition 7.9.
Catalogue: ht-def-left-quillen-functor. -/
class IsLeftQuillen (F : C₁ ⥤ C₂) : Prop where
  /-- `F` preserves small colimits -/
  preservesColimits : PreservesColimits F
  /-- `F` sends cofibrations to cofibrations -/
  cofibrations_le : cofibrations C₁ ≤ (cofibrations C₂).inverseImage F
  /-- `F` sends trivial cofibrations to trivial cofibrations -/
  trivialCofibrations_le : trivialCofibrations C₁ ≤ (trivialCofibrations C₂).inverseImage F

/-- A right Quillen functor between model categories: a continuous functor that preserves
fibrations and trivial fibrations.
Original citation: Riehl, Categorical Homotopy Theory, p. 140.
See more: Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, §7, prose before
Proposition 7.9.
Catalogue: ht-def-right-quillen-functor. -/
class IsRightQuillen (F : C₁ ⥤ C₂) : Prop where
  /-- `F` preserves small limits -/
  preservesLimits : PreservesLimits F
  /-- `F` sends fibrations to fibrations -/
  fibrations_le : fibrations C₁ ≤ (fibrations C₂).inverseImage F
  /-- `F` sends trivial fibrations to trivial fibrations -/
  trivialFibrations_le : trivialFibrations C₁ ≤ (trivialFibrations C₂).inverseImage F

/-- A left Quillen bifunctor `⊗ : C₁ × C₂ → C₃` between model categories: it preserves colimits in
each variable, and its pushout-product `f₁ ⊗̂ f₂` of two cofibrations is a cofibration, trivial if
`f₁` or `f₂` is.
Original citation: Riehl, Categorical Homotopy Theory, Definition 11.4.1.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Definition A.3.1.1; Riehl–Verity, The theory
and practice of Reedy categories, arXiv:1304.6871; Riehl, Homotopical categories: from model
categories to (∞,1)-categories, arXiv:1904.00886.
Catalogue: ht-def-left-quillen-bifunctor. -/
class IsLeftQuillenBifunctor (F : C₁ ⥤ C₂ ⥤ C₃) : Prop where
  /-- `X₁ ⊗ -` preserves small colimits -/
  preservesColimits_obj (X₁ : C₁) : PreservesColimits (F.obj X₁)
  /-- `- ⊗ X₂` preserves small colimits -/
  preservesColimits_flip_obj (X₂ : C₂) : PreservesColimits (F.flip.obj X₂)
  /-- the pushout-product condition -/
  leibniz : _root_.HomotopicalAlgebra.IsLeftQuillenBifunctor F

/-- A right Quillen bifunctor `hom : C₁ᵒᵖ × C₃ → C₂` between model categories: it is continuous in
each variable, and its pullback-hom `hom̂(f₁, f₃)` of a cofibration `f₁` and a fibration `f₃` is a
fibration, trivial if `f₁` or `f₃` is a weak equivalence.
Original citation: Riehl, Categorical Homotopy Theory, p. 143.
See more: Joyal–Tierney, Quasi-categories vs Segal spaces, arXiv:math/0607820, Definition 7.24 (dual
clause); Riehl, Monoidal algebraic model structures, arXiv:1109.2883, 7.3; Riehl, Homotopical
categories: from model categories to (∞,1)-categories, arXiv:1904.00886.
Catalogue: ht-def-right-quillen-bifunctor. -/
class IsRightQuillenBifunctor (G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂) : Prop where
  /-- `hom(X₁, -)` preserves small limits -/
  preservesLimits_obj (X₁ : C₁ᵒᵖ) : PreservesLimits (G.obj X₁)
  /-- `hom(-, X₃)` sends small colimits of `C₁` to limits -/
  preservesLimits_flip_obj (X₃ : C₃) : PreservesLimits (G.flip.obj X₃)
  /-- the pullback-hom condition -/
  leibniz ⦃X₁ Y₁ : C₁⦄ ⦃X₃ Y₃ : C₃⦄ (f₁ : X₁ ⟶ Y₁) (f₃ : X₃ ⟶ Y₃) : Cofibration f₁ →
    Fibration f₃ → Fibration (PullbackObjObj.ofHasPullback G f₁ f₃).π ∧
      (WeakEquivalence f₁ ∨ WeakEquivalence f₃ →
        WeakEquivalence (PullbackObjObj.ofHasPullback G f₁ f₃).π)

end CategoryTheory.Functor

namespace HomotopicalAlgebra

variable {C₁ : Type u₁} {C₂ : Type u₂} {C₃ : Type u₃} [Category.{v₁} C₁] [Category.{v₂} C₂]
  [Category.{v₃} C₃] [ModelCategory C₁] [ModelCategory C₂] [ModelCategory C₃]

/-- A Quillen two-variable adjunction `(⊗, {,}, hom)` between model categories `C₁`, `C₂`, `C₃`:
adjunctions `v ⊗ - ⊣ {v, -}` and `- ⊗ m ⊣ hom(m, -)` with parameter, such that the pushout-product
`⊗̂` of cofibrations is a cofibration, trivial if either input is (condition (i); (ii) and (iii)
are equivalent to it).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition C.3.8.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 4.4.7; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194; Malkiewich, Spectra and stable homotopy theory (draft, 8 Aug 2023), 5.5.
Original citation: Riehl, Categorical Homotopy Theory, p. 143.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 4.4.7; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194; Malkiewich, Spectra and stable homotopy theory (draft, 8 Aug 2023), 5.5.
Catalogue: ht-def-quillen-two-variable-adjunction. -/
structure QuillenTwoVariableAdjunction (F : C₁ ⥤ C₂ ⥤ C₃) (G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂)
    (H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁) where
  /-- the adjunctions `v ⊗ - ⊣ {v, -}` -/
  adj₁ : F ⊣₂ G
  /-- the adjunctions `- ⊗ m ⊣ hom(m, -)` -/
  adj₂ : F.flip ⊣₂ H
  /-- condition (i): `⊗` satisfies the pushout-product condition -/
  leibniz : IsLeftQuillenBifunctor F

variable (C : Type u) [Category.{v} C] [ModelCategory C] [SimplicialCategory C]

/-- A simplicial model category: a model category with a simplicial enrichment
`Map(X, Y)` (with `Map(X, Y)₀ = C(X, Y)`), tensored and cotensored over simplicial sets, satisfying
SM7: for a cofibration `i : A ⟶ B` and a fibration `p : X ⟶ Y` the map
`Map(B, X) ⟶ Map(A, X) ×_{Map(A, Y)} Map(B, Y)` is a Kan fibration, trivial if `i` or `p` is.
See more: Dugger, A primer on homotopy colimits, §19.1, unnumbered.
Original citation: Riehl, Categorical Homotopy Theory, Definition 11.4.4.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Example 4.4.13 with Definitions 4.4.7(iii), 4.4.11.
See more: Antieau–Elmanto, A primer for unstable motivic homotopy theory, Definition 3.16.
Catalogue: ht-def-simplicial-model-category-2. -/
class SimplicialModelCategory : Prop extends SimplicialCategory.SimpliciallyPowered C where
  /-- the SM7 condition, in its pullback-hom form -/
  sm7 ⦃A B X Y : C⦄ (i : A ⟶ B) (p : X ⟶ Y) : Cofibration i → Fibration p →
    SSet.modelCategoryQuillen.J.rlp
        (Functor.PullbackObjObj.ofHasPullback (SimplicialCategory.sHomFunctor C) i p).π ∧
      (WeakEquivalence i ∨ WeakEquivalence p → SSet.modelCategoryQuillen.I.rlp
        (Functor.PullbackObjObj.ofHasPullback (SimplicialCategory.sHomFunctor C) i p).π)

variable (M : Type u) [Category.{v} M] [ModelCategory M] [HasLimitsOfSize.{0, 0} M]
  [HasColimitsOfSize.{0, 0} M]

/-- A (Dwyer–Kan) framing on a model category `M`: functors `X ↦ X̂` to cosimplicial objects and
`X ↦ X̃` to simplicial objects, with natural maps `X̂ ⟶ cX`, `cX ⟶ X̃` that are objectwise weak
equivalences and isomorphisms in degree `0`, `X̂` Reedy cofibrant when `X` is cofibrant and `X̃`
Reedy fibrant when `X` is fibrant; each `X̂ ⟶ cX` is thus an `IsCosimplicialFrame`. It defines
`X ⊗ K`, `F(K, X)` and `Map(X, Y)` in any model category.
See more: Dugger, A primer on homotopy colimits, Remark 8.4.
Catalogue: ht-def-dwyer-kan-framing. -/
structure Framing where
  /-- the cosimplicial frames `X ↦ X̂` -/
  cosimplicial : M ⥤ CosimplicialObject M
  /-- the augmentations `X̂ ⟶ cX` -/
  cosimplicialπ : cosimplicial ⟶ CosimplicialObject.const M
  /-- the simplicial frames `X ↦ X̃` -/
  simplicial : M ⥤ SimplicialObject M
  /-- the coaugmentations `cX ⟶ X̃` -/
  simplicialι : SimplicialObject.const M ⟶ simplicial
  /-- each `X̂ ⟶ cX` is a cosimplicial frame on `X`: an objectwise weak equivalence, an
  isomorphism in degree `0`, with `X̂` Reedy cofibrant when `X` is cofibrant -/
  isCosimplicialFrame (X : M) : IsCosimplicialFrame (cosimplicialπ.app X)
  weakEquivalence_simplicialι (X : M) (n : SimplexCategoryᵒᵖ) :
    WeakEquivalence ((simplicialι.app X).app n)
  isIso_simplicialι (X : M) : IsIso ((simplicialι.app X).app (op ⦋0⦌))
  /-- if `X` is fibrant, every matching map `X̃ₙ ⟶ M_n X̃` is a fibration -/
  fibration_matchingMap (X : M) : IsFibrant X → ∀ n : ℕ,
    fibrations M (SimplicialObject.matchingMap n (simplicial.obj X))

end HomotopicalAlgebra
