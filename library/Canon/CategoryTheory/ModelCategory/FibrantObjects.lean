import Canon.CategoryTheory.Enriched.CartesianClosed
import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.AlgebraicTopology.ModelCategory.PathObject
import Mathlib.CategoryTheory.Bicategory.Kan.IsKan
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem

universe v u v₁ u₁ v₂ u₂ v₃ u₃ w₀ v₀ u₀

open CategoryTheory Limits MorphismProperty MonoidalCategory Opposite HomotopicalAlgebra
open scoped MonoidalLeftAction

namespace CategoryTheory

/-- `W` is closed under limits of towers `⋯ → X₁ → X₀` (`ℕᵒᵖ ⥤ C`): if all `Xₙ₊₁ → Xₙ` are in `W`,
so is `lim Xₙ → X₀` for every limit cone; i.e. `W.op` is closed under countable composites.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §C.1.
See more: Radulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, Definition 1.1.2, axiom
F6; Lurie, Kerodon.
Catalogue: ht-def-tower-and-transfinite-composite. -/
abbrev MorphismProperty.IsStableUnderTowerLimits {C : Type u} [Category.{v} C]
    (W : MorphismProperty C) : Prop :=
  W.op.IsStableUnderInfiniteComposition

namespace Bicategory.RightLift
variable {B : Type u₀} [Bicategory.{w₀, v₀} B] {a b c a' b' c' : B} {f : b ⟶ a} {g : c ⟶ a}
  {f' : b' ⟶ a'} {g' : c' ⟶ a'} {u : c ⟶ c'} {v : b ⟶ b'} {w : a ⟶ a'}

/-- The 2-cell `τ : r v ⇒ u r′` induced by a trio `(u, v, w)` (squares `β : v f′ ≅ f w`,
`γ : g w ≅ u g′`): the factorisation of `r v f′ ≅ r f w ⇒ g w ≅ u g′` through `(r′, ρ′)`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §B.6.
See more: Riehl–Verity, On the construction of limits and colimits in ∞-categories, arXiv:1808.09835,
Definition 2.3.10; Riehl–Verity, Completeness results for quasi-categories of algebras, homotopy
limits, and related general constructions, arXiv:1401.6247.
Catalogue: ht-def-right-exact-transformation. -/
noncomputable def exactnessCell (t : RightLift f g) {t' : RightLift f' g'} (H' : t'.IsAbsKan)
    (β : v ≫ f' ≅ f ≫ w) (γ : g ≫ w ≅ u ≫ g') : t.lift ≫ v ⟶ u ≫ t'.lift :=
  H'.desc (RightLift.mk (t.lift ≫ v)
    ((associator _ _ _).hom ≫ t.lift ◁ β.hom ≫ (associator _ _ _).inv ≫ t.counit ▷ w ≫ γ.hom))

/-- A trio `(u, v, w)` from a right lift `(r, ρ)` of `g` through `f` to an absolute right lift
`(r′, ρ′)` of `g′` through `f′` is right exact if `τ = exactnessCell` is invertible.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §B.6.
See more: Riehl–Verity, On the construction of limits and colimits in ∞-categories, arXiv:1808.09835,
Definition 2.3.10; Riehl–Verity, Completeness results for quasi-categories of algebras, homotopy
limits, and related general constructions, arXiv:1401.6247.
Catalogue: ht-def-right-exact-transformation. -/
def IsRightExact (t : RightLift f g) {t' : RightLift f' g'} (H' : t'.IsAbsKan)
    (β : v ≫ f' ≅ f ≫ w) (γ : g ≫ w ≅ u ≫ g') : Prop :=
  IsIso (exactnessCell t H' β γ)

end Bicategory.RightLift

variable {C₁ : Type u₁} {C₂ : Type u₂} {C₃ : Type u₃}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} C₃]

/-- An adjunction `F ⊣ U` of weak factorization systems `(L₁, R₁)` on `C₁` and `(L₂, R₂)` on `C₂`:
both pairs are weak factorization systems, `F` sends morphisms in `L₁` to morphisms in `L₂`, and
`map_right` is the corresponding condition on `U` for morphisms of `C₂`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §C.2.
See more: Riehl, Inductive presentations of generalized Reedy categories, Definition 3.8;
Antolín-Camarena–Barthel, The nine model category structures on the category of sets,
arXiv:2508.15731, Definition 3.1; Jurka, An enriched small object argument over a cofibrantly
generated base, arXiv:2401.05974, Definition 2.2.
Catalogue: ht-def-adjunction-of-weak-factorization-systems. -/
structure Adjunction.IsWeakFactorizationSystemAdjunction {F : C₁ ⥤ C₂} {U : C₂ ⥤ C₁}
    (_adj : F ⊣ U) (L₁ R₁ : MorphismProperty C₁) (L₂ R₂ : MorphismProperty C₂) : Prop where
  wfs₁ : IsWeakFactorizationSystem L₁ R₁
  wfs₂ : IsWeakFactorizationSystem L₂ R₂
  map_left {X Y : C₁} (f : X ⟶ Y) : L₁ f → L₂ (F.map f)
  map_right {X Y : C₂} (g : X ⟶ Y) : R₂ g → R₁ (U.map g)

/-- A left Leibniz bifunctor `⊗ : C₁ × C₂ → C₃` for left classes `L₁, L₂, L₃`: `⊗` is cocontinuous
in each variable, and the pushout-product `f₁ ⊗̂ f₂` of `f₁ ∈ L₁`, `f₂ ∈ L₂` lies in `L₃`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §C.2.
See more: Riehl, Inductive presentations of generalized Reedy categories, Definition 3.9; Riehl,
Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886, Definition
4.4.4; Malkiewich, Spectra and stable homotopy theory, Definition 5.5.6.
Catalogue: ht-def-leibniz-bifunctor. -/
structure Functor.IsLeftLeibniz (F : C₁ ⥤ C₂ ⥤ C₃) (L₁ : MorphismProperty C₁)
    (L₂ : MorphismProperty C₂) (L₃ : MorphismProperty C₃) : Prop where
  preservesColimits_obj (X₁ : C₁) : PreservesColimits (F.obj X₁)
  preservesColimits_flip_obj (X₂ : C₂) : PreservesColimits (F.flip.obj X₂)
  mem_ι {X₁ Y₁ : C₁} {X₂ Y₂ : C₂} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} (sq : F.PushoutObjObj f₁ f₂) :
    L₁ f₁ → L₂ f₂ → L₃ sq.ι

/-- A right Leibniz bifunctor `{,} : C₁ᵒᵖ × C₃ → C₂` (left class `L₁`, right classes `R₃, R₂`) is
continuous in each variable, and the Leibniz cotensor `{f₁, f₃}^` of `f₁ ∈ L₁`, `f₃ ∈ R₃` in `R₂`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §C.2.
See more: Riehl, Inductive presentations of generalized Reedy categories, Definition 3.9; Riehl,
Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886, Definition
4.4.4; Malkiewich, Spectra and stable homotopy theory, Definition 5.5.6.
Catalogue: ht-def-leibniz-bifunctor. -/
structure Functor.IsRightLeibniz (G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂) (L₁ : MorphismProperty C₁)
    (R₃ : MorphismProperty C₃) (R₂ : MorphismProperty C₂) : Prop where
  preservesLimits_obj (X₁ : C₁ᵒᵖ) : PreservesLimits (G.obj X₁)
  preservesLimits_flip_obj (X₃ : C₃) : PreservesLimits (G.flip.obj X₃)
  mem_π {X₁ Y₁ : C₁} {X₃ Y₃ : C₃} {f₁ : X₁ ⟶ Y₁} {f₃ : X₃ ⟶ Y₃} (sq : G.PullbackObjObj f₁ f₃) :
    L₁ f₁ → R₃ f₃ → R₂ sq.π

/-- A Leibniz two-variable adjunction: a two-variable adjunction `(F, G, H)` (`F ⊣₂ G`,
`F.flip ⊣₂ H`) among weak factorization systems `(Lᵢ, Rᵢ)` with `F` left Leibniz.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §C.2.
See more: Riehl, Inductive presentations of generalized Reedy categories, Lemma 3.10 (terminology);
Riehl, Monoidal algebraic model structures, arXiv:1109.2883, 4.3; Riehl–Verity, The theory and
practice of Reedy categories, arXiv:1304.6871.
Catalogue: ht-def-leibniz-two-variable-adjunction. -/
structure ParametrizedAdjunction.IsLeibniz {F : C₁ ⥤ C₂ ⥤ C₃} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂}
    {H : C₂ᵒᵖ ⥤ C₃ ⥤ C₁} (_adj : F ⊣₂ G) (_adj' : F.flip ⊣₂ H) (L₁ R₁ : MorphismProperty C₁)
    (L₂ R₂ : MorphismProperty C₂) (L₃ R₃ : MorphismProperty C₃) : Prop where
  wfs₁ : IsWeakFactorizationSystem L₁ R₁
  wfs₂ : IsWeakFactorizationSystem L₂ R₂
  wfs₃ : IsWeakFactorizationSystem L₃ R₃
  isLeftLeibniz : F.IsLeftLeibniz L₁ L₂ L₃

end CategoryTheory

namespace HomotopicalAlgebra
variable (C : Type u) [Category.{v} C]

/-- A category of fibrant objects: (small) products; subcategories `W`, `F` with `F`, `F ∩ W` closed
under products, pullbacks and limits of towers (which exist for fibrations); 2-of-3 for `W`; a path
object `B ⥲ PB ↠ B × B` for every `B`; every object fibrant.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §C.1.
See more: Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, Definition 1.1.2
(axioms F1–F6).
Catalogue: ht-def-category-of-fibrant-objects-2. -/
class IsCategoryOfFibrantObjects [CategoryWithWeakEquivalences C] [CategoryWithFibrations C]
    [HasProducts.{v} C] : Prop where
  weakEquivalences_isMultiplicative : (weakEquivalences C).IsMultiplicative
  fibrations_isMultiplicative : (fibrations C).IsMultiplicative
  fibrations_products (J : Type v) : (fibrations C).IsStableUnderProductsOfShape J
  trivialFibrations_products (J : Type v) : (trivialFibrations C).IsStableUnderProductsOfShape J
  twoOutOfThree : (weakEquivalences C).HasTwoOutOfThreeProperty
  hasPullback {X Y Z : C} (p : X ⟶ Z) (f : Y ⟶ Z) : fibrations C p → HasPullback p f
  fibrations_baseChange : (fibrations C).IsStableUnderBaseChange
  trivialFibrations_baseChange : (trivialFibrations C).IsStableUnderBaseChange
  hasLimit_tower (X : ℕᵒᵖ ⥤ C) :
    (∀ n : ℕ, fibrations C (X.map (homOfLE n.le_succ).op)) → HasLimit X
  fibrations_towerLimits : (fibrations C).IsStableUnderTowerLimits
  trivialFibrations_towerLimits : (trivialFibrations C).IsStableUnderTowerLimits
  exists_pathObject (B : C) :
    haveI := hasFiniteProducts_of_hasProducts.{v} C
    ∃ P : PathObject B, P.IsGood
  isFibrant (B : C) : haveI := hasFiniteProducts_of_hasProducts.{v} C; IsFibrant B

/-- Right properness (axiom (vii)): in a pullback square `P → X ↠ Z ← Y` of a fibration `p` and a
weak equivalence `w`, the pulled-back map `P → X` is a weak equivalence.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §C.1.
See more: Radulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009, Definition 1.8.1(2);
Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067.
Catalogue: ht-def-right-properness. -/
class IsRightProper [CategoryWithWeakEquivalences C] [CategoryWithFibrations C] : Prop where
  weakEquivalence_of_isPullback {P X Y Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {p : X ⟶ Z}
    {w : Y ⟶ Z} (sq : IsPullback fst snd p w) :
    fibrations C p → weakEquivalences C w → weakEquivalences C fst

variable {C} {D : Type u₁} [Category.{v₁} D] [ModelCategory C] [ModelCategory D]

/-- A left Quillen functor preserves cofibrations, trivial cofibrations and cofibrant objects.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §C.3.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 4.2.1; Shulman, All (∞,1)-toposes have strict univalent universes, arXiv:1904.07004,
Example 8.10.
Catalogue: ht-def-quillen-functor. -/
class _root_.CategoryTheory.Functor.IsLeftQuillenRV (F : C ⥤ D) : Prop where
  cofibration_map {X Y : C} (f : X ⟶ Y) : cofibrations C f → cofibrations D (F.map f)
  trivialCofibration_map {X Y : C} (f : X ⟶ Y) :
    trivialCofibrations C f → trivialCofibrations D (F.map f)
  isCofibrant_obj (X : C) : IsCofibrant X → IsCofibrant (F.obj X)

/-- A right Quillen functor preserves fibrations, trivial fibrations and fibrant objects.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §C.3.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 4.2.1; Shulman, All (∞,1)-toposes have strict univalent universes, arXiv:1904.07004,
Example 8.10.
Catalogue: ht-def-quillen-functor. -/
class _root_.CategoryTheory.Functor.IsRightQuillenRV (F : C ⥤ D) : Prop where
  fibration_map {X Y : C} (f : X ⟶ Y) : fibrations C f → fibrations D (F.map f)
  trivialFibration_map {X Y : C} (f : X ⟶ Y) :
    trivialFibrations C f → trivialFibrations D (F.map f)
  isFibrant_obj (X : C) : IsFibrant X → IsFibrant (F.obj X)

/-- A cartesian closed model category: `(×, ihom)` is Quillen (pushout-products of cofibrations are
cofibrations, trivial if a factor is) and `Q × v ⥲ v` (`Q ⥲ 1`; `Q`, `v` cofibrant).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §C.3.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 4.4.9 (with 4.4.7); Lenz, G-global homotopy theory and algebraic K-theory,
arXiv:2012.12676; Rognes, Spectral Sequences.
Catalogue: ht-def-cartesian-closed-model-category. -/
class IsCartesianClosedModelCategory (V : Type u₂) [Category.{v₂} V] [CartesianMonoidalCategory V]
    [MonoidalClosed V] [ModelCategory V] : Prop where
  cofibration_ι {X₁ Y₁ X₂ Y₂ : V} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    (sq : (curriedTensor V).PushoutObjObj f₁ f₂) : Cofibration f₁ → Cofibration f₂ →
      Cofibration sq.ι
  weakEquivalence_ι {X₁ Y₁ X₂ Y₂ : V} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    (sq : (curriedTensor V).PushoutObjObj f₁ f₂) : Cofibration f₁ → Cofibration f₂ →
      WeakEquivalence f₁ ∨ WeakEquivalence f₂ → WeakEquivalence sq.ι
  weakEquivalence_unit {Q X : V} (q : Q ⟶ 𝟙_ V) :
    IsCofibrant Q → WeakEquivalence q → IsCofibrant X → WeakEquivalence (q ▷ X ≫ (λ_ X).hom)

/-- A `V`-model category: `M` tensored, cotensored and enriched over `V` by a two-variable
adjunction `(⊙ₗ, {,}, hom)` which is Quillen, with `Q ⊙ₗ m ⥲ m` for cofibrant `m`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §C.3.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 4.4.11; Shulman, Homotopy limits and colimits and enriched homotopy theory,
arXiv:math/0610194.
Catalogue: ht-def-enriched-model-category. -/
structure EnrichedModelCategory (V : Type u₂) [Category.{v₂} V] [CartesianMonoidalCategory V]
    [MonoidalClosed V] [ModelCategory V] [IsCartesianClosedModelCategory V] (M : Type u₃)
    [Category.{v₃} M] [ModelCategory M] [MonoidalLeftAction V M] where
  /-- the cotensor `{v, m}` -/ cotensor : Vᵒᵖ ⥤ M ⥤ M
  /-- the hom-object `hom(m, n)` -/ hom : Mᵒᵖ ⥤ M ⥤ V
  /-- the adjunctions `v ⊙ₗ − ⊣ {v, −}`, parametrized in `v` -/
  cotensorAdj : MonoidalLeftAction.curriedAction V M ⊣₂ cotensor
  /-- the adjunctions `− ⊙ₗ m ⊣ hom(m, −)`, parametrized in `m` -/
  homAdj : (MonoidalLeftAction.curriedAction V M).flip ⊣₂ hom
  cofibration_ι {X₁ Y₁ : V} {X₂ Y₂ : M} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    (sq : (MonoidalLeftAction.curriedAction V M).PushoutObjObj f₁ f₂) :
      Cofibration f₁ → Cofibration f₂ → Cofibration sq.ι
  weakEquivalence_ι {X₁ Y₁ : V} {X₂ Y₂ : M} {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂}
    (sq : (MonoidalLeftAction.curriedAction V M).PushoutObjObj f₁ f₂) : Cofibration f₁ →
      Cofibration f₂ → WeakEquivalence f₁ ∨ WeakEquivalence f₂ → WeakEquivalence sq.ι
  weakEquivalence_unit {Q : V} {m : M} (q : Q ⟶ 𝟙_ V) :
    IsCofibrant Q → WeakEquivalence q → IsCofibrant m → WeakEquivalence (q ⊵ₗ m ≫ (λₗ m).hom)

end HomotopicalAlgebra
