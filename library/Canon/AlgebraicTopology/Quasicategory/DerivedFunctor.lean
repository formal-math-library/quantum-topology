import Canon.AlgebraicTopology.Quasicategory.Fundamental
import Canon.AlgebraicTopology.Quasicategory.TwoCategory
import Canon.AlgebraicTopology.Quasicategory.Stable.Ind
import Canon.AlgebraicTopology.Quasicategory.Operad.Cartesian
import Canon.AlgebraicTopology.KTheory.Waldhausen.Theory
import Canon.CategoryTheory.Enriched.Functor
import Canon.CategoryTheory.InfinityTwo.Seq
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
/-!
# Derived functors

Absolute Kan extensions and total left derived functors between homotopical categories, adjunctions
of quasi-categories as correspondences, and left derived functors that preserve sifted colimits.
-/

universe w v u u₁ u₂ u₃ u₄

open CategoryTheory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- A 2-cell `ε : i ≫ g ⟶ f` exhibits `g` as an *absolute right Kan extension* of `f` along `i`
if for every 1-cell `p : c ⟶ d` the whiskered 2-cell `i ≫ g ≫ p ⟶ f ≫ p` exhibits `g ≫ p` as a
right Kan extension of `f ≫ p` along `i`: every `θ : i ≫ h ⟶ f ≫ p` factors as `i ◁ σ` followed
by `ε ▷ p` for a unique `σ : h ⟶ g ≫ p` (composition is diagrammatic: `i ≫ g` is `g ∘ i`).
For ∞-categories the bicategory is the homotopy 2-category `qCat₂` (`SSet.QCat`).
See more: Nikolaus–Scholze, On topological cyclic homology, p. 135, prose.
Catalogue: ht-def-absolute-right-kan-extension. -/
def IsAbsoluteRightKanExtension {a b c : B} {i : a ⟶ b} {f : a ⟶ c} (g : b ⟶ c)
    (ε : i ≫ g ⟶ f) : Prop :=
  ∀ ⦃d : B⦄ (p : c ⟶ d) (h : b ⟶ d) (θ : i ≫ h ⟶ f ≫ p),
    ∃! σ : h ⟶ g ≫ p, i ◁ σ ≫ (α_ i g p).inv ≫ ε ▷ p = θ

end CategoryTheory.Bicategory

namespace CategoryTheory.Functor

open HomotopicalAlgebra

variable {C : Type u₁} [Category.{v} C] [HomotopicalCategory C]
  {D : Type u₂} [Category.{w} D] [HomotopicalCategory D]
  {H₁ : Type u₃} [Category H₁] {H₂ : Type u₄} [Category H₂]

/-- A *total left derived functor* of `F : C ⥤ D` between homotopical categories, with
localizations `γ = L₁ : C ⥤ Ho C` and `δ = L₂ : D ⥤ Ho D`: a functor `LF : Ho C ⥤ Ho D` with
`α : γ ⋙ LF ⟶ F ⋙ δ` exhibiting `LF` as the right Kan extension `Ran_γ (δ F)`. `F` need not be
homotopical or deformable.
Original citation: Riehl, Categorical Homotopy Theory, Definition 2.1.17.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 2.3; Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one,
pp. 146-147, unnumbered.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 16.1.5.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 2.3; Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009.
Original citation: Riehl, Categorical Homotopy Theory, Example 1.1.11.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 2.3; Rădulescu-Banu, Cofibrations in homotopy theory, arXiv:math/0610009.
Original citation: Riehl, Categorical Homotopy Theory, p. 17.
See more: Shulman, Homotopy limits and colimits and enriched homotopy theory, arXiv:math/0610194,
Definition 2.3.
Catalogue: ht-def-total-derived-functor. -/
def IsTotalLeftDerivedFunctor {F : C ⥤ D} {L₁ : C ⥤ H₁} {L₂ : D ⥤ H₂}
    [L₁.IsLocalization (weakEquivalences C)] [L₂.IsLocalization (weakEquivalences D)]
    (LF : H₁ ⥤ H₂) (α : L₁ ⋙ LF ⟶ F ⋙ L₂) : Prop :=
  LF.IsLeftDerivedFunctor α (weakEquivalences C)

end CategoryTheory.Functor

namespace SSet

open MonoidalCategory CartesianMonoidalCategory Limits Simplicial

/-- An *adjunction between quasi-categories `A` and `B`* in Lurie's analytic sense (a
*correspondence*): an isofibration `M ⟶ Δ¹` that is both a Cartesian and a coCartesian
fibration, with equivalences `A ≃ M₁` and `B ≃ M₀` onto its fibres over `1` and `0`. The
coCartesian edges over `0 → 1` give the left adjoint `B → A`, the Cartesian ones the right
adjoint `A → B`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §F.5.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Definition 5.2.2.1; Lurie, Higher Algebra,
Remark 7.3.6.1.
Catalogue: ht-def-adjunction-between-quasi-categories-correspondence-definitio. -/
structure AdjunctionCorrespondence (A B : SSet.{u}) [A.Quasicategory] [B.Quasicategory] where
  /-- The total quasi-category `M`. -/
  total : SSet.{u}
  /-- The projection `M ⟶ Δ¹`. -/
  proj : total ⟶ Δ[1]
  isIsofibration : IsIsofibration proj
  isCocartesianFibration : IsCocartesianFibration proj
  isCartesianFibration : IsCartesianFibration proj
  /-- The equivalence `A ⟶ M₁` onto the fibre over `1`. -/
  fromA : A ⟶ fiber proj (stdSimplex.obj₀Equiv.symm 1)
  isWeakCategoricalEquivalence_fromA : IsWeakCategoricalEquivalence fromA
  /-- The equivalence `B ⟶ M₀` onto the fibre over `0`. -/
  fromB : B ⟶ fiber proj (stdSimplex.obj₀Equiv.symm 0)
  isWeakCategoricalEquivalence_fromB : IsWeakCategoricalEquivalence fromB

/-- `Φ` *preserves sifted colimits*: it sends colimit cocones of `w`-small sifted diagrams
(`SSet.IsSiftedCategory`, HTT 5.5.8.1) to colimit cocones.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 4.15.
See more: Lurie, Higher Topos Theory, Definition 5.5.8.1.
Catalogue: ht-def-left-derived-functor. -/
def PreservesSiftedColimits {D E : SSet.{u}} (Φ : D ⟶ E) : Prop :=
  PreservesFatColimitsOfShapes {K | IsSiftedCategory K ∧ ∀ n, Small.{w} (K.obj n)} Φ

/-- `Φ : D ⟶ E` is a *left derived functor* of `φ : C ⟶ E` along `j : C ⟶ D` (Barwick: `D` is
`D(Wald∞)`, `j` its embedding): `E` admits `w`-small sifted colimits, `Φ` preserves them, and
`Φ ∘ j ≃ φ` in `h Fun(C, E)`.
See more: Barwick, On the algebraic K-theory of higher categories, Definition 4.15.
Catalogue: ht-def-left-derived-functor. -/
def IsLeftDerivedFunctorAlong {C D E : SSet.{u}} (j : C ⟶ D) (φ : C ⟶ E) (Φ : D ⟶ E) : Prop :=
  HasFatColimitsOfShapes {K | IsSiftedCategory K ∧ ∀ n, Small.{w} (K.obj n)} E ∧
    PreservesSiftedColimits.{w} Φ ∧
    Nonempty (hoObj (diagramVertex (j ≫ Φ)) ≅ hoObj (diagramVertex φ))

end SSet
