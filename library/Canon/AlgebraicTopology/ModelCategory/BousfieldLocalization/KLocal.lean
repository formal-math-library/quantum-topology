import Canon.AlgebraicTopology.ModelCategory.BousfieldLocalization.Basic
import Canon.Topology.Homotopy.Cofibration.Based
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic

universe w w' v₁ u₁ v u

open CategoryTheory Limits

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] [M : ModelCategory C]

section Ordinary

variable (K : MorphismProperty C) {D : Type w} [Category.{w'} D] (γ : C ⥤ D)
  [γ.IsLocalization (weakEquivalences C)]

/-- The class `L_K` of *`K`-equivalences*. A map `ξ : X ⟶ Y` is a `K`-equivalence if
`ξ^* : [Y, Z] ⟶ [X, Z]` is a bijection for every `K`-local object `Z`. For `K = {f}` these are
the *`f`-equivalences*.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.4.1(ii).
See more: Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definition 3.5 (A =
HoM).
Original citation: May, Ponto, More Concise Algebraic Topology, §19.4.
See more: Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definition 3.5 (A =
HoM).
Catalogue: ht-def-k-equivalence. -/
def localEquivalences : MorphismProperty C := fun _ Y ξ ↦
  ∀ Z : C, IsLocalObject K γ Z → Function.Bijective (fun g : γ.obj Y ⟶ γ.obj Z ↦ γ.map ξ ≫ g)

/-- A map `φ : X ⟶ X_K` *localizes* `X` at `K` when it is a `K`-equivalence and its target is
`K`-local.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.4.1(iii).
See more: Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definition 3.6 (A =
HoM).
Catalogue: ht-def-bousfield-localization-of-an-object. -/
def IsLocalizationAt {X XK : C} (φ : X ⟶ XK) : Prop :=
  localEquivalences K γ φ ∧ IsLocalObject K γ XK

end Ordinary

/-- A class `K` of maps at which an enriched model category is localized: its maps are cofibrations
between cofibrant objects (a cofibration with cofibrant source has a cofibrant target). Maps between
other objects are first to be replaced by such cofibrations, as their mapping objects `M(X, Z)` are
not invariant under weak equivalence.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.5.1.
See more: Lawson, An introduction to Bousfield localization, arXiv:2002.03888, §10, before Definition
10.4 (the assumption on `K`); Barwick, On (enriched) left Bousfield localizations of model
categories, arXiv:0708.2067.
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.440.
See more: Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067,
Definition 3.17; Theorem 3.18 (3.18.3)-(3.18.5) and its proof
Catalogue: ht-def-k-local-object-2. -/
class _root_.ComplementaryLemmas.IsLocalizingClass (K : MorphismProperty C) : Prop where
  /-- The maps of `K` are cofibrations. -/
  cofibration ⦃X Y : C⦄ (f : X ⟶ Y) : K f → Cofibration f
  /-- The maps of `K` have cofibrant sources. -/
  isCofibrant ⦃X Y : C⦄ (f : X ⟶ Y) : K f → IsCofibrant X

section Enriched

variable (V : Type u₁) [Category.{v₁} V] [MonoidalCategory V] [ModelCategory V]
  [EnrichedOrdinaryCategory V C] (K : MorphismProperty C)

/-- For a class `K` of cofibrations between cofibrant objects, an object `Z` is *`K`-local* in the
enriched sense if it is fibrant and, for every `f : X ⟶ Y` in `K`, the map
`f^* : M(Y, Z) ⟶ M(X, Z)` of mapping objects is a weak equivalence in `V`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.5.1(i).
See more: Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067,
Definition 3.17 (3.17.1); Theorem 3.18 (3.18.4) and proof; Bergsaker, Homotopy theory of presheaves
of Γ-spaces, arXiv:0805.1529, 6.2; Lawson, An introduction to Bousfield localization,
arXiv:2002.03888, Proposition 10.3.
Catalogue: ht-def-k-local-object-2. -/
@[nolint unusedArguments]
def IsEnrichedLocalObject [ComplementaryLemmas.IsLocalizingClass K] (Z : C) : Prop :=
  IsFibrant Z ∧ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), K f → weakEquivalences V (eHomWhiskerRight V f Z)

variable [hK : ComplementaryLemmas.IsLocalizingClass K]

/-- The class `L_K` of enriched *`K`-equivalences*. A map `ξ : X ⟶ Y` is a `K`-equivalence if
it has a cofibrant approximation `ξ' : X' ⟶ Y'` for which `(ξ')^* : M(Y', Z) ⟶ M(X', Z)` is a
weak equivalence in `V` for every enriched `K`-local object `Z`. (Some treatments state that `(ξ')^*` is
a bijection. They take `C` to be a `V`-model category, where every cofibrant approximation does if
one does; this is not assumed here.)
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.5.1(ii).
See more: Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067,
Definition 3.17 (3.17.2).
Original citation: May, Ponto, More Concise Algebraic Topology, §19.5.
See more: Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067,
Theorem 3.18.
Catalogue: ht-def-k-equivalence-2. -/
def enrichedLocalEquivalences : MorphismProperty C := fun X Y ξ ↦
  ∃ (X' Y' : C) (ξ' : X' ⟶ Y') (qX : X' ⟶ X) (qY : Y' ⟶ Y), ξ' ≫ qY = qX ≫ ξ ∧
    IsCofibrant X' ∧ Cofibration ξ' ∧ WeakEquivalence qX ∧ WeakEquivalence qY ∧
    ∀ Z : C, IsEnrichedLocalObject V K Z → weakEquivalences V (eHomWhiskerRight V ξ' Z)

/-- A map `φ : X ⟶ X_K` is a *localization of `X` at `K`* in the enriched sense if `X_K` is
enriched `K`-local and `φ` is an enriched `K`-equivalence.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.5.1(iii).
See more: Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067;
Lenz, G-global homotopy theory and algebraic K-theory, arXiv:2012.12676, Definition A.2.1.
Catalogue: ht-def-bousfield-localization-of-an-object-2. -/
def IsEnrichedLocalizationAt {X XK : C} (φ : X ⟶ XK) : Prop :=
  enrichedLocalEquivalences V K φ ∧ IsEnrichedLocalObject V K XK

/-- The *`L_K`-localization model structure*: a model structure on `C` whose weak equivalences
are the enriched `K`-equivalences `L_K`, whose cofibrations `C` are unchanged, and whose fibrations
`F_K` are the maps lifting on the right against `C ∩ L_K`. It exists if this type is nonempty. The
classes `L_K`, `C` and `F_K` are those of the given model structure `M`, named explicitly:
`modelCategory` is an instance in the later fields.
Original citation: May, Ponto, More Concise Algebraic Topology, §19.5.
See more: Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067,
Theorem 3.18.
Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.440.
See more: Malkiewich, Spectra and stable homotopy theory, Definition 5.7.1; Barwick, On (enriched) left
Bousfield localizations of model categories, arXiv:0708.2067, Definition 3.17, Theorem 3.18
(3.18.3)-(3.18.5) and its proof; Lenz, G-global homotopy theory and algebraic K-theory,
arXiv:2012.12676
Convention: in (ii) the map of mapping objects is a weak equivalence of `V`, as in (i), where some treatments state that it is a bijection; `C` need not satisfy the axioms of a `V`-model category.
Catalogue: ht-not-the-classes-l-k-and-f-k-in-the-enriched-setting-and-existenc. -/
structure EnrichedLocalizationModelStructure where
  /-- the model structure `(L_K, C, F_K)` -/
  modelCategory : ModelCategory C
  weakEquivalences_eq : @weakEquivalences C _ modelCategory.categoryWithWeakEquivalences =
    @enrichedLocalEquivalences C _ M V _ _ _ _ K hK
  cofibrations_eq : @cofibrations C _ modelCategory.categoryWithCofibrations =
    @cofibrations C _ M.categoryWithCofibrations
  fibrations_eq : @fibrations C _ modelCategory.categoryWithFibrations =
    @localFibrations C _ M (@enrichedLocalEquivalences C _ M V _ _ _ _ K hK)

end Enriched

end HomotopicalAlgebra
