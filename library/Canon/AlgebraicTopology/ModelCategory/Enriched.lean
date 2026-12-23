import Canon.AlgebraicTopology.ModelCategory.Monoidal
import Canon.CategoryTheory.Enriched.Cosmos
import Mathlib.AlgebraicTopology.ModelCategory.Cylinder

/-!
# Enriched model categories

Pushout products and pullback powers for a category on which a monoidal category acts, model
categories enriched over a monoidal model category, and homotopies along a cylinder on the unit.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction Opposite

namespace CategoryTheory.MonoidalCategory

variable (V : Type u₁) [Category.{v₁} V] [MonoidalCategory V] (M : Type u₂) [Category.{v₂} M]
  [MonoidalLeftAction V M]

/-- The pushout product of a map `k : V₀ ⟶ W` of `V` and a map `f : X ⟶ Y` of a category `M` on
which `V` acts: the map `W ⊙ X ⊔_{V₀ ⊙ X} V₀ ⊙ Y ⟶ W ⊙ Y` induced by `k ⊙ Y` and `W ⊙ f`, the
Leibniz construction of the action bifunctor, functorial in both arrows.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 4.4.4 (Leibniz tensor); Riehl, Inductive presentations of generalized Reedy categories,
Definition 2.1; Malkiewich, Spectra and stable homotopy theory, Definition 5.5.6.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 4.4.4 (Leibniz tensor); Riehl, Inductive presentations of generalized Reedy categories,
Definition 2.1; Malkiewich, Spectra and stable homotopy theory, Definition 5.5.6.
Catalogue: ht-con-pushout-product. -/
noncomputable abbrev MonoidalLeftAction.pushoutProduct [HasPushouts M] :
    Arrow V ⥤ Arrow M ⥤ Arrow M :=
  (curriedAction V M).leibnizPushout

variable {V M}

/-- The pullback power (cotensor corner map) of a map `k : V₀ ⟶ W` of `V` and a map `f : X ⟶ Y` of
a closed `V`-module `M`: the map `{W, X} ⟶ {V₀, X} ×_{{V₀, Y}} {W, Y}` induced by `{k, X}` and
`{W, f}`, the Leibniz construction of the cotensor bifunctor, functorial in both arrows.
Original citation: May, Ponto, More Concise Algebraic Topology.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 4.4.4 (Leibniz cotensor); Riehl, Inductive presentations of generalized Reedy categories,
Definition 2.1.
Catalogue: ht-con-pullback-power-cotensor-corner-map. -/
noncomputable abbrev ClosedModule.pullbackPower (C : ClosedModule V M) [HasPullbacks M] :
    (Arrow V)ᵒᵖ ⥤ Arrow M ⥤ Arrow M :=
  C.cotensor.leibnizPullback

end CategoryTheory.MonoidalCategory

namespace HomotopicalAlgebra

/-- A `V`-model category. `V` is a cosmos (complete, cocomplete, symmetric monoidal and closed) whose
model structure is monoidal: the pushout-product axiom holds for `⊗`, and `QI ⊗ X ⟶ X` and
`X ⊗ QI ⟶ X` are weak equivalences for cofibrant `X`. `M` is a model category, complete, cocomplete,
tensored and cotensored over `V`, such that the pushout product `k □ f` of cofibrations is a
cofibration, acyclic if `k` or `f` is, and `QI ⊙ X ⟶ 𝟙_ V ⊙ X ≅ X` is a weak equivalence for every
cofibrant replacement `q : QI ⟶ 𝟙_ V` and every cofibrant `X`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 16.4.7(ii).
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 4.4.9; Definition 4.4.11; Shulman, Homotopy limits and colimits and enriched homotopy
theory, arXiv:math/0610194.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 16.4.7.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definition 4.4.9; Definition 4.4.11; Shulman, Homotopy limits and colimits and enriched homotopy
theory, arXiv:math/0610194.
Original citation: Riehl, Categorical Homotopy Theory, Definition 11.4.7.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definitions 4.4.9 and 4.4.11; Lurie, Higher Topos Theory, arXiv:math/0608040, Definition A.3.1.5;
Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067, Definition
3.2.
Original citation: Riehl, Categorical Homotopy Theory, p. 44.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definitions 4.4.9 and 4.4.11; Lurie, Higher Topos Theory, arXiv:math/0608040, Definition A.3.1.5;
Barwick, On (enriched) left Bousfield localizations of model categories, arXiv:0708.2067, Definition
3.2.
Catalogue: ht-def-v-model-category. -/
class MonoidalEnrichedModelCategory (V : Type u₁) [Category.{v₁} V] [MonoidalCategory V]
    [ModelCategory V] (M : Type u₂) [Category.{v₂} M] [ModelCategory M]
    [MonoidalLeftAction V M] : Prop where
  /-- `V` is a cosmos -/
  isCosmos : ∃ (_ : SymmetricCategory V) (_ : MonoidalClosed V), IsCosmos V := by
    exact ⟨inferInstance, inferInstance, ⟨inferInstance, inferInstance⟩⟩
  /-- `V` satisfies the pushout-product axiom -/
  monoidalModelCategory : MonoidalModelCategory V
  /-- the left unit axiom of `V` -/
  weakEquivalence_unit_tensor {Q : V} (q : Q ⟶ 𝟙_ V) [IsCofibrant Q] [WeakEquivalence q] (X : V)
    [IsCofibrant X] : WeakEquivalence (q ▷ X ≫ (λ_ X).hom)
  /-- the right unit axiom of `V` -/
  weakEquivalence_tensor_unit {Q : V} (q : Q ⟶ 𝟙_ V) [IsCofibrant Q] [WeakEquivalence q] (X : V)
    [IsCofibrant X] : WeakEquivalence (X ◁ q ≫ (ρ_ X).hom)
  /-- `M` is tensored and cotensored over `V` -/
  nonempty_closedModule : Nonempty (ClosedModule V M)
  /-- the underlying category of `M` is complete -/
  hasLimits : HasLimits M
  /-- the underlying category of `M` is cocomplete -/
  hasColimits : HasColimits M
  /-- the pushout-product axiom for the action (Lemma 16.4.5(ii)) -/
  isLeftQuillenBifunctor_action : IsLeftQuillenBifunctor (curriedAction V M)
  /-- the unit axiom of `M` -/
  weakEquivalence_unit_action {Q : V} (q : Q ⟶ 𝟙_ V) [IsCofibrant Q] [WeakEquivalence q] (X : M)
    [IsCofibrant X] : WeakEquivalence (q ⊵ₗ X ≫ (λₗ X).hom)

variable {V : Type u₁} [Category.{v₁} V] [MonoidalCategory V] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction V M]

/-- A cylinder `Cyl(I)` on the unit of `V` is classical for a closed `V`-module `M` (the
addendum's requirement on the fixed cylinder): it is good, `Cyl(I) ⊙ X ⟶ 𝟙_ V ⊙ X ≅ X` is a weak
equivalence for cofibrant `X`, and `{𝟙_ V, Y} ⟶ {Cyl(I), Y}` is one for fibrant `Y`.
Original citation: May, Ponto, More Concise Algebraic Topology, 16.4.10.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definitions 3.3.4 and 4.4.11.
Catalogue: ht-def-classical-homotopy. -/
class Cylinder.IsClassical [ModelCategory V] [ModelCategory M] (C : ClosedModule V M)
    (P : Cylinder (𝟙_ V)) : Prop where
  /-- the cylinder is good -/
  isGood : P.IsGood
  /-- `Cyl(I) ⊙ X ⟶ X` is a weak equivalence for cofibrant `X` -/
  weakEquivalence_action (X : M) [IsCofibrant X] : WeakEquivalence (P.π ⊵ₗ X ≫ (λₗ X).hom)
  /-- `{𝟙_ V, Y} ⟶ {Cyl(I), Y}` is a weak equivalence for fibrant `Y` -/
  weakEquivalence_cotensor (Y : M) [IsFibrant Y] : WeakEquivalence ((C.cotensor.map P.π.op).app Y)

/-- A classical homotopy from `f` to `g : X ⟶ Y`, for a fixed cylinder `Cyl(I)` on the unit of
`V`: a map `h : Cyl(I) ⊙ X ⟶ Y` whose restrictions along `i₀ ⊙ X` and `i₁ ⊙ X` are `f` and `g`
(through `𝟙_ V ⊙ X ≅ X`).
Original citation: May, Ponto, More Concise Algebraic Topology, 16.4.10.
See more: Riehl, Homotopical categories: from model categories to (∞,1)-categories, arXiv:1904.00886,
Definitions 3.3.4 and 4.4.11.
Catalogue: ht-def-classical-homotopy. -/
structure ClassicalHomotopy [CategoryWithWeakEquivalences V] (P : Cylinder (𝟙_ V)) {X Y : M}
    (f g : X ⟶ Y) where
  /-- the homotopy `Cyl(I) ⊙ X ⟶ Y` -/
  h : P.I ⊙ₗ X ⟶ Y
  /-- it starts at `f` -/
  h₀ : P.i₀ ⊵ₗ X ≫ h = (λₗ X).hom ≫ f
  /-- it ends at `g` -/
  h₁ : P.i₁ ⊵ₗ X ≫ h = (λₗ X).hom ≫ g

end HomotopicalAlgebra
