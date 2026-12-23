import Canon.AlgebraicTopology.Localization.Space
import Canon.AlgebraicTopology.ModelCategory.LeftProper
import Mathlib.CategoryTheory.Localization.Predicate

universe w w' u

open CategoryTheory HomotopicalAlgebra AlgebraicTopology
open TopCat.modelCategoryQuillen

namespace TopCat

/-- A map `ξ : X → Y` is an *`𝒜`-cohomology isomorphism*, for a class `𝒜` of abelian groups, if
`ξ^* : H^n(Y; A) → H^n(X; A)` is an isomorphism for every `A ∈ 𝒜` and every `n ≥ 0`, where
`H^n(X; A) = H^n(Hom_ℤ(C_*(X; ℤ), A))` is singular cohomology. The abelian group `A` is taken as a
module `M` over `ℤ` (lifted to `Type u`), and membership is tested on `Multiplicative M`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 3.3.6.
See more: Scoccola, Nilpotent types and fracture squares in homotopy type theory, arXiv:1903.03245,
§3.
Catalogue: ht-def-a-cohomology-isomorphism. -/
def IsACohomologyIso (A : ∀ (M : Type u) [CommGroup M], Prop) {X Y : TopCat.{u}} (f : X ⟶ Y) :
    Prop :=
  ∀ (M : ModuleCat.{u} (ULift.{u} ℤ)), A (Multiplicative M) → ∀ n : ℕ,
    IsIso (HomologicalComplex.homologyMap
      ((((linearYoneda (ULift.{u} ℤ) (ModuleCat.{u} (ULift.{u} ℤ))).obj M).mapHomologicalComplex
        _).map ((HomologicalComplex.opFunctor _ _).map
          (((singularChainComplexFunctor (ModuleCat.{u} (ULift.{u} ℤ))).obj
            (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).map f).op)) n)

end TopCat

namespace TopPair.HomologyPretheory

variable (E : HomologyPretheory.{u} AddCommGrpCat.{u} (ComplexShape.down ℤ))

/-- The class `L_E` of *`E`-equivalences*: maps `ξ : X → Y` inducing an isomorphism
`ξ_* : E_n(X) → E_n(Y)` for every `n ∈ ℤ`.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.2.
See more: Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definition 9.1;
Definitions 4.2, 4.4.
Catalogue: ht-def-e-local-space-and-localization-at-a-generalized-homology-the. -/
def equivalences : MorphismProperty TopCat.{u} := fun _ _ ξ =>
  ∀ n : ℤ, IsIso ((E.H n).map ξ)

section Local

variable {D : Type w} [Category.{w'} D] (γ : TopCat.{u} ⥤ D)

/-- A space `Z` is *`E`-local* if it is `L_E`-local in the q-model structure (Definition 19.2.1):
`Z` is q-fibrant and, for every `E`-equivalence `ξ : X → Y`, the map
`ξ^* : [Y, Z] → [X, Z]` of morphism sets of the homotopy category `γ` is a bijection; `γ` is
required to be a localization of spaces at the q-weak equivalences.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.2.
See more: Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definition 9.1;
Definitions 4.2, 4.4.
Catalogue: ht-def-e-local-space-and-localization-at-a-generalized-homology-the. -/
def IsLocalSpace [γ.IsLocalization (weakEquivalences TopCat.{u})] (Z : TopCat.{u}) : Prop :=
  IsFibrant Z ∧ ∀ ⦃X Y : TopCat.{u}⦄ (ξ : X ⟶ Y), E.equivalences ξ →
    Function.Bijective (fun g : γ.obj Y ⟶ γ.obj Z ↦ γ.map ξ ≫ g)

/-- A map `φ : X → X_E` is a *localization of `X` at `E`* if `X_E` is `E`-local and `φ` is an
`E`-equivalence.
Original citation: May, Ponto, More Concise Algebraic Topology, Definition 19.2.2.
See more: Lawson, An introduction to Bousfield localization, arXiv:2002.03888, Definition 9.1;
Definitions 4.2, 4.4.
Catalogue: ht-def-e-local-space-and-localization-at-a-generalized-homology-the. -/
def IsLocalizationMap [γ.IsLocalization (weakEquivalences TopCat.{u})] {X Z : TopCat.{u}}
    (φ : X ⟶ Z) : Prop :=
  E.equivalences φ ∧ E.IsLocalSpace γ Z

end Local

/-- The class `F_E` of *`E`-fibrations*: the maps with the right lifting property
with respect to `C_q ∩ L_E`, the q-cofibrations that are `E`-equivalences.
Original citation: May, Ponto, More Concise Algebraic Topology, §19.3.
See more: Malkiewich, Spectra and stable homotopy theory, Definition 5.7.1; Lawson, An introduction to
Bousfield localization, arXiv:2002.03888.
Catalogue: ht-not-notation-f-e-for-the-e-fibrations. -/
def fibrations : MorphismProperty TopCat.{u} :=
  (E.equivalences ⊓ cofibrations TopCat.{u}).rlp

end TopPair.HomologyPretheory
