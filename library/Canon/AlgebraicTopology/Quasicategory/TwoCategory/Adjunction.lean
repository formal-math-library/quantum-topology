import Canon.AlgebraicTopology.Quasicategory.Cosmos.Basic
import Canon.AlgebraicTopology.Quasicategory.Presentable.Adjointable
import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.MorphismProperty.Basic

universe v u

open CategoryTheory Bicategory Simplicial

namespace CategoryTheory.SimplicialCategory

variable (C : Type u) [Category.{v} C] [SimplicialCategory C]

/-- The `Cat`-enrichment of `T` by the homotopy categories `h Maps_T(s, t)`, obtained by
transporting the simplicial enrichment along `hoFunctor` (as for `SSet.QCat`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 12, §4.3.1, p. 520.
Catalogue: rt-def-subcategory-d-1-morphisms-admitting-left-adjoint. -/
abbrev catEnrichedOrdinaryCategory :
    EnrichedOrdinaryCategory Cat (TransportEnrichment SSet.hoFunctor.{v} C) :=
  TransportEnrichment.enrichedOrdinaryCategory C SSet.hoFunctor.{v}
    (SSet.hoFunctor.unitHomEquiv · |>.trans <| Functor.equivCatHom _ _)
    (congrArg (Functor.toCatHom) <| SSet.hoFunctor.unitHomEquiv_eq · ·)

/-- `T^{ordn}`, the ordinary 2-category of `T`. It has the objects and 1-morphisms of `T`, and
its 2-morphisms are the morphisms of the homotopy categories `h Maps_T(s, t)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 12, §4.3.1, p. 520.
Catalogue: rt-def-subcategory-d-1-morphisms-admitting-left-adjoint. -/
def HomotopyBicategory : Type u :=
  CatEnrichedOrdinary (TransportEnrichment SSet.hoFunctor.{v} C)

instance : Bicategory (HomotopyBicategory.{v} C) :=
  let := catEnrichedOrdinaryCategory C
  inferInstanceAs (Bicategory (CatEnrichedOrdinary (TransportEnrichment SSet.hoFunctor.{v} C)))

/-- `D ⊂ T_{1-Cat}`: the 1-full subcategory of the 1-morphisms of `T` that admit a left adjoint,
i.e. that are right adjoints in `T^{ordn}`. It has all objects of `T`, and a 1-full
subcategory is determined by its 1-morphisms, so `D` is carried by this class.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 12, §4.3.1, p. 520.
Catalogue: rt-def-subcategory-d-1-morphisms-admitting-left-adjoint. -/
def admitsLeftAdjoint : MorphismProperty C :=
  fun s t α => Bicategory.IsRightAdjoint (B := HomotopyBicategory.{v} C) (a := t) (b := s) α

variable {C} [IsQuasicategoricallyEnriched C]

/-- The Hom-(∞,1)-category `Maps_T(s, t)` as an object of `SSet.QCat`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 12, §4.2.2, inside the
statement of Lemma 4.2.3, p. 519.
Catalogue: rt-def-beck-chevalley-condition. -/
abbrev homQCat (s t : C) : SSet.QCat.{v} := ⟨sHom s t, inferInstance⟩

/-- Post-composition `(α ∘ –) : Maps_T(s, t₀) ⟶ Maps_T(s, t₁)` with `α : t₀ ⟶ t₁`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 12, §4.2.2, inside the
statement of Lemma 4.2.3, p. 519.
Catalogue: rt-def-beck-chevalley-condition. -/
def postcomp (s : C) {t₀ t₁ : C} (α : t₀ ⟶ t₁) : homQCat s t₀ ⟶ homQCat s t₁ :=
  ObjectProperty.homMk (eHomWhiskerLeft SSet s α)

/-- Pre-composition `(– ∘ β) : Maps_T(s₁, t) ⟶ Maps_T(s₀, t)` with `β : s₀ ⟶ s₁`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 12, §4.2.2, inside the
statement of Lemma 4.2.3, p. 519.
Catalogue: rt-def-beck-chevalley-condition. -/
def precomp {s₀ s₁ : C} (β : s₀ ⟶ s₁) (t : C) : homQCat s₁ t ⟶ homQCat s₀ t :=
  ObjectProperty.homMk (eHomWhiskerRight SSet β t)

/-- The tautological isomorphism `(– ∘ β) ∘ (α ∘ –) ≃ (α ∘ –) ∘ (– ∘ β)`; in this model it is an
equality (associativity of the enriched composition).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 12, §4.2.2, inside the
statement of Lemma 4.2.3, p. 519.
Catalogue: rt-def-beck-chevalley-condition. -/
@[simp]
lemma postcomp_comp_precomp {t₀ t₁ : C} (α : t₀ ⟶ t₁) {s₀ s₁ : C} (β : s₀ ⟶ s₁) :
    postcomp s₁ α ≫ precomp β t₁ = precomp β t₀ ≫ postcomp s₀ α :=
  ObjectProperty.hom_ext _ (eHom_whisker_exchange SSet β α)

/-- The *Beck–Chevalley condition* for `α : t₀ ⟶ t₁` relative to `β : s₀ ⟶ s₁`. The functors
`(α ∘ –)` on `Maps_T(s₁, –)` and on `Maps_T(s₀, –)` admit left adjoints `(α ∘ –)_L`, and the
natural transformation `(α ∘ –)_L ∘ (– ∘ β) ⟶ (– ∘ β) ∘ (α ∘ –)_L`, obtained by adjunction (the
mate) from `(– ∘ β) ∘ (α ∘ –) ≃ (α ∘ –) ∘ (– ∘ β)`, is an isomorphism. That is, the square of
post- and pre-composition functors is left adjointable.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 12, §4.2.2, inside the
statement of Lemma 4.2.3, p. 519.
Catalogue: rt-def-beck-chevalley-condition. -/
def IsBeckChevalley {t₀ t₁ : C} (α : t₀ ⟶ t₁) {s₀ s₁ : C} (β : s₀ ⟶ s₁) : Prop :=
  Bicategory.IsLeftAdjointableSquare (eqToIso (postcomp_comp_precomp α β))

end CategoryTheory.SimplicialCategory
