/-
The Cauchy completion of a small enriched category.
-/
import Canon.CategoryTheory.Enriched.PresheafCategory
import Mathlib.CategoryTheory.Enriched.EnrichedCat

/-!
# The Cauchy completion of a small enriched category

Let `V` be a closed symmetric monoidal category, enriched over itself, and `C` a small
`V`-category.  A presheaf `P : Cᵒᵖ ⥤ V` is a profunctor from the one-point `V`-category to `C`,
and a copresheaf `Q : C ⥤ V` is a profunctor from `C` to the one-point `V`-category.  Their two
composites are the object `∫^c Q c ⊗ P c` of `V`, a coend, and the profunctor
`(c', c) ↦ P c' ⊗ Q c` from `C` to `C`.

* `CategoryTheory.EnrichedFunctor.HasProfunctorRightAdjoint P`: the presheaf `P` has a right
  adjoint in the bicategory of `V`-profunctors: a copresheaf `Q` with a unit
  `𝟙 ⟶ ∫^c Q c ⊗ P c` and a counit `P c' ⊗ Q c ⟶ C(c', c)`, subject to the two triangle
  identities.
* `CategoryTheory.enrichedCauchyCompletion V C`: the Cauchy completion of `C`, the full
  `V`-subcategory of the presheaf category `[Cᵒᵖ, V]` on the presheaves that have a right
  adjoint, as a bundled `V`-category.
-/

universe w u

open CategoryTheory MonoidalCategory Opposite

attribute [local instance] MonoidalClosed.enrichedCategorySelf

namespace CategoryTheory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  [MonoidalClosed V] {C : Type w} [EnrichedCategory V C]

/-- The presheaf `P` on `C`, seen as a profunctor from the one-point `V`-category to `C`, has a
right adjoint in the bicategory of `V`-profunctors.  Such an adjoint is a copresheaf
`right : C ⥤ V`, seen as a profunctor from `C` to the one-point `V`-category, with

* a coend `∫^c right c ⊗ P c`, the composite profunctor on the one-point `V`-category, given as a
  universal cowedge `coend` with legs `right c ⊗ P c ⟶ coend.pt`;
* a unit `𝟙 ⟶ ∫^c right c ⊗ P c`;
* a counit `P c' ⊗ right c ⟶ C(c', c)` from the composite profunctor on `C` to the hom-objects
  of `C`, compatible with the actions of `C` on `right` and on `P`;

such that the two triangle identities hold.  The first says that, for every `c'`, the composite
`P c' ≅ P c' ⊗ 𝟙 ⟶ P c' ⊗ ∫^c right c ⊗ P c ⟶ P c'` is the identity, where the last morphism
is the one whose restriction to the leg at `c` is the counit `P c' ⊗ right c ⟶ C(c', c)`
followed by the action `C(c', c) ⊗ P c ⟶ P c'`.  The second says the same of
`right c ≅ 𝟙 ⊗ right c ⟶ (∫^c'' right c'' ⊗ P c'') ⊗ right c ⟶ right c`, whose last morphism
restricts on the leg at `c''` to the counit `P c'' ⊗ right c ⟶ C(c'', c)` followed by the action
`right c'' ⊗ C(c'', c) ⟶ right c`. -/
def EnrichedFunctor.HasProfunctorRightAdjoint (P : EnrichedFunctor V Cᵒᵖ V) : Prop :=
  ∃ (right : EnrichedFunctor V C V) (coend : EnrichedCowedge P right)
    (unit : 𝟙_ V ⟶ coend.pt)
    (counit : ∀ c' c : C, P.obj (op c') ⊗ right.obj c ⟶ (c' ⟶[V] c)),
    coend.IsUniversal ∧
    (∀ c' c₁ c₂ : C, (α_ _ _ _).hom ≫ P.obj (op c') ◁ right.act c₁ c₂ ≫ counit c' c₂ =
      counit c' c₁ ▷ (c₁ ⟶[V] c₂) ≫ eComp V c' c₁ c₂) ∧
    (∀ c₁ c₂ c : C, (α_ _ _ _).inv ≫ ((β_ _ _).hom ≫ P.act (op c₂) (op c₁)) ▷ right.obj c ≫
      counit c₁ c = (c₁ ⟶[V] c₂) ◁ counit c₂ c ≫ eComp V c₁ c₂ c) ∧
    (∀ c' : C, ∃ a : P.obj (op c') ⊗ coend.pt ⟶ P.obj (op c'),
      (∀ c : C, P.obj (op c') ◁ MonoidalClosed.uncurry (coend.ι c) ≫ a =
        (α_ _ _ _).inv ≫ counit c' c ▷ P.obj (op c) ≫ (β_ _ _).hom ≫ P.act (op c) (op c')) ∧
      (ρ_ _).inv ≫ P.obj (op c') ◁ unit ≫ a = 𝟙 _) ∧
    (∀ c : C, ∃ b : coend.pt ⊗ right.obj c ⟶ right.obj c,
      (∀ c'' : C, MonoidalClosed.uncurry (coend.ι c'') ▷ right.obj c ≫ b =
        (α_ _ _ _).hom ≫ right.obj c'' ◁ counit c'' c ≫ right.act c'' c) ∧
      (λ_ _).inv ≫ unit ▷ right.obj c ≫ b = 𝟙 _)

variable (V C)

/-- The Cauchy completion `Cauchy(C)` of a small `V`-category `C`, for a closed symmetric monoidal
category `V` enriched over itself, as a bundled `V`-category: the full `V`-subcategory of the
presheaf category `[Cᵒᵖ, V]`, which is the category of the profunctors from the one-point
`V`-category to `C`, on the presheaves that have a right adjoint in the bicategory of
`V`-profunctors.  Its objects are these presheaves, and its hom-objects, identities and
composition are those of `[Cᵒᵖ, V]`.

Convention: instead of all small limits and colimits in `V`, only the existence of the ends `∫_c V(F c, G c)` is assumed, and the coend `∫^c Q c ⊗ P c` is part of the datum of a right adjoint `Q` of `P`; the ends and the coends exist when `V` has all small limits and colimits.

See more: cooke-excision-skein-categories p.35 -/
noncomputable def enrichedCauchyCompletion
    [∀ F G : EnrichedFunctor V Cᵒᵖ V, HasEnrichedEnd F G] : EnrichedCat.{w, u, max u w} V :=
  @EnrichedCat.of V _ _ {P : EnrichedFunctor V Cᵒᵖ V // P.HasProfunctorRightAdjoint}
    { Hom := fun P Q => (enrichedPresheafCategory V C).Hom P.1 Q.1
      id := fun P => (enrichedPresheafCategory V C).id P.1
      comp := fun P Q R => (enrichedPresheafCategory V C).comp P.1 Q.1 R.1
      id_comp := fun P Q => (enrichedPresheafCategory V C).id_comp P.1 Q.1
      comp_id := fun P Q => (enrichedPresheafCategory V C).comp_id P.1 Q.1
      assoc := fun P Q R S => (enrichedPresheafCategory V C).assoc P.1 Q.1 R.1 S.1 }

end CategoryTheory
