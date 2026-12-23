import Mathlib.CategoryTheory.Enriched.Limits.HasConicalLimits
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

universe w u u₁ u₂ v₁ v₂

namespace CategoryTheory

open MonoidalCategory Limits Opposite
open scoped MonoidalClosed

section UnderlyingSet

variable (V : Type u) [Category.{w} V] [CartesianMonoidalCategory V]

/-- The underlying set functor `(−)₀ = V(1, −) : V → Set` of a category `V` with chosen finite
products (`[CartesianMonoidalCategory V]`): the functor corepresented by the chosen terminal
object `1 = 𝟙_ V`, so `v₀ = (𝟙_ V ⟶ v)` is the set of global elements of `v` and a map acts by
postcomposition. It is Mathlib's term `coyoneda.obj (op (𝟙_ V))`, which has no name there.
Universes: `V : Type u` with hom-sets in `Type w`; the functor takes values in `Type w`.
Not claimed: a standard treatment states this for a cartesian closed `V`; closedness is not assumed here.
The isomorphism `(b^a)₀ ≅ V(a, b)`, and the preservation of limits by `(−)₀` are statements.
Regime: a standard treatment assumes `V` is cartesian closed; here `V` need only carry
`[CartesianMonoidalCategory V]`; recovered by specialising to a `V` that also carries
`[MonoidalClosed V]`, which the body does not use.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §A.1.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144.
Catalogue: ht-def-underlying-set-functor. -/
def underlyingSetFunctor : V ⥤ Type w :=
  coyoneda.obj (op (𝟙_ V))

end UnderlyingSet

section Representable

variable (V : Type u) [Category.{w} V] [CartesianMonoidalCategory V] [MonoidalClosed V]
  {C : Type u₁} [EnrichedCategory V C]

/-- The enriched representable `V`-functor `C(c, −) : C → V` of an object `c` of a `V`-category
`C`, for a cartesian closed `V` (`[CartesianMonoidalCategory V] [MonoidalClosed V]`) enriched
over itself by `MonoidalClosed.enrichedCategorySelf`: `x ↦ C(c, x)`, acting on hom-objects by
`C(x, y) → C(c, y)^{C(c, x)}`, the adjoint transpose `MonoidalClosed.curry` of the composition
`C(c, x) × C(x, y) → C(c, y)` (Mathlib's order of the factors; a standard treatment writes
`C(x, y) × C(c, x) → C(c, y)`). Its `V`-functoriality is the transpose of the unit and
associativity laws of `C`.
Universes: `V : Type u` with hom-sets in `Type w`; `C : Type u₁`, with no condition on `u₁`.
Not claimed: the usual standing hypothesis that `V` is complete and cocomplete is not
assumed. The contravariant representables `C(−, c) : Cᵒᵖ → V` are not
declared. The agreement of the underlying functor with Mathlib's `eCoyoneda` is a statement.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §A.2.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144.
Catalogue: ht-con-enriched-representable-functor. -/
def enrichedCoyoneda (c : C) : EnrichedFunctor V C V where
  obj x := c ⟶[V] x
  map x y := MonoidalClosed.curry (eComp V c x y)
  map_id x := by
    rw [MonoidalClosed.enrichedCategorySelf_id, MonoidalClosed.id_eq,
      ← MonoidalClosed.curry_natural_left]
    congr 1
    rw [← cancel_epi (ρ_ (c ⟶[V] x)).inv, Iso.inv_hom_id, e_comp_id]
  map_comp x y z := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_natural_left, MonoidalClosed.enrichedCategorySelf_comp,
      MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry, MonoidalClosed.compTranspose_eq]
    dsimp only [MonoidalClosed.enrichedCategorySelf_hom]
    rw [tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_right_assoc, associator_inv_naturality_middle_assoc,
      whisker_exchange_assoc, ← comp_whiskerRight_assoc,
      MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
    erw [MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
    exact (e_assoc V c x y z).symm

/-- The component at `z` of the representable `V`-natural transformation `− ∘ f : C(y, −) ⇒ C(x, −)`
induced by an arrow `f : 1 → C(x, y)` of the underlying category of a `V`-category `C`, as a map
of hom-objects `C(y, z) ≅ 1 × C(y, z) → C(x, y) × C(y, z) → C(x, z)`: the inverse left unitor,
then `f` on the first factor, then composition. `V` is cartesian monoidal; no internal hom is
used, and `[MonoidalClosed V]` is not an argument of this declaration. For the underlying
category `ForgetEnrichment V C` this is Mathlib's
`eHomWhiskerRight V (ForgetEnrichment.homOf V f) (ForgetEnrichment.of V z)`, definitionally.
Universes: `V : Type u` with hom-sets in `Type w`; `C : Type u₁`.
Not claimed: this map is not the usual component, the global element
`1 → C(x, y) → C(x, z)^{C(y, z)}`; that is `(enrichedCoyonedaMap V f).app z`, the transpose of
this map. `V`-naturality in `z` is the `naturality` field of `enrichedCoyonedaMap`. Functoriality
in `f` is a statement.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §A.3.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144.
Catalogue: ht-con-representable-natural-transformation-precomposition-by-an-ar. -/
def enrichedCoyonedaMapApp {x y : C} (f : 𝟙_ V ⟶ (x ⟶[V] y)) (z : C) :
    (y ⟶[V] z) ⟶ (x ⟶[V] z) :=
  (λ_ _).inv ≫ f ▷ _ ≫ eComp V x y z

/-- The representable `V`-natural transformation `− ∘ f : C(y, −) ⇒ C(x, −)` induced by an arrow
`f : 1 → C(x, y)` of the underlying category of a `V`-category `C`, for a cartesian closed `V`
(`[CartesianMonoidalCategory V] [MonoidalClosed V]`), between the `V`-functors
`enrichedCoyoneda V y` and `enrichedCoyoneda V x`. A `V`-natural transformation is Mathlib's
`GradedNatTrans` graded by the unit `𝟙_ (Center V)`: the component at `z` is the transpose
`1 → C(x, z)^{C(y, z)}` of `enrichedCoyonedaMapApp V f z`, and the `V`-naturality is the
associativity law of `C` evaluated at `f`.
Universes: `V : Type u` with hom-sets in `Type w`; `C : Type u₁`.
Not claimed: the usual standing hypothesis that `V` is complete and cocomplete is not
assumed. Functoriality in `f` (`− ∘ id = id`, `− ∘ (g ∘ f) = (− ∘ f) ∘ (− ∘ g)`) and the
enriched Yoneda lemma are statements.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §A.3.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460;
Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144.
Catalogue: ht-con-representable-natural-transformation-precomposition-by-an-ar. -/
def enrichedCoyonedaMap {x y : C} (f : 𝟙_ V ⟶ (x ⟶[V] y)) :
    GradedNatTrans (𝟙_ (Center V)) (enrichedCoyoneda V y) (enrichedCoyoneda V x) where
  app z := MonoidalClosed.curry' (enrichedCoyonedaMapApp V f z)
  naturality z w := by
    have h : enrichedCoyonedaMapApp V f z ▷ (z ⟶[V] w) ≫ eComp V x z w =
        eComp V y z w ≫ enrichedCoyonedaMapApp V f w := by
      simp only [enrichedCoyonedaMapApp, comp_whiskerRight, Category.assoc]
      rw [← e_assoc' V x y z w, associator_naturality_left_assoc, leftUnitor_inv_whiskerRight,
        Category.assoc, Iso.inv_hom_id_assoc, ← whisker_exchange_assoc,
        ← leftUnitor_inv_naturality_assoc]
    have hl : (MonoidalClosed.curry (eComp V y z w) ⊗ₘ
        MonoidalClosed.curry' (enrichedCoyonedaMapApp V f w)) ≫
          MonoidalClosed.comp (y ⟶[V] z) (y ⟶[V] w) (x ⟶[V] w) =
        (ρ_ _).hom ≫ MonoidalClosed.curry (eComp V y z w ≫ enrichedCoyonedaMapApp V f w) := by
      rw [tensorHom_def_assoc, MonoidalClosed.whiskerLeft_curry'_comp,
        MonoidalCategory.whiskerRight_id, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
        MonoidalClosed.curry_natural_right]
    have hr : (MonoidalClosed.curry' (enrichedCoyonedaMapApp V f z) ⊗ₘ
        MonoidalClosed.curry (eComp V x z w)) ≫
          MonoidalClosed.comp (y ⟶[V] z) (x ⟶[V] z) (x ⟶[V] w) =
        (λ_ _).hom ≫
          MonoidalClosed.curry (enrichedCoyonedaMapApp V f z ▷ (z ⟶[V] w) ≫ eComp V x z w) := by
      rw [tensorHom_def'_assoc, MonoidalClosed.curry'_whiskerRight_comp,
        leftUnitor_naturality_assoc, MonoidalClosed.curry_pre_app]
    change ((λ_ _).hom ≫ (ρ_ _).inv) ≫ (MonoidalClosed.curry (eComp V y z w) ⊗ₘ
        MonoidalClosed.curry' (enrichedCoyonedaMapApp V f w)) ≫
          MonoidalClosed.comp (y ⟶[V] z) (y ⟶[V] w) (x ⟶[V] w) =
      (MonoidalClosed.curry' (enrichedCoyonedaMapApp V f z) ⊗ₘ
        MonoidalClosed.curry (eComp V x z w)) ≫
          MonoidalClosed.comp (y ⟶[V] z) (x ⟶[V] z) (x ⟶[V] w)
    rw [hl, hr, Category.assoc, Iso.inv_hom_id_assoc, h]

end Representable

section Conical

variable {J : Type u₂} [Category.{v₂} J] (V : Type u) [Category.{w} V] [MonoidalCategory V]
  {C : Type u₁} [Category.{v₁} C] [EnrichedOrdinaryCategory V C]

/-- A cone `c = (λ : Δℓ ⇒ F)`, `ℓ = c.pt`, over an unenriched diagram `F : J → C` in a
`V`-category is a conical limit when composition with `λ` exhibits each hom-object `C(x, ℓ)` as
the limit `lim_{j ∈ J} C(x, Fj)` in `V`, i.e. every `C(x, −) = eCoyoneda V x : C → V` carries
`c` to a limit cone (and, as in Mathlib's `HasConicalLimit`, `c` is required to be a limit cone
in `C`). Here `V` is any monoidal category and the `V`-category is an ordinary category `C`
with a compatible enrichment (`[EnrichedOrdinaryCategory V C]`), which stands for the usual
`V`-category together with its underlying category. This is the cone-level form of Mathlib's
`Enriched.HasConicalLimit`.
Universes: `V : Type u` with hom-sets in `Type w`; `C : Type u₁` with hom-sets in `Type v₁`;
`J : Type u₂` with hom-sets in `Type v₂`; the six levels are independent.
Not claimed: the usual hypotheses that `V` is complete and cartesian closed and that `J` is
small are not assumed, and no limit `lim_{j ∈ J} C(x, Fj)` is assumed to exist in `V`
beforehand. The `V`-naturality in `x` of the isomorphism is not a field:
it holds for every cone. This is a predicate on a cone, not a chosen limit object.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §A.5.
See more: Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.3.11; Shulman, Homotopy limits and
colimits and enriched homotopy theory, arXiv:math/0610194, §11, after Definition 11.1.
Catalogue: ht-def-conical-limit-2. -/
structure Limits.Cone.IsConicalLimit {F : J ⥤ C} (c : Cone F) : Prop where
  /-- The cone is a limit cone in the underlying category. -/
  isLimit : Nonempty (IsLimit c)
  /-- The maps `C(x, ℓ) → C(x, Fj)` exhibit `C(x, ℓ)` as the limit in `V`. -/
  isLimit_eCoyoneda (x : C) : Nonempty (IsLimit ((eCoyoneda V x).mapCone c))

/-- A cocone `c = (γ : F ⇒ Δk)`, `k = c.pt`, over an unenriched diagram `F : J → C` in a
`V`-category is a conical colimit when composition with `γ` exhibits each hom-object `C(k, x)`
as the limit `lim_{j ∈ Jᵒᵖ} C(Fj, x)` in `V`, i.e. every `C(−, x) : Cᵒᵖ → V`, the ordinary
functor `(eHomFunctor V C).flip.obj x`, carries the cone `c.op` over `F.op` to a limit cone
(and `c` is required to be a colimit cocone in `C`). Here `V` is any monoidal category and the
`V`-category is an ordinary category `C` with a compatible enrichment
(`[EnrichedOrdinaryCategory V C]`). The apex is sometimes written `c`; here `c` is the cocone.
Universes: as for `Limits.Cone.IsConicalLimit`, six independent levels `u`, `w`, `u₁`, `v₁`,
`u₂`, `v₂`.
Not claimed: the usual hypotheses that `V` is complete and cartesian closed and that `J` is
small are not assumed, and no limit in `V` is assumed to exist beforehand. No braiding on `V`
and no enriched opposite category are used: `C(−, x)` is an ordinary functor on `Cᵒᵖ`. The
`V`-naturality in `x` of the isomorphism is not a field. Mathlib has no conical colimits, so there is no Mathlib notion to agree with.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §A.5.
See more: Riehl–Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.3.11; Shulman, Homotopy limits and
colimits and enriched homotopy theory, arXiv:math/0610194, §11, after Definition 11.1.
Catalogue: ht-def-conical-limit-2. -/
structure Limits.Cocone.IsConicalColimit {F : J ⥤ C} (c : Cocone F) : Prop where
  /-- The cocone is a colimit cocone in the underlying category. -/
  isColimit : Nonempty (IsColimit c)
  /-- The maps `C(c.pt, x) → C(Fj, x)` exhibit `C(c.pt, x)` as the limit in `V`. -/
  isLimit_eYoneda (x : C) : Nonempty (IsLimit (((eHomFunctor V C).flip.obj x).mapCone c.op))

end Conical

end CategoryTheory
