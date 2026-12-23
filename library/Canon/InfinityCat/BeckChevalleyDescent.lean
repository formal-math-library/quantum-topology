import Canon.InfinityCat.AdjointableFamily
import Canon.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.CoCartesianSectionsQuasicategory
import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal

/-!
# The totalisation of an augmented cosimplicial infinity-category

An augmented cosimplicial infinity-category is given by a coCartesian fibration over the nerve of
the augmented simplex category.  Its totalisation is the infinity-category of coCartesian
sections over the simplex category, and it receives a map from the fibre over the initial
object, through the coCartesian sections over the whole augmented simplex category.

## Main definitions

* `InfinityCat.augmentationCategory p`, `InfinityCat.zerothCategory p`: the values at `[-1]`
  and `[0]`.
* `InfinityCat.IsCoaugmentation p G`: `G` is the coaugmentation.
* `InfinityCat.totalization p`: the limit of the underlying cosimplicial infinity-category.
* `InfinityCat.IsTotalizationComparison p θ`: `θ` is the map from the augmentation to the
  totalisation.
* `InfinityCat.AugDelta.bottomShift`, `InfinityCat.AugDelta.bottomCoface`: ordinal sum with
  `[0]` on the left and the coface that omits the new bottom element.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

/-- The augmented simplex category, lifted to the universe `u`. -/
abbrev AugDelta : Type u := AsSmall.{u} AugmentedSimplexCategory

namespace AugDelta

/-- The augmentation `[-1]`, the initial object. -/
def point : AugDelta.{u} := AsSmall.up.obj WithInitial.star

/-- The object `[0]`. -/
def zero : AugDelta.{u} := AsSmall.up.obj (WithInitial.of ⦋0⦌)

/-- The functor `[n] ↦ [0] ⋆ [n]` of ordinal sum with `[0]` on the left on the augmented simplex
category: a map `α` goes to the map that fixes the new bottom element and is `α` above it.

See more: lurie-ha p.704 ; lurie-ha p.706
Convention: ordinal sum is the tensor product of Mathlib's augmented simplex category, with [0] as left factor. -/
def bottomShift :
    AsSmall.{u} AugmentedSimplexCategory ⥤ AsSmall.{u} AugmentedSimplexCategory :=
  AsSmall.down ⋙ MonoidalCategory.tensorLeft (WithInitial.of ⦋0⦌ : AugmentedSimplexCategory) ⋙
    AsSmall.up

/-- The coface `d⁰ : [n] ⟶ [0] ⋆ [n]` whose image omits the new bottom element, for `n ≥ -1`;
for `n = -1` it is the map `[-1] ⟶ [0]`.

See more: lurie-ha p.704 -/
def bottomCoface (x : AsSmall.{u} AugmentedSimplexCategory) : x ⟶ bottomShift.obj x :=
  AsSmall.up.map (AugmentedSimplexCategory.inr (WithInitial.of ⦋0⦌) (AsSmall.down.obj x))

/-- The map from the nerve of the simplex category. -/
abbrev inclusion : nerve (AsSmall.{u} SimplexCategory) ⟶ nerve AugDelta.{u} :=
  nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up)

end AugDelta

variable {X : SSet.{u}} (p : X ⟶ nerve (AsSmall.{u} AugmentedSimplexCategory)) [InnerFibration p]

/-- The augmentation `C⁻¹` of the augmented cosimplicial infinity-category given by `p`: the
fibre over the initial object `[-1]`.

See more: lurie-ha p.705
Convention: an augmented cosimplicial ∞-category is given by a coCartesian fibration over the nerve of the augmented simplex category, its values being the fibres. -/
noncomputable def augmentationCategory : SSet.QCat.{u} :=
  fibreQCat p AugDelta.point

/-- The term `C⁰` of the augmented cosimplicial infinity-category given by `p`: the fibre over
`[0]`.

See more: lurie-ha p.705
Convention: an augmented cosimplicial ∞-category is given by a coCartesian fibration over the nerve of the augmented simplex category, its values being the fibres. -/
noncomputable def zerothCategory : SSet.QCat.{u} :=
  fibreQCat p AugDelta.zero

/-- A functor `G : C⁻¹ ⟶ C⁰` is *the coaugmentation* of the augmented cosimplicial
infinity-category given by `p` if it is associated to the morphism `[-1] ⟶ [0]`; this determines
it up to natural equivalence.

See more: lurie-ha p.705
Convention: the functor of a morphism is the functor associated to it by the coCartesian fibration, determined up to natural equivalence. -/
def IsCoaugmentation (G : augmentationCategory p ⟶ zerothCategory p) : Prop :=
  IsAssociatedFunctor p (nerve.edgeMk (AugDelta.bottomCoface AugDelta.point)) G.hom

/-- The coCartesian sections of `p` over the whole augmented simplex category. -/
noncomputable def augmentedSections : SSet.QCat.{u} :=
  ⟨(coCartesianSections p (fst (nerve AugDelta.{u}) Δ[0]) : SSet.{u}),
    quasicategory_coCartesianSections_point p _⟩

/-- The *totalisation* of the augmented cosimplicial infinity-category given by `p`, the limit
of the cosimplicial infinity-category underlying it: the infinity-category of coCartesian
sections of `p` over the simplex category, that is of the maps from the nerve of the simplex
category to `X` over the inclusion that send every morphism to a coCartesian edge.

See more: lurie-ha p.703 ; lurie-ha p.704 ; lurie-htt p.234
Convention: an augmented cosimplicial ∞-category is a coCartesian fibration over the nerve of the augmented simplex category; its limit over the simplex category is taken as the coCartesian sections, a model of the limit in Cat∞ by HTT 3.3.3.2. -/
noncomputable def totalization : SSet.QCat.{u} :=
  ⟨(coCartesianSections p (AugDelta.inclusion ▷ Δ[0] ≫ fst _ _) : SSet.{u}),
    quasicategory_coCartesianSections_point p _⟩

/-- The restriction of coCartesian sections to the simplex category. -/
noncomputable def restrictToTotalization : augmentedSections p ⟶ totalization p :=
  ObjectProperty.homMk (coCartesianSectionsRestrict p (fst _ _) AugDelta.inclusion)

/-- Evaluation at the augmentation of a coCartesian section over the augmented simplex
category. -/
noncomputable def evalPoint : augmentedSections p ⟶ augmentationCategory p :=
  ObjectProperty.homMk (Subcomplex.lift
    (coCartesianSectionsEval p (fst _ _) (nerveEquiv.symm AugDelta.point))
    (range_le_fibre p _ _ ((coCartesianSectionsEval_comp p _ _).trans (lift_fst _ _))))

/-- A map `θ` from the augmentation to the totalisation is *the comparison map* of the
augmented cosimplicial infinity-category given by `p` when, after evaluation of coCartesian
sections at `[-1]`, it is naturally equivalent to restriction to the simplex category.  For a
coCartesian fibration the evaluation is an equivalence, so this determines `θ` up to natural
equivalence.

See more: lurie-ha p.705
Convention: the canonical map to the limit is taken through the coCartesian sections over the augmented simplex category, whose evaluation at the initial object is an equivalence. -/
def IsTotalizationComparison (θ : augmentationCategory p ⟶ totalization p) : Prop :=
  AreNaturallyEquivalent (evalPoint p ≫ θ).hom (restrictToTotalization p).hom

end InfinityCat
