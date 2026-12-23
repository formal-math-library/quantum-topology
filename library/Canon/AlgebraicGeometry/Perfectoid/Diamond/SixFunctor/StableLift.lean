import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.InfinityFoundations.SmallColimits
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Colimits of functors between derived categories

A derived category has few colimits. The colimit of a diagram of functors between derived
categories is taken in the stable ∞-categories of which they are the homotopy categories.

## Main definitions

* `ComplementaryLemmas.StableLift G`: a lift of the family of functors `G i : A ⥤ B` to stable
  ∞-categories.
* `ComplementaryLemmas.StableLift.colimit L H`: the colimit of the functors `G (H j)`, formed in the lift.
-/

noncomputable section

namespace ComplementaryLemmas

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

universe w u v u₁ v₁ u₂ v₂

variable {I : Type u} [Category.{v} I] {A : Type u₁} [Category.{v₁} A] {B : Type u₂}
  [Category.{v₂} B]

/-- A lift of the family of functors `G i : A ⥤ B` to stable ∞-categories: ∞-categories with
homotopy categories `A` and `B`, and a functor `source × I → target` that induces `G` on them. The
target has all small colimits.
For étale derived categories, the source takes the ∞-categories that refine them. For other `A` and
`B` a lift need not exist, and it is not determined by `G`: it is a datum.
See more: Fargues–Scholze, *Geometrization of the local Langlands correspondence*, §VI.7, p. 216. -/
structure StableLift (G : I ⥤ A ⥤ B) where
  /-- The stable ∞-category with homotopy category `A`. -/
  source : SSet.{max w u v}
  /-- The stable ∞-category with homotopy category `B`. -/
  target : SSet.{max w u v}
  isStable_source : IsStableCategory source
  isStable_target : IsStableCategory target
  hasSmallColimits : InfinityCat.HasSmallColimits.{0} target
  /-- `A` is the homotopy category of `source`. -/
  sourceEquiv : (hoFunctor.obj source : Type _) ≌ A
  /-- `B` is the homotopy category of `target`. -/
  targetEquiv : (hoFunctor.obj target : Type _) ≌ B
  /-- The functors `source → target`, functorial in `i ∈ I`. -/
  family : source ⊗ nerve (AsSmall.{max w u v} I) ⟶ target
  /-- On homotopy categories, `family` is `(X, i) ↦ G i X`. -/
  iso : (hoFunctor.map family).toFunctor ⋙ targetEquiv.functor ≅
    Functor.prod' ((hoFunctor.map (snd _ _)).toFunctor ⋙
      (nerveAdjunction.counit.app (Cat.of (AsSmall.{max w u v} I))).toFunctor ⋙ AsSmall.down)
      ((hoFunctor.map (fst _ _)).toFunctor ⋙ sourceEquiv.functor) ⋙ Functor.uncurry.obj G

/-- The nerve of a small category is small, in every universe. -/
theorem small_nerve_asSmall (J : Type) [SmallCategory J] (n : SimplexCategoryᵒᵖ) :
    Small.{0} ((nerve (AsSmall.{w} J)).obj n) := by
  let f (F : ComposableArrows (AsSmall.{w} J) n.unop.len) : ComposableArrows J n.unop.len :=
    F ⋙ AsSmall.down
  exact small_of_injective (f := f) fun _ _ e =>
    congrArg (fun F : ComposableArrows J n.unop.len => F ⋙ AsSmall.up) e

namespace StableLift

variable {G : I ⥤ A ⥤ B} (L : StableLift.{w} G) {J : Type} [SmallCategory J] (H : J ⥤ I)

/-- The diagram of the functors `G (H j)`, lifted to `source → target`. -/
def diagram : nerve (AsSmall.{max w u v} J) ⟶ (ihom L.source).obj L.target :=
  nerveMap (AsSmall.down ⋙ H ⋙ AsSmall.up) ≫ MonoidalClosed.curry L.family

/-- The lifted diagram has a colimit in the ∞-category of functors `source → target`. -/
theorem exists_isColimitCocone :
    ∃ (h : nerve (AsSmall.{max w u v} J) ⊗ Δ[1] ⟶ (ihom L.source).obj L.target)
      (F : ((ihom L.source).obj L.target) _⦋0⦌), ι₀ ≫ h = L.diagram H ∧
        InfinityCat.IsColimitCocone h F := by
  have := L.isStable_target.quasicategory
  obtain ⟨h, F, h₀, hF, -⟩ := InfinityCat.exists_isColimitCocone_evalAt (L.diagram H) fun k =>
    InfinityCat.hasColimitsOfShape_of_isCocomplete.{0} L.hasSmallColimits
      (small_nerve_asSmall J) _
  exact ⟨h, F, h₀, hF⟩

/-- The functor `A ⥤ B` that a functor `source → target` gives on homotopy categories. -/
def functor (F : ((ihom L.source).obj L.target) _⦋0⦌) : A ⥤ B :=
  L.sourceEquiv.inverse ⋙ (hoFunctor.map (homOfVertex F)).toFunctor ⋙ L.targetEquiv.functor

/-- The colimit of the functors `G (H j) : A ⥤ B` over the small category `J`: the functor that a
colimit of the lifted diagram gives on homotopy categories. Up to isomorphism it does not depend on
the choice of this colimit (`nonempty_colimit_iso` in the tests). -/
def colimit : A ⥤ B :=
  L.functor (L.exists_isColimitCocone H).choose_spec.choose

end StableLift

end ComplementaryLemmas
