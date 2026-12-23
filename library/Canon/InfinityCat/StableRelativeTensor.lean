import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.InfinityCat.CocontinuousFunctors
import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.PresentableCategory
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Relative tensor products of presentable stable infinity-categories

For a monoidal infinity-category `p : A ⟶ N(Δᵒᵖ)`, an infinity-category `r : M ⟶ A` tensored
over it from the right and `l : N ⟶ A` from the left, the fibre product `M ×_A N` lies over
`N(Δᵒᵖ)`, with fibre `M × A^n × N` over `[n]`: it is the two-sided bar construction.  A functor
out of it is balanced if it inverts the coCartesian edges and preserves colimits separately in
each variable, and the relative tensor product is universal for such functors.

## Main definitions

* `InfinityCat.IsBalancedCocontinuous`: balanced functors out of the bar construction.
* `InfinityCat.balancedFunctors`: their infinity-category.
* `InfinityCat.IsStableRelativeTensor`: a balanced functor exhibits its target as the relative
  tensor product among presentable stable infinity-categories.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

/-- A functor of two variables preserves small colimits in each of them when the other is
fixed. -/
def PreservesColimitsInEachVariable {X Y Z : SSet.{u}} (G : X ⊗ Y ⟶ Z) : Prop :=
  (∀ y : Y _⦋0⦌, SSet.PreservesSmallColimits.{w} (lift (𝟙 X) (SSet.const y) ≫ G)) ∧
    ∀ x : X _⦋0⦌, SSet.PreservesSmallColimits.{w} (lift (SSet.const x) (𝟙 Y) ≫ G)

variable {A M N : SSet.{u}} (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) (l : N ⟶ A)

/-- The map of the two-sided bar construction `M ×_A N` to `N(Δᵒᵖ)`. -/
noncomputable def barToBase : pullback r l ⟶ NDelta.{u} 1 :=
  pullback.fst r l ≫ r ≫ p

/-- The projections of the fibre of the bar construction over `[0]` to the two underlying
infinity-categories. -/
noncomputable def barEnds : (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶
    (tensoredUnderlying p r : SSet.{u}) ⊗ (tensoredUnderlying p l : SSet.{u}) :=
  CartesianMonoidalCategory.lift (fibreMap (pullback.fst r l) rfl _)
    (fibreMap (pullback.snd r l)
      (by rw [barToBase, ← Category.assoc, ← Category.assoc, pullback.condition]) _)

/-- A functor `G` from the two-sided bar construction `M ×_A N` to `E` is *balanced and
cocontinuous in each variable* if it carries the edges that are coCartesian over `N(Δᵒᵖ)` to
invertible edges and its restriction to the fibre over `[0]` is naturally equivalent to a
functor of the two underlying infinity-categories `M × N ⟶ E` that preserves small colimits
separately in each variable.

See more: lurie-ha p.734
Convention: preservation of colimits is asked over `[0]`; over `[n]`, where the source asks it as well, it follows by the first condition when the actions preserve colimits in each variable, as the source assumes. -/
def IsBalancedCocontinuous {E : SSet.{u}} (G : pullback r l ⟶ E) : Prop :=
  (∀ e : (pullback r l) _⦋1⦌, IsCoCartesianEdge (barToBase p r l) e →
      IsInvertibleEdge (Edge.mk' (G.app _ e))) ∧
    ∃ H : (tensoredUnderlying p r : SSet.{u}) ⊗ (tensoredUnderlying p l : SSet.{u}) ⟶ E,
      PreservesColimitsInEachVariable.{w} H ∧
        AreNaturallyEquivalent
          ((fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ G) (barEnds p r l ≫ H)

/-- The infinity-category of balanced functors from `M × N` to `E` that preserve small colimits
in each variable: the full subcategory of the maps out of the bar construction on them.

See more: lurie-ha p.734 -/
noncomputable def balancedFunctors (E : SSet.{u}) : ((ihom (pullback r l)).obj E).Subcomplex :=
  fullSubcomplex _
    {x | IsBalancedCocontinuous.{w} p r l ((homVertexEquiv (pullback r l) E).symm x)}

/-- A functor `P` from the bar construction `M ×_A N` to `T` *exhibits `T` as the tensor
product of `M` and `N` over `A` in presentable stable infinity-categories* if `T` is presentable
and stable, `P` is balanced and preserves colimits in each variable, and for every presentable
stable `E`, precomposition with `P` restricts to an equivalence from the infinity-category of
colimit-preserving functors `T ⟶ E` to that of balanced functors on `M × N` preserving colimits
in each variable.

See more: lurie-ha p.733 ; lurie-ha p.734 ; ben-zvi-francis-nadler-integral-transforms p.31
Convention: among presentable stable infinity-categories; `p`, `r`, `l` may be any maps (monoidal, tensored, cocontinuous in the source), a default outside it; the tensor product is given by its universal property, as in the source's Lemma 4.8.4.3, the test categories being the presentable stable ones in the universe of `M` and `N`; small means `w`-small. -/
def IsStableRelativeTensor {T : SSet.{u}} (P : pullback r l ⟶ T) : Prop :=
  (∃ _ : T.Quasicategory, IsPresentable.{w} T) ∧ SSet.IsStableCategory T ∧
    IsBalancedCocontinuous.{w} p r l P ∧
    ∀ (E : SSet.{u}) (_ : E.Quasicategory), IsPresentable.{w} E → SSet.IsStableCategory E →
      ∃ R : (cocontinuousFunctors.{w} T E : SSet.{u}) ⟶ balancedFunctors.{w} p r l E,
        R ≫ (balancedFunctors.{w} p r l E).ι =
            (cocontinuousFunctors.{w} T E).ι ≫ (MonoidalClosed.pre P).app E ∧
          IsEquivalence R

end InfinityCat
