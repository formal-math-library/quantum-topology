import Canon.InfinityCat.StableRelativeTensor
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors

/-!
# Relative tensor products of small stable infinity-categories

The small stable idempotent complete infinity-categories and the exact functors between them form
an infinity-category `st`.  For an algebra `A` in it the tensor product over `A` of a right module
`M` and a left module `N` is universal for the balanced functors out of `M × N` that are exact in
each variable.  Over the perfect complexes on `Spec k` this is the tensor product of `k`-linear
infinity-categories.

## Main definitions

* `FurtherTheorems.PerfectStacks.IsSmallStable T`: `T` is an object of `st`.
* `FurtherTheorems.PerfectStacks.IsSmallStableTensor p r l P`: the balanced functor `P` exhibits its
  target as the relative tensor product in `st`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits InfinityCat

namespace FurtherTheorems.PerfectStacks

/-- An infinity-category is an object of `st` if it is stable, idempotent complete and small.

See more: ben-zvi-francis-nadler-integral-transforms p.29
Convention: small means equivalent to a simplicial set with w-small sets of simplices; idempotent complete means that every coherent idempotent has a colimit. -/
def IsSmallStable (T : SSet.{u}) : Prop :=
  SSet.IsStableCategory T ∧ SSet.IsIdempotentComplete T ∧
    ∃ (S : SSet.{u}) (_ : ∀ n, Small.{w} (S.obj n)) (F : S ⟶ T), InfinityCat.IsEquivalence F

variable {A M N : SSet.{u}} (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) (l : N ⟶ A)

/-- A functor `G` from the two-sided bar construction `M ×_A N` to `E` is *balanced and exact in
each variable* if it carries the edges that are coCartesian over `N(Δᵒᵖ)` to invertible edges and
its restriction to the fibre over `[0]` is naturally equivalent to a functor of the two underlying
infinity-categories `M × N ⟶ E` that preserves finite colimits in each variable. -/
def IsBalancedExact {E : SSet.{u}} (G : pullback r l ⟶ E) : Prop :=
  (∀ e : (pullback r l) _⦋1⦌, IsCoCartesianEdge (barToBase p r l) e →
      IsInvertibleEdge (Edge.mk' (G.app _ e))) ∧
    ∃ H : (tensoredUnderlying p r : SSet.{u}) ⊗ (tensoredUnderlying p l : SSet.{u}) ⟶ E,
      (∀ y, SSet.IsRightExact (lift (𝟙 _) (SSet.const y) ≫ H)) ∧
        (∀ x, SSet.IsRightExact (lift (SSet.const x) (𝟙 _) ≫ H)) ∧
          AreNaturallyEquivalent
            ((fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ G) (barEnds p r l ≫ H)

/-- The infinity-category of the balanced functors from `M × N` to `E` that are exact in each
variable: the full subcategory of the maps out of the bar construction on them. -/
noncomputable def balancedExactFunctors (E : SSet.{u}) : ((ihom (pullback r l)).obj E).Subcomplex :=
  InfinityCat.fullSubcomplex _
    {x | IsBalancedExact p r l ((homVertexEquiv (pullback r l) E).symm x)}

/-- A functor `P` from the bar construction `M ×_A N` to `T` *exhibits `T` as the tensor product of
`M` and `N` over `A` in `st`* if `M`, `N` and `T` are objects of `st`, `P` is balanced and exact in
each variable, and for every object `E` of `st` precomposition with `P` restricts to an equivalence
from the infinity-category of exact functors `T ⟶ E` to that of the balanced functors from `M × N`
to `E` that are exact in each variable.

See more: ben-zvi-francis-nadler-integral-transforms p.29 ; ben-zvi-francis-nadler-integral-transforms p.4 ; lurie-ha p.734
Convention: over an algebra `A`, the point giving the source's absolute tensor product and the perfect complexes on Spec k the k-linear one; by its universal property, exactness being asked over `[0]`; `p`, `r`, `l` may be any maps, a default outside algebras and modules; small means w-small. -/
def IsSmallStableTensor {T : SSet.{u}} (P : pullback r l ⟶ T) : Prop :=
  (IsSmallStable.{w} (tensoredUnderlying p r : SSet.{u}) ∧
      IsSmallStable.{w} (tensoredUnderlying p l : SSet.{u}) ∧ IsSmallStable.{w} T) ∧
    IsBalancedExact p r l P ∧
    ∀ E : SSet.{u}, IsSmallStable.{w} E →
      ∃ R : (SSet.rightExactFunctors T E : SSet.{u}) ⟶ balancedExactFunctors p r l E,
        R ≫ (balancedExactFunctors p r l E).ι =
            (SSet.rightExactFunctors T E).ι ≫ (MonoidalClosed.pre P).app E ∧
          InfinityCat.IsEquivalence R

end FurtherTheorems.PerfectStacks
