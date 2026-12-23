import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.MonoidalTensor
import Canon.InfinityCat.OperadFibration
import Canon.InfinityCat.StableRelativeTensor

/-!
# Left-tensored infinity-categories

An infinity-category left-tensored over a monoidal infinity-category `p : A ⟶ N(Δᵒᵖ)` is given
by a map `r : M ⟶ A`; the fibre of `r ≫ p` over `[n]` is equivalent to the product of that of
`p` and of the underlying infinity-category, the fibre over `[0]`, by forgetting the marked
last entry and by keeping it alone.  The action is read off from the edge `[0] → [1]`, `0 ↦ 0`.

## Main definitions

* `InfinityCat.IsLeftTensored p r`: `r` exhibits its underlying infinity-category as left
  tensored over `p`.
* `InfinityCat.IsActionFunctor p r T`: the functor `T` of two variables is the action.
* `InfinityCat.IsTensoringBy p r a G`: the functor `G` is tensoring with the algebra `a`.
* `InfinityCat.IsPresentablyLeftTensored p r`: the underlying infinity-category is presentable
  and the action preserves small colimits in each variable.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- The edge of `N(Δᵒᵖ)` from `[n]` to `[0]` given by the inclusion of the last vertex. -/
def NDelta.lastVertexEdge (n : ℕ) :
    Edge (NDelta.pt.{u} fun _ : Fin 1 => ⦋n⦌) (NDelta.pt fun _ : Fin 1 => ⦋0⦌) :=
  NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))

variable {A M : SSet.{u}}

/-- A map `r : M ⟶ A` to a monoidal infinity-category `p : A ⟶ N(Δᵒᵖ)` *exhibits the fibre
over `[0]` as left tensored over `A`* if it is an isofibration, `r ≫ p` is a coCartesian
fibration whose coCartesian edges `r` carries to coCartesian edges, and, for every `n`, the
pair of `r` and of a functor associated to the inclusion of the last vertex is an equivalence
from the fibre over `[n]` to the product of the fibre of `p` over `[n]` and the fibre over
`[0]`. These maps are the coCartesian fibrations over `N(Δᵒᵖ) × Δ¹` with Segal's conditions, read by
transport along `Δ¹`: `InfinityCat.isLeftTensored_iff_exists_coCartesianFibration`. They are the
maps that the left action objects of the source classify:
`Supplements.LeftActions.isLeftTensored_iff_functor`. Up to equivalence they are the maps that
come from the fibrations over `LM^⊗` by which the source defines left-tensored infinity-categories:
`InfinityCat.LMLinear.isLeftTensored_iff_exists_isPresentedBy`.

See more: lurie-ha p.516 ; lurie-ha p.518 ; lurie-ha p.519
Convention: the model of left actions over `N(Δᵒᵖ)`: the map to `A` stands for the coCartesian fibration over `N(Δᵒᵖ) × Δ¹`, from which the source recovers it; being a categorical fibration is asked as an isofibration of quasicategories. -/
structure IsLeftTensored (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) : Prop where
  /-- The base is a monoidal infinity-category. -/
  isDeltaMonoidal : IsDeltaMonoidal 1 p
  /-- The map to the monoidal infinity-category is an isofibration. -/
  isIsofibration : IsIsofibration r
  /-- The composite to `N(Δᵒᵖ)` is a coCartesian fibration. -/
  isCoCartesianFibration : IsCoCartesianFibration (r ≫ p)
  /-- The map to the monoidal infinity-category preserves coCartesian edges. -/
  isCoCartesianEdge_map :
    ∀ e : M _⦋1⦌, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e)
  /-- The Segal condition: over `[n]`, a family and its marked last entry. -/
  segal : ∀ n : ℕ, ∃ F : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶
      tensoredUnderlying p r,
    IsAssociatedFunctor (r ≫ p) (NDelta.lastVertexEdge n) F ∧
      IsEquivalence (lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) F)

/-- A functor `T` of the underlying infinity-category of `p : A ⟶ N(Δᵒᵖ)` and that of
`r : M ⟶ A` is an *action functor* of `r` if, on the fibre over `[1]`, the pair of `r` and a
functor associated to `0 ↦ 1`, followed by `T`, is naturally equivalent to a functor associated
to `0 ↦ 0`. A left-tensored infinity-category has an action functor, and the action functors are
exactly the functors naturally equivalent to it:
`InfinityCat.IsLeftTensored.exists_isActionFunctor_iff`.

See more: lurie-ha p.514 ; lurie-ha p.519
Convention: the action is determined up to natural equivalence, so it is a condition on a functor; `p` and `r` may be any maps. -/
def IsActionFunctor (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A)
    (T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p r : SSet.{u}) ⟶
      (tensoredUnderlying p r : SSet.{u})) : Prop :=
  ∃ F D : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶ tensoredUnderlying p r,
    IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))) F ∧
      IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))) D ∧
        AreNaturallyEquivalent D (lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F ≫ T)

/-- A functor `G` of the underlying infinity-category of `r : M ⟶ A` to itself is *tensoring
with the algebra `a`*, `m ↦ a ⊗ m`, if it is naturally equivalent to an action functor with the
first variable fixed at the underlying object of `a`.

See more: lurie-ha p.519 ; lurie-ha p.528
Convention: the functor is determined up to natural equivalence, so it is given as a condition; it is the functor `A ⊗ •` of p.528 and p.531, which is the transport functor of p.519 for the algebra's edge over `[0] ⟶ [1]`, `0 ↦ 0`. -/
def IsTensoringBy (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A)
    (a : (algebraObjects p) _⦋0⦌)
    (G : (tensoredUnderlying p r : SSet.{u}) ⟶ tensoredUnderlying p r) : Prop :=
  ∃ T, IsActionFunctor p r T ∧
    AreNaturallyEquivalent
      (lift (SSet.const ((algebraForget p).app _ a)) (𝟙 (tensoredUnderlying p r : SSet.{u})) ≫ T) G

/-- A left-tensored infinity-category `r : M ⟶ A` over `p : A ⟶ N(Δᵒᵖ)` is *presentably left
tensored* if its underlying infinity-category is presentable and its action preserves small
colimits separately in each variable.  If `p` is given by the modules over a ring spectrum and the
underlying infinity-category is stable too, this is the linear infinity-category of Lurie, *Elliptic
cohomology I*, Notation 4.3.1.

See more: lurie-ec1 p.61 ; lurie-ha p.529 ; lurie-ha p.728 ; gepner-haugseng-enriched p.44
Convention: a left module in presentable infinity-categories: colimits are preserved in each variable (p.728), which is more than by each `C ⊗ •` alone (p.529); what p.728 asks of `p` alone is not asked, which generalises; small means `w`-small; every action functor is asked, these being naturally equivalent; `p` is any monoidal infinity-category, the modules over a ring spectrum being the case of Elliptic cohomology I. -/
def IsPresentablyLeftTensored (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) : Prop :=
  IsLeftTensored p r ∧
    (∃ _ : Quasicategory (tensoredUnderlying p r : SSet.{u}),
      IsPresentable.{w} (tensoredUnderlying p r : SSet.{u})) ∧
    ∀ T, IsActionFunctor p r T → PreservesColimitsInEachVariable.{w} T

end InfinityCat
