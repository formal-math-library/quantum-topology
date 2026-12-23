/-
Left module objects over algebras in monoidal infinity-categories.
-/
import Canon.AlgebraicTopology.Quasicategory.MappingSpace
import Canon.InfinityCat.DeltaAlgebra
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianTransport

/-!
# Left module objects in a monoidal infinity-category

A monoidal infinity-category is a coCartesian fibration `p : C ⟶ N(Δᵒᵖ)` with Segal's
condition, and it is tensored over itself from the left.  The infinity-category of this action
has as objects over `[n]` the `p`-coCartesian edges of `C` over the morphism `[n] → [n + 1]`
that leaves out a marked last vertex: the source of such an edge is a family
`(X₁, …, Xₙ, M)` over `[n + 1]`, and its target is the family `(X₁, …, Xₙ)` over `[n]`.  A left
module over an algebra `A` is a section of this infinity-category over `N(Δᵒᵖ)` that has `A` as
its family of targets and sends the inclusions of intervals that keep the last vertex to
coCartesian edges.

## Main definitions

* `InfinityCat.selfTensored p`: the infinity-category `LC^⊗` of the action of `C` on itself,
  with `selfTensored.toOperad p` to `C^⊗`, `selfTensored.toBase p` to the base, and
  `selfTensored.source p` to the family with the marked entry.
* `InfinityCat.IsLeftModuleObject p A M`: the section `M` is a left module object over `A`.
* `InfinityCat.leftModuleUnderlying M`: the underlying object of a left module.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace DeltaN

/-- The functor of `Δ¹` that sends `[n]` to `[n + 1]`, the interval with a further last vertex,
which every morphism fixes. -/
def addMarked : DeltaN.{u} 1 ⥤ DeltaN.{u} 1 where
  obj X := of fun k => SimplexCategory.addTop.obj (X.shape k)
  map f := fun k => SimplexCategory.addTop.map (f k)
  map_id X := funext fun k => SimplexCategory.addTop.map_id (X.shape k)
  map_comp f g := funext fun k => SimplexCategory.addTop.map_comp (f k) (g k)

/-- The inclusion of `[n]` into `[n + 1]` that leaves out the further last vertex, natural in
`[n]`. -/
def skipMarked : 𝟭 (DeltaN.{u} 1) ⟶ addMarked where
  app X := fun k => SimplexCategory.δ (Fin.last ((X.shape k).len + 1))
  naturality X Y f := funext fun k => by
    ext i : 3
    change (Fin.last ((Y.shape k).len + 1)).succAbove ((f k).toOrderHom i) =
      (SimplexCategory.addTop.map (f k)).toOrderHom
        ((Fin.last ((X.shape k).len + 1)).succAbove i)
    rw [Fin.succAbove_last, Fin.succAbove_last, SimplexCategory.addTop_map_apply_castSucc]

end DeltaN

namespace NDelta

/-- The map that sends a vertex `[n]` of `N(Δᵒᵖ)` to the edge from `[n + 1]` to `[n]` that
forgets the marked last vertex, with values in the simplicial set of edges. -/
noncomputable def markedArrow : NDelta.{u} 1 ⟶ (ihom (Δ[1] : SSet.{u})).obj (NDelta.{u} 1) :=
  MonoidalClosed.curry
    (lift (snd _ _) (fst _ _) ≫
      nerveHomotopy (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.op ⟶ 𝟭 _))

/-- The map of `N(Δᵒᵖ)` to itself that adds a marked last vertex. -/
def addMarked : NDelta.{u} 1 ⟶ NDelta.{u} 1 :=
  nerveMap DeltaN.addMarked.{u}.op

/-- An edge of `N(Δᵒᵖ)` is a *last vertex inclusion* if it is given by the inclusion `α` of an
interval `[m]` in `[n]` with `α m = n`. -/
def IsLastVertexEdge (e : (NDelta.{u} 1) _⦋1⦌) : Prop :=
  IsInertEdge e ∧
    ((ComposableArrows.hom e).unop 0).toOrderHom (Fin.last _) = Fin.last _

end NDelta

/-- Evaluation of the edges of a simplicial set at the vertex `i` of `Δ[1]`. -/
noncomputable def arrowEnd (X : SSet.{u}) (i : Fin 2) : (ihom (Δ[1] : SSet.{u})).obj X ⟶ X :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (ihom.ev _).app X

variable {C : SSet.{u}} (p : C ⟶ NDelta.{u} 1)

/-- The infinity-category `LC^⊗` of the action of a monoidal infinity-category `p : C ⟶ N(Δᵒᵖ)`
on itself from the left: the simplices of the simplicial set of edges of `C` whose vertices are
`p`-coCartesian edges and whose image in the edges of `N(Δᵒᵖ)` is the forgetting of the marked
last vertex of their image at the target.  So an object over `[n]` is a coCartesian edge from a
family of `n + 1` objects over `[n + 1]` to a family over `[n]`, the family with the last, marked
entry left out.  This presentation of the fibres `C^{×n} × C` chooses no transport functors. -/
noncomputable def selfTensored : ((ihom (Δ[1] : SSet.{u})).obj C).Subcomplex :=
  coCartesianArrows p ⊓
    { obj := fun Δ => {h | ((ihom (Δ[1] : SSet.{u})).map p).app Δ h =
        (arrowEnd C 1 ≫ p ≫ NDelta.markedArrow).app Δ h}
      map := fun {U V} f h hh => by
        change ((ihom (Δ[1] : SSet.{u})).map p).app V _ = _
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
        exact congrArg _ hh }

namespace selfTensored

/-- The map `q : LC^⊗ ⟶ C^⊗` that forgets the marked entry. -/
noncomputable def toOperad : (selfTensored p : SSet.{u}) ⟶ C :=
  (selfTensored p).ι ≫ arrowEnd C 1

/-- The map from `LC^⊗` to `C^⊗` that sends an object over `[n]` to its family over `[n + 1]`,
the marked entry last. -/
noncomputable def source : (selfTensored p : SSet.{u}) ⟶ C :=
  (selfTensored p).ι ≫ arrowEnd C 0

/-- The map from `LC^⊗` to `N(Δᵒᵖ)`. -/
noncomputable def toBase : (selfTensored p : SSet.{u}) ⟶ NDelta.{u} 1 :=
  toOperad p ≫ p

end selfTensored

/-- A map `M : N(Δᵒᵖ) ⟶ LC^⊗` is a *left module object* over `A : N(Δᵒᵖ) ⟶ C^⊗` in the monoidal
infinity-category `p : C ⟶ N(Δᵒᵖ)` if `A` is an algebra, `M` followed by the forgetting of the
marked entry is `A`, so that `M` is a section over `N(Δᵒᵖ)`, and `M` sends every morphism given
by an inclusion `α` of an interval `[m]` in `[n]` with `α m = n` to an edge that is coCartesian
over `N(Δᵒᵖ)`.  The value at the morphism `[0] → [1]`, `0 ↦ 0`, is then the action
`A ⊗ M → M`, and the higher simplices are its unit and associativity coherences.

See more: ben-zvi-francis-nadler-integral-transforms p.12
Convention: algebras are the `Δ¹`-algebras of the base itself; inclusions of intervals in `Δ` are morphisms of the opposite category from the larger to the smaller one; a pair in `C^{×n} × C` is recorded by the coCartesian edge from a family over `[n + 1]` that leaves out its last, marked entry. -/
structure IsLeftModuleObject [IsDeltaMonoidal 1 p] (A : NDelta.{u} 1 ⟶ C)
    (M : NDelta.{u} 1 ⟶ (selfTensored p : SSet.{u})) : Prop where
  /-- The map `A` is an algebra object. -/
  isAlgebra : IsDeltaAlg (𝟙 (NDelta.{u} 1)) p A
  /-- The module lies over the algebra. -/
  comp_toOperad : M ≫ selfTensored.toOperad p = A
  /-- The inclusions of intervals that keep the last vertex go to coCartesian edges. -/
  isCoCartesianEdge : ∀ e, NDelta.IsLastVertexEdge e →
    IsCoCartesianEdge (selfTensored.toBase p) (M.app _ e)

/-- The underlying object of a left module `M`: the marked entry of its value at `[0]`, an
object of `C^⊗` over `[1]`. -/
noncomputable def leftModuleUnderlying (M : NDelta.{u} 1 ⟶ (selfTensored p : SSet.{u})) :
    C _⦋0⦌ :=
  (selfTensored.source p).app _ (M.app _ (NDelta.pt fun _ => ⦋0⦌))

end InfinityCat
