import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.LinearFunctors
import Canon.InfinityCat.MonoidalTensor

/-!
# Adjoints of linear functors

Let `p : A ⟶ N(Δᵒᵖ)` be a monoidal infinity-category and `r : M ⟶ A`, `r' : N ⟶ A` two
infinity-categories tensored over it from the left.  An adjoint of the underlying functor of a
linear functor `F : M ⟶ N` comes with comparison maps of the actions, and we say when an
adjunction between `M` and `N` is one among linear functors.  The definitions are written for all
maps `p`, `r` and `r'`; they have this sense when `p` is monoidal and `r` and `r'` are tensored
over it.

## Main definitions

* `InfinityCat.IsActionSpan p r a m y π c`: the edges `π` and `c` exhibit `y` as `a ⊗ m`.
* `InfinityCat.IsRightAdjointComparison`: an edge is the map `a ⊗ G n ⟶ G (a ⊗ n)`.
* `InfinityCat.IsLeftAdjointComparison`: an edge is the map `L (a ⊗ n) ⟶ a ⊗ L n`.
* `InfinityCat.IsLinearAdjunction p r r' adj`: `adj` is an adjunction among linear functors.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

section

variable {A M N : SSet.{u}} (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) (r' : N ⟶ A)

/-- Two edges out of an object `x` over `[1]` of an infinity-category `r : M ⟶ A` tensored
over `p` *exhibit `y` as `a ⊗ m`* if `x` lies over the object `a` of `A`, the edge `π` to `m`
is coCartesian over the map `[0] → [1]` with value `1`, which keeps the marked last entry,
and the edge `c` to `y` is coCartesian over the map `[0] → [1]` with value `0`, which
lets `a` act on that entry.

See more: lurie-ha p.514 ; lurie-ha p.519
Convention: the action is read off from a coCartesian edge, so that no transport functor is chosen; `a ⊗ m` is then determined up to equivalence. -/
def IsActionSpan (a : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌)
    (m y : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌) {x : M _⦋0⦌} (π : Edge x m.1)
    (c : Edge x y.1) : Prop :=
  r.app _ x = a.1 ∧
    ((r ≫ p).app _ π.edge = (NDelta.edgeOf.{u} (SimplexCategory.δ (n := 0) 0)).edge ∧
      IsCoCartesianEdge (r ≫ p) π.edge) ∧
    ((r ≫ p).app _ c.edge = (NDelta.edgeOf.{u} (SimplexCategory.δ (n := 0) 1)).edge ∧
      IsCoCartesianEdge (r ≫ p) c.edge)

variable {p r r'} {F : M ⟶ N}

/-- Let `F` be linear and let `ε` be a transformation from `G ≫ F` to the identity of the
underlying infinity-category of `N`.  An edge `ψ` of that of `M` is a *comparison map from
`a ⊗ G n` to `G (a ⊗ n)`* if it corresponds under `ε` to the composite
`F (a ⊗ G n) ≃ a ⊗ F (G n) ⟶ a ⊗ n` of the linearity of `F` and the component of `ε` at `n`:
for action spans at `(a, G n)` in `M` and at `(a, n)` in `N`, the component induces an edge `v`
between their sources over the identity of `a` and hence an edge `θ` from `F (a ⊗ G n)` to
`a ⊗ n`, and `F ψ` followed by the component of `ε` at `a ⊗ n` is `θ`.

See more: lurie-ha p.1293
Convention: composites are witnessed by 2-simplices, and the comparison map is specified by its transpose, which determines it up to homotopy when `ε` is the counit of an adjunction. -/
def IsRightAdjointComparison (hF : IsLinearFunctor p r r' F)
    (G : (tensoredUnderlying p r' : SSet.{u}) ⟶ tensoredUnderlying p r)
    (ε : (tensoredUnderlying p r' : SSet.{u}) ⊗ Δ[1] ⟶ tensoredUnderlying p r')
    (a : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌)
    (n : (tensoredUnderlying p r' : SSet.{u}) _⦋0⦌)
    (ψ : (tensoredUnderlying p r : SSet.{u}) _⦋1⦌) : Prop :=
  ∃ (x : M _⦋0⦌) (x' : N _⦋0⦌) (y : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌)
    (z : (tensoredUnderlying p r' : SSet.{u}) _⦋0⦌)
    (π : Edge x (G.app _ n).1) (c : Edge x y.1) (π' : Edge x' n.1) (c' : Edge x' z.1)
    (v : Edge (F.app _ x) x') (εn : Edge (hF.underlying.app _ (G.app _ n)) n)
    (εz : Edge (hF.underlying.app _ (G.app _ z)) z) (θ : Edge (hF.underlying.app _ y) z)
    (e : Edge y (G.app _ z)) (d : Edge (F.app _ x) n.1) (d' : Edge (F.app _ x) z.1),
    e.edge = ψ ∧
      εn.edge = yonedaEquiv (lift (const n) (𝟙 Δ[1]) ≫ ε) ∧
      εz.edge = yonedaEquiv (lift (const z) (𝟙 Δ[1]) ≫ ε) ∧
      IsActionSpan p r a (G.app _ n) y π c ∧ IsActionSpan p r' a n z π' c' ∧
      r'.app _ v.edge = (Edge.id a.1).edge ∧
      Nonempty (Edge.CompStruct (π.map F) (εn.map (tensoredUnderlying p r').ι) d) ∧
      Nonempty (Edge.CompStruct v π' d) ∧
      Nonempty (Edge.CompStruct (c.map F) (θ.map (tensoredUnderlying p r').ι) d') ∧
      Nonempty (Edge.CompStruct v c' d') ∧
      Nonempty (Edge.CompStruct (e.map hF.underlying) εz θ)

/-- Let `F` be linear and let `η` be a transformation from the identity of the underlying
infinity-category of `N` to `L ≫ F`.  An edge `ψ` of that of `M` is a *comparison map from
`L (a ⊗ n)` to `a ⊗ L n`* if it corresponds under `η` to the composite
`a ⊗ n ⟶ a ⊗ F (L n) ≃ F (a ⊗ L n)` of the component of `η` at `n` and the linearity of `F`:
for action spans at `(a, n)` in `N` and at `(a, L n)` in `M`, the component induces an edge `v`
between their sources over the identity of `a` and hence an edge `θ` from `a ⊗ n` to
`F (a ⊗ L n)`, and the component of `η` at `a ⊗ n` followed by `F ψ` is `θ`.

See more: lurie-ha p.1293
Convention: composites are witnessed by 2-simplices, and the comparison map is specified by its transpose, which determines it up to homotopy when `η` is the unit of an adjunction; it is the dual of the source's map for a right adjoint. -/
def IsLeftAdjointComparison (hF : IsLinearFunctor p r r' F)
    (L : (tensoredUnderlying p r' : SSet.{u}) ⟶ tensoredUnderlying p r)
    (η : (tensoredUnderlying p r' : SSet.{u}) ⊗ Δ[1] ⟶ tensoredUnderlying p r')
    (a : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌)
    (n : (tensoredUnderlying p r' : SSet.{u}) _⦋0⦌)
    (ψ : (tensoredUnderlying p r : SSet.{u}) _⦋1⦌) : Prop :=
  ∃ (x : M _⦋0⦌) (x' : N _⦋0⦌) (y : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌)
    (z : (tensoredUnderlying p r' : SSet.{u}) _⦋0⦌)
    (π : Edge x (L.app _ n).1) (c : Edge x y.1) (π' : Edge x' n.1) (c' : Edge x' z.1)
    (v : Edge x' (F.app _ x)) (ηn : Edge n (hF.underlying.app _ (L.app _ n)))
    (ηz : Edge z (hF.underlying.app _ (L.app _ z))) (θ : Edge z (hF.underlying.app _ y))
    (e : Edge (L.app _ z) y) (d : Edge x' (hF.underlying.app _ (L.app _ n)).1)
    (d' : Edge x' (hF.underlying.app _ y).1),
    e.edge = ψ ∧
      ηn.edge = yonedaEquiv (lift (const n) (𝟙 Δ[1]) ≫ η) ∧
      ηz.edge = yonedaEquiv (lift (const z) (𝟙 Δ[1]) ≫ η) ∧
      IsActionSpan p r a (L.app _ n) y π c ∧ IsActionSpan p r' a n z π' c' ∧
      r'.app _ v.edge = (Edge.id a.1).edge ∧
      Nonempty (Edge.CompStruct π' (ηn.map (tensoredUnderlying p r').ι) d) ∧
      Nonempty (Edge.CompStruct v (π.map F) d) ∧
      Nonempty (Edge.CompStruct c' (θ.map (tensoredUnderlying p r').ι) d') ∧
      Nonempty (Edge.CompStruct v (c.map F) d') ∧
      Nonempty (Edge.CompStruct ηz (e.map hF.underlying) θ)

end

/-- Let `M` and `N` be infinity-categories with maps `r` and `r'` to the monoidal
infinity-category `p : A ⟶ N(Δᵒᵖ)`.  An adjunction between `F : M ⟶ N` and `G : N ⟶ M` is an
*adjunction of linear functors* if `F` and `G` are linear, the unit and the counit are
transformations over `A`, and both triangle equalities are witnessed over `A`.

See more: lurie-ha p.1293 ; lurie-ha p.1290 ; lurie-ha p.623
Convention: these are the adjunctions among tensored infinity-categories and linear functors, the 2-cells being edges of the infinity-categories of linear functors; so `G` is linear too, which an adjunction relative to `A` does not ask; lying over `A` is equality of maps, as for linear functors. -/
def IsLinearAdjunction {A : SSet.{u}} {M N : SSet.QCat.{u}} (p : A ⟶ NDelta.{u} 1)
    (r : M.obj ⟶ A) (r' : N.obj ⟶ A) {F : M ⟶ N} {G : N ⟶ M} (adj : Adjunction F G) : Prop :=
  IsLinearFunctor p r r' F.hom ∧ IsLinearFunctor p r' r G.hom ∧
    adj.unit ≫ r = fst M.obj Δ[1] ≫ r ∧ adj.counit ≫ r' = fst N.obj Δ[1] ≫ r' ∧
    (∃ σ : M.obj ⊗ Δ[2] ⟶ N.obj, σ ≫ r' = fst M.obj Δ[2] ≫ r ∧
      (M.obj ◁ stdSimplex.δ 2) ≫ σ = adj.unit ≫ F.hom ∧
        (M.obj ◁ stdSimplex.δ 0) ≫ σ = (F.hom ▷ Δ[1]) ≫ adj.counit ∧
        (M.obj ◁ stdSimplex.δ 1) ≫ σ = fst M.obj Δ[1] ≫ F.hom) ∧
    ∃ τ : N.obj ⊗ Δ[2] ⟶ M.obj, τ ≫ r = fst N.obj Δ[2] ≫ r' ∧
      (N.obj ◁ stdSimplex.δ 2) ≫ τ = (G.hom ▷ Δ[1]) ≫ adj.unit ∧
        (N.obj ◁ stdSimplex.δ 0) ≫ τ = adj.counit ≫ G.hom ∧
        (N.obj ◁ stdSimplex.δ 1) ≫ τ = fst N.obj Δ[1] ≫ G.hom

end InfinityCat
