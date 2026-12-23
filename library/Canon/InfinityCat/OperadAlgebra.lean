import Canon.InfinityCat.LaxSymmetricMonoidalFunctor

/-!
# Algebras over an ∞-operad in an ∞-operad

For ∞-operads `p : O ⟶ N(Fin_*)` and `q : P ⟶ N(Fin_*)`, the ∞-category of `O`-algebras in `P`
is the full subcategory of the ∞-category of functors from `O` to `P` over `N(Fin_*)` spanned by
the maps of ∞-operads: the functors that send inert edges to inert edges.

## Main definitions

* `InfinityCat.IsInertEdgeOver`: an edge is inert for a map to `N(Fin_*)`.
* `InfinityCat.IsOperadMap`: a map is a map of ∞-operads.
* `InfinityCat.operadAlgebras`: the simplicial set of `O`-algebras in `P`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory

namespace InfinityCat

variable {O P : SSet.{u}}

/-- An edge `e` of `O` is *inert* for a map `p : O ⟶ N(Fin_*)` if its image under `p` is an
inert edge, given by a pointed map under which each point of the target other than the base
point has exactly one preimage, and `e` is `p`-coCartesian. -/
def IsInertEdgeOver (p : O ⟶ NFin.{u}) (e : O _⦋1⦌) : Prop :=
  NFin.IsInertEdge (p.app _ e) ∧ IsCoCartesianEdge p e

/-- A map `F : O ⟶ P` is a *map of ∞-operads* from `p : O ⟶ N(Fin_*)` to `q : P ⟶ N(Fin_*)` if
`F` followed by `q` is `p` and `F` sends every inert edge for `p` to an inert edge for `q`. -/
def IsOperadMap (p : O ⟶ NFin.{u}) (q : P ⟶ NFin.{u}) (F : O ⟶ P) : Prop :=
  F ≫ q = p ∧ ∀ e : O _⦋1⦌, IsInertEdgeOver p e → IsInertEdgeOver q (F.app _ e)

/-- The simplicial set of *`O`-algebras in `P`*, for ∞-operads `p : O ⟶ N(Fin_*)` and
`q : P ⟶ N(Fin_*)`: the full simplicial subset of the functors from `O` to `P` over `N(Fin_*)`
spanned by the maps of ∞-operads. Inside the simplicial set of maps from `O` to `P`, it consists
of the simplices that lie in the fibre over the vertex `p` of the map to the simplicial set of
maps from `O` to `N(Fin_*)` given by composition with `q`, and all of whose vertices are maps of
∞-operads from `p` to `q`; its vertices are the `O`-algebras in `P`. The simplicial set is
defined for all maps `p` and `q` to `N(Fin_*)`, ∞-operads or not.

See more: ayala-francis-tanaka-stratified p.11
See more: lurie-ha p.180
See more: ayala-francis-tanaka-stratified p.11 -/
noncomputable def operadAlgebras (p : O ⟶ NFin.{u}) (q : P ⟶ NFin.{u}) :
    ((ihom O).obj P).Subcomplex :=
  fibre ((ihom O).map q) (homVertexEquiv O NFin.{u} p) ⊓
    fullSubcomplex ((ihom O).obj P) {x | IsOperadMap p q ((homVertexEquiv O P).symm x)}

end InfinityCat
