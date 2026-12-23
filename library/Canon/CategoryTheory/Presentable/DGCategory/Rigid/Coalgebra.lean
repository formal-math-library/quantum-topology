import Canon.AlgebraicTopology.SimplicialSet.TwistedArrow
import Canon.InfinityCat.LeftModules

/-!
# Coalgebras and comodules in a monoidal infinity-category

An algebra in a monoidal infinity-category `p : C ⟶ N(Δᵒᵖ)` is a section of `p`: a morphism
`f : a ⟶ b` of `Δᵒᵖ` gives a map from `f! A a`, the list of products of the entries of `A a`, to
`A b`.  For a coalgebra `K` the map goes the other way, from `K b` to `f! K a`.  Such data are a
functor on the twisted arrows of `Δᵒᵖ`: its value at `f` is `f! K a`, and precomposition with
`u : a' ⟶ a` gives `f! K a ⟶ f! u! K a'`.  This is a section of the dual of the fibration `p`, so all
laws up to all higher homotopies are part of it.

## Main definitions

* `ComplementaryLemmas.IsCoalgebraObject`: the coalgebras in a monoidal infinity-category.
* `ComplementaryLemmas.IsLeftComodule`: the left comodules in a left-tensored infinity-category.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace ComplementaryLemmas

/-- The part of an edge of twisted arrows between the sources: the edge from `f` to the composite of
`u`, `f` and `v` has the part `u`. -/
def sourcePart {S : SSet.{u}} (e : (edgewiseSubdivision.obj S) _⦋1⦌) : S _⦋1⦌ :=
  opObjEquiv ((twistedDiagonal S ≫ fst _ _).app _ e)

variable {C : SSet.{u}} (p : C ⟶ NDelta.{u} 1)

/-- A map `K` from the twisted arrows of `Δᵒᵖ` to `C` is a *coalgebra* in the monoidal
infinity-category `p : C ⟶ N(Δᵒᵖ)` if it lies over the targets of the arrows, and an edge whose part
between the sources is the inclusion of an interval goes to a coCartesian edge.

So the value at an arrow `f : a ⟶ b` is the list of tensor products that `f` forms from the list `K a`
of copies of one object.  The arrow `[2] ⟶ [1]` gives the comultiplication `K ⟶ K ⊗ K`, and `[0] ⟶ [1]`
gives the counit `K ⟶ 1`. -/
structure IsCoalgebraObject (K : edgewiseSubdivision.obj (NDelta.{u} 1) ⟶ C) : Prop where
  /-- The value at an arrow lies over its target. -/
  comp_proj : K ≫ p = twistedDiagonal _ ≫ snd _ _
  /-- Inclusions of intervals between the sources give coCartesian edges. -/
  isCoCartesianEdge (e) : NDelta.IsInertEdge (sourcePart e) → IsCoCartesianEdge p (K.app _ e)

/-- Let the infinity-category `M` be left tensored over the monoidal infinity-category `p`, by the map
`r : M ⟶ C`.  A map `N` from the twisted arrows of `Δᵒᵖ` to `M` is a *left comodule* in `M` if `N ≫ r`
is a coalgebra, and an edge whose part between the sources is the inclusion of an interval that keeps
the last vertex goes to a coCartesian edge.

The arrow `[1] ⟶ [0]` that forgets the last vertex gives the coaction `N ⟶ K ⊗ N` of the coalgebra
`K = N ≫ r`. -/
structure IsLeftComodule {M : SSet.{u}} (r : M ⟶ C)
    (N : edgewiseSubdivision.obj (NDelta.{u} 1) ⟶ M) : Prop where
  /-- The image in the monoidal infinity-category is a coalgebra. -/
  isCoalgebra : IsCoalgebraObject p (N ≫ r)
  /-- Inclusions of intervals that keep the last vertex give coCartesian edges. -/
  isCoCartesianEdge (e) : NDelta.IsLastVertexEdge (sourcePart e) →
    IsCoCartesianEdge (r ≫ p) (N.app _ e)

end ComplementaryLemmas
