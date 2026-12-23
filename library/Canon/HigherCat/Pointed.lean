import Canon.HigherCat.Cell
import Canon.HigherCat.CoherentNat
import Canon.HigherCat.HomotopyFiberProduct

/-!
# Pointed mapping spaces and spaces of k-endomorphisms

A pointed higher category is one with a chosen object, and a pointed functor is a functor that
carries the chosen object of the source to that of the target. This file presents the space of
pointed functors between `N`-uple simplicial spaces, in the slightly more general form where the
base of the source is any map `j : A₀ ⟶ A`: the homotopy fibre, over the constant map at an
object `x` of the target `C`, of the restriction map from the space of homotopy coherent natural
transformations out of `A` to that out of `A₀`.

The space of `k`-endomorphisms of an object `x` is the instance where `j` is the inclusion of the
boundary of the `k`-cell into the `k`-cell.

## Main definitions

* `HigherCat.NUpleSimplicialSpace.constAt A x`: the constant map from `A` at an object `x`.
* `HigherCat.pointedMapSpace j C x`: the space of maps from `A` to `C` that are constant at `x`
  on `A₀`, for `j : A₀ ⟶ A`, with its projection `HigherCat.pointedMapSpace.forget` to the space
  of all maps.
* `HigherCat.kEnd k C x`: the space of `k`-endomorphisms of the object `x` of `C`, with its
  map `HigherCat.kEnd.toCell` to the space of `k`-morphisms.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {N : ℕ}

/-- The constant map from an `N`-uple simplicial space `A` to `C` at an object `x` of `C`: at
every multi-index `m` it is the constant map at the degenerate image of `x` in the level `m`
of `C`. -/
def NUpleSimplicialSpace.constAt (A : NUpleSimplicialSpace.{u} N)
    {C : NUpleSimplicialSpace.{u} N} (x : C.Obj) : A ⟶ C where
  app m := SSet.const ((C.map (toZero m.unop).op).app (op ⦋0⦌) x)
  naturality m m' f := by
    have h : toZero m'.unop = f.unop ≫ toZero m.unop := funext fun _ => Subsingleton.elim _ _
    rw [SSet.const_comp, h, op_comp, Functor.map_comp]
    rfl

/-- A map followed by the constant map at `x` is the constant map at `x`. -/
theorem NUpleSimplicialSpace.comp_constAt {A B : NUpleSimplicialSpace.{u} N} (f : A ⟶ B)
    {C : NUpleSimplicialSpace.{u} N} (x : C.Obj) : f ≫ B.constAt x = A.constAt x := by
  ext m : 2
  exact SSet.comp_const _ _

/-- The space of maps from `A` to `C` that are constant at the object `x` of `C` on `A₀`, for a
map `j : A₀ ⟶ A` of `N`-uple simplicial spaces: the homotopy fibre of the restriction map
`coherentNat A C ⟶ coherentNat A₀ C` along `j`, between spaces of homotopy coherent natural
transformations, over the vertex of the constant map at `x`. A vertex is a homotopy coherent
natural transformation from `A` to `C` together with a path, in the space of such
transformations from `A₀` to `C`, from its restriction along `j` to the constant map at `x`.

When `A₀` is a point, or has weakly contractible levels, this is the space of pointed functors from
`A`, pointed by `j`, to `C`, pointed by `x`: the functors together with a path in the space of
objects from their value at the base object to `x`
(`HigherCat.pointedMapSpace.exists_isWeakEquivalence_hoFiber_evalAt`).

See more: ayala-francis-cobordism-hypothesis p.22
See more: ayala-francis-cobordism-hypothesis p.23
Convention: the base of the source is any map into it, not only the inclusion of a point; functors are homotopy coherent natural transformations and the fibre is the homotopy fibre in the path-space model, with the intended homotopy type when the levels of the target are Kan complexes. -/
noncomputable abbrev pointedMapSpace {A₀ A : NUpleSimplicialSpace.{u} N} (j : A₀ ⟶ A)
    (C : NUpleSimplicialSpace.{u} N) (x : C.Obj) : SSet.{u} :=
  hoPullback (coherentNat.precomp j C)
    (SSet.const (coherentNat.ofNatTrans (A₀.constAt x)) : Δ[0] ⟶ coherentNat A₀ C)

/-- The underlying homotopy coherent natural transformation of a pointed map: the projection
from the space of maps from `A` to `C` that are constant at `x` on `A₀` to the space of all
maps from `A` to `C`. -/
noncomputable def pointedMapSpace.forget {A₀ A : NUpleSimplicialSpace.{u} N} (j : A₀ ⟶ A)
    (C : NUpleSimplicialSpace.{u} N) (x : C.Obj) : pointedMapSpace j C x ⟶ coherentNat A C :=
  hoPullback.fst _ _

/-- The space of `k`-endomorphisms of an object `x` of an `N`-uple simplicial space `C`: the
homotopy fibre of the restriction map from the space of maps out of the `k`-cell to the space of
maps out of its boundary, over the constant map at `x`. For an `N`-fold Segal space `C` with Kan
levels and `k ≤ N` it is the space of `k`-endomorphisms of the source: the homotopy fibre of the
source-target map over the `k`-fold identity of `x`, in the Segal sheaf on Joyal's category `Θ_N`
that corresponds to `C`, compatibly with the `k`-morphisms (`HigherCat.exists_isSegalSheaf_kEnd`).
Conversely the values of any Segal sheaf at multisimplices are an `N`-fold Segal space with weakly
equivalent endomorphisms (`CategoryTheory.Theta.isNFoldSegal_singularSpace`,
`CategoryTheory.Theta.exists_kEnd_of_isSegalSheaf`).

See more: ayala-francis-cobordism-hypothesis p.13
Convention: an (∞,N)-category is an N-fold Segal space with Kan levels (C may be any N-uple space); the k-cell is the cube at (1,…,1,0,…,0), whose full boundary acts as ∂c_k by globularity; coherent maps, homotopy fibre in the path-space model; for k > N the N-endomorphisms. 

A vertex is a `k`-morphism of `C`, given as a homotopy coherent natural transformation from the
`k`-cell, together with a path from its restriction to the boundary of the cell to the constant map
at `x`, that is, to the boundary of the `k`-fold identity of `x`. The `k`-endomorphisms are also the
objects of the `k`-fold looping of `C` at `x` (`HigherCat.exists_kEnd_iteratedLooping`).

For `k = 0` the boundary is empty and this is the space of objects of `C`, whatever `x` is.
The notion is meant for `k ≤ N`; for `k > N` the `k`-cell is the `N`-cell, so that this is the
space of `N`-endomorphisms of `x`.

The source's `(∞, N)`-categories are `N`-fold Segal spaces with Kan levels here. In these the
levels are essentially constant after a `0`, so that the faces of the cube in the directions
before `k - 1` are determined by the source and the target, as for the boundary of the globe; in
an `N`-uple Segal space, outside that setting, the space is that of the cubes all of whose faces
are identities of `x`. -/
noncomputable abbrev kEnd (k : ℕ) (C : NUpleSimplicialSpace.{u} N) (x : C.Obj) : SSet.{u} :=
  pointedMapSpace (representableBoundaryι.{u} (cellIndex N k)) C x

/-- The underlying `k`-morphism of a `k`-endomorphism of `x`: the map from the space of
`k`-endomorphisms of `x` to the level `(1, …, 1, 0, …, 0)` of `C`, with `k` ones, that evaluates
the underlying map out of the `k`-cell at the identity multi-simplex of the cell. -/
noncomputable def kEnd.toCell (k : ℕ) (C : NUpleSimplicialSpace.{u} N) (x : C.Obj) :
    kEnd k C x ⟶ C.obj (op (cellIndex N k)) :=
  pointedMapSpace.forget _ C x ≫
    coherentNat.evalAt (F := representable.{u} (cellIndex N k)) (op (cellIndex N k)) (ULift.up (𝟙
        (cellIndex N k)))

end HigherCat
